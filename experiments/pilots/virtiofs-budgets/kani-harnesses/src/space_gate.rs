// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Pure executable model and Kani CBMC harnesses for Capsem `v0.8.0`
//! `DiskReserve` (`host_disk.rs`), `SpaceGate` (`space_gate.rs`), and
//! `do_statfs` withholding math (`ops_meta.rs`).

pub const GIB: u64 = 1024 * 1024 * 1024;
pub const MIB: u64 = 1024 * 1024;
pub const RECHECK_INTERVAL_MS: u64 = 250;
pub const RECHECK_BYTES: u64 = 64 * MIB;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiskReserveModel {
    pub max_bytes: u64,
    pub percent: u64,
}

impl DiskReserveModel {
    pub fn from_settings(disk_reserve_gb: Option<u32>, disk_reserve_percent: Option<u32>) -> Self {
        let value = |v: Option<u32>, default: u32, max: u32| u64::from(v.unwrap_or(default).clamp(1, max));
        Self {
            max_bytes: value(disk_reserve_gb, 5, 1000) * GIB,
            percent: value(disk_reserve_percent, 5, 50),
        }
    }

    pub fn bytes(&self, total_bytes: u64) -> u64 {
        self.max_bytes.min(total_bytes / 100 * self.percent)
    }

    pub fn write_floor(&self, total_bytes: u64) -> u64 {
        self.bytes(total_bytes) / 2
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilesystemSpaceModel {
    pub total_bytes: u64,
    pub free_bytes: u64,
    pub available_bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostStatvfsModel {
    pub f_blocks: u64,
    pub f_bfree: u64,
    pub f_bavail: u64,
    pub f_files: u64,
    pub f_ffree: u64,
    pub f_bsize: u32,
    pub f_frsize: u32,
    pub f_namemax: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuseKStatfsModel {
    pub blocks: u64,
    pub bfree: u64,
    pub bavail: u64,
    pub files: u64,
    pub ffree: u64,
    pub bsize: u32,
    pub namelen: u32,
    pub frsize: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpaceGateModel {
    pub reserve: Option<DiskReserveModel>,
    pub checked_at_ms: Option<u64>,
    pub written: u64,
    pub full: bool,
}

impl SpaceGateModel {
    pub const fn new(reserve: Option<DiskReserveModel>) -> Self {
        Self {
            reserve,
            checked_at_ms: None,
            written: 0,
            full: false,
        }
    }

    /// Pure deterministic mirror of `SpaceGate::has_room(&mut self, bytes: u64)`
    /// with explicit monotonic `now_ms` and `space_reading: Option<FilesystemSpaceModel>`
    /// (`None` models an `Err(_)` from host `filesystem_space`).
    /// Returns `(allowed, rechecked)`.
    pub fn has_room(
        &mut self,
        bytes: u64,
        now_ms: u64,
        space_reading: Option<FilesystemSpaceModel>,
    ) -> (bool, bool) {
        let Some(reserve) = self.reserve else {
            return (true, false);
        };
        self.written = self.written.saturating_add(bytes);
        let stale = match self.checked_at_ms {
            None => true,
            Some(checked) => now_ms.saturating_sub(checked) >= RECHECK_INTERVAL_MS,
        };

        #[cfg(not(mutant_sg_drop_recheck_bytes))]
        let trigger = stale || self.written >= RECHECK_BYTES;
        #[cfg(mutant_sg_drop_recheck_bytes)]
        let trigger = stale;

        if trigger {
            self.checked_at_ms = Some(now_ms);
            #[cfg(not(mutant_sg_reset_written_zero))]
            {
                self.written = bytes;
            }
            #[cfg(mutant_sg_reset_written_zero)]
            {
                self.written = 0;
            }
            self.full = match space_reading {
                Some(space) => {
                    let floor = reserve.write_floor(space.total_bytes);
                    #[cfg(not(mutant_sg_flip_floor_cmp))]
                    {
                        space.available_bytes < floor
                    }
                    #[cfg(mutant_sg_flip_floor_cmp)]
                    {
                        space.available_bytes <= floor
                    }
                }
                None => {
                    #[cfg(not(mutant_sg_fail_closed_on_err))]
                    {
                        false
                    }
                    #[cfg(mutant_sg_fail_closed_on_err)]
                    {
                        true
                    }
                }
            };
            (!self.full, true)
        } else {
            (!self.full, false)
        }
    }

    pub fn withheld(&self, total_bytes: u64) -> u64 {
        self.reserve.map_or(0, |r| r.write_floor(total_bytes))
    }

    pub fn do_statfs(&self, host: HostStatvfsModel) -> FuseKStatfsModel {
        let fragment = u64::from(host.f_frsize).max(1);
        #[cfg(not(mutant_sg_omit_statfs_withheld))]
        let withheld = self.withheld(host.f_blocks.saturating_mul(fragment)) / fragment;
        #[cfg(mutant_sg_omit_statfs_withheld)]
        let withheld = 0u64;
        FuseKStatfsModel {
            blocks: host.f_blocks,
            bfree: host.f_bfree.saturating_sub(withheld),
            bavail: host.f_bavail.saturating_sub(withheld),
            files: host.f_files,
            ffree: host.f_ffree,
            bsize: host.f_bsize,
            namelen: host.f_namemax,
            frsize: host.f_frsize,
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    fn kani_disk_reserve_bounds_and_monotonicity() {
        // 1. Exhaustive clamping over ALL Option<u32> settings.
        let gb_opt: Option<u32> = if kani::any() { Some(kani::any()) } else { None };
        let pct_opt: Option<u32> = if kani::any() { Some(kani::any()) } else { None };
        let r_any = DiskReserveModel::from_settings(gb_opt, pct_opt);

        assert!(r_any.max_bytes >= GIB && r_any.max_bytes <= 1000 * GIB);
        assert!(r_any.percent >= 1 && r_any.percent <= 50);
        assert_eq!(r_any.write_floor(0), 0);
        assert_eq!(r_any.write_floor(99), 0);
        assert_eq!(r_any.bytes(u64::MAX), r_any.max_bytes);
        assert_eq!(r_any.write_floor(u64::MAX), r_any.max_bytes / 2);

        // 2. Monotonicity & upper bounds across representative reserves and
        //    both byte-granular (0..65535 B) and multi-TiB scaled volumes
        //    (universal unbounded u64 x 1..=50% is proved in Verus).
        let pct_choices: [u32; 5] = [1, 5, 7, 25, 50];
        let gb_choices: [u32; 3] = [1, 5, 1000];
        let r = DiskReserveModel::from_settings(
            Some(gb_choices[(kani::any::<u8>() % 3) as usize]),
            Some(pct_choices[(kani::any::<u8>() % 5) as usize]),
        );

        let a16: u16 = kani::any();
        let b16: u16 = kani::any();
        let shift: u32 = match kani::any::<u8>() % 3 {
            0 => 0,  // exact bytes 0..=65535 (covers 0, 99, 100 boundary)
            1 => 20, // 1 MiB steps up to 64 GiB
            _ => 26, // 64 MiB steps up to 4 TiB
        };
        let t1: u64 = (a16 as u64) << shift;
        let t2: u64 = (b16 as u64) << shift;
        let (lo, hi) = if t1 <= t2 { (t1, t2) } else { (t2, t1) };

        let b_lo = r.bytes(lo);
        let b_hi = r.bytes(hi);
        let wf_lo = r.write_floor(lo);
        let wf_hi = r.write_floor(hi);

        assert!(b_lo <= b_hi);
        assert!(wf_lo <= wf_hi);
        assert!(b_hi <= r.max_bytes);
        assert!(b_hi <= hi / 2);
        assert!(wf_hi <= hi / 4);
        assert!(wf_hi <= 500 * GIB);

        kani::cover!(gb_opt.is_none() && pct_opt.is_none(), "default DiskReserve settings");
        kani::cover!(b_hi == r.max_bytes && b_hi < hi / 100 * r.percent, "cap-dominated branch");
        kani::cover!(b_hi < r.max_bytes && hi >= 100, "percent-dominated branch");
        kani::cover!(lo < 100 && wf_lo == 0, "tiny volume zero floor");
    }

    #[kani::proof]
    fn kani_space_gate_transitions_and_saturation() {
        let has_reserve: bool = kani::any();
        let preset: u8 = kani::any::<u8>() % 4;
        let reserve = if has_reserve {
            Some(match preset {
                0 => DiskReserveModel::from_settings(None, None),          // default: 5 GiB / 5%
                1 => DiskReserveModel::from_settings(Some(1), Some(1)),    // min: 1 GiB / 1%
                2 => DiskReserveModel::from_settings(Some(1000), Some(50)),// max: 1000 GiB / 50%
                _ => DiskReserveModel::from_settings(Some(10), Some(7)),   // non-power-of-2 percent
            })
        } else {
            None
        };

        let checked_at_ms: Option<u64> = if kani::any() { Some(kani::any()) } else { None };
        let init_written: u64 = kani::any();
        let init_full: bool = kani::any();
        let bytes: u64 = kani::any();
        let now_ms: u64 = kani::any();
        let total_blocks: u32 = kani::any();
        let total_bytes: u64 = (total_blocks as u64) << 12; // 4 KiB-aligned up to 16 TiB
        let reading: Option<FilesystemSpaceModel> = if kani::any() {
            Some(FilesystemSpaceModel {
                total_bytes,
                free_bytes: kani::any(),
                available_bytes: kani::any(),
            })
        } else {
            None
        };

        let mut gate = SpaceGateModel {
            reserve,
            checked_at_ms,
            written: init_written,
            full: init_full,
        };
        let (allowed, rechecked) = gate.has_room(bytes, now_ms, reading);

        match reserve {
            None => {
                assert!(allowed);
                assert!(!rechecked);
                assert_eq!(gate.written, init_written);
                assert_eq!(gate.full, init_full);
                kani::cover!(true, "no-reserve always allows");
            }
            Some(r) => {
                let stale = match checked_at_ms {
                    None => true,
                    Some(t0) => now_ms.saturating_sub(t0) >= RECHECK_INTERVAL_MS,
                };
                let acc = init_written.saturating_add(bytes);
                let expected_recheck = stale || acc >= RECHECK_BYTES;
                assert_eq!(rechecked, expected_recheck);

                if expected_recheck {
                    assert_eq!(gate.checked_at_ms, Some(now_ms));
                    assert_eq!(gate.written, bytes);
                    match reading {
                        Some(space) => {
                            let floor = r.write_floor(space.total_bytes);
                            assert_eq!(allowed, space.available_bytes >= floor);
                            kani::cover!(!allowed, "recheck hit ENOSPC below write_floor");
                            kani::cover!(
                                allowed && space.available_bytes == floor && floor > 0,
                                "exact write_floor boundary allows"
                            );
                        }
                        None => {
                            assert!(allowed);
                            assert!(!gate.full);
                            kani::cover!(true, "filesystem_space Err fails open");
                        }
                    }
                    kani::cover!(!stale && acc >= RECHECK_BYTES, "recheck triggered by 64 MiB byte budget");
                    kani::cover!(stale && acc < RECHECK_BYTES && checked_at_ms.is_some(), "recheck triggered by 250ms TTL");
                } else {
                    assert_eq!(gate.written, acc);
                    assert!(gate.written < RECHECK_BYTES);
                    assert_eq!(allowed, !init_full);
                    kani::cover!(true, "cached fast path without recheck");
                }
            }
        }
    }

    #[kani::proof]
    fn kani_space_gate_statfs_withholding_and_alignment() {
        let preset: u8 = kani::any::<u8>() % 3;
        let r = match preset {
            0 => DiskReserveModel::from_settings(None, None),           // default: 5 GiB / 5%
            1 => DiskReserveModel::from_settings(Some(10), Some(5)),    // 10 GiB / 5%
            _ => DiskReserveModel::from_settings(Some(1), Some(7)),     // 1 GiB / 7%
        };
        let gate = SpaceGateModel::new(Some(r));

        // 32-bit block counts cover volumes up to 16 TiB at 4 KiB blocks (and up to 256 TiB at 64 KiB)
        // without 64-bit CBMC division blowup; unbounded u64 is proved in Verus.
        let f_blocks: u64 = u64::from(kani::any::<u32>());
        let f_bfree: u64 = u64::from(kani::any::<u32>());
        let f_bavail: u64 = u64::from(kani::any::<u32>());
        let f_files: u64 = u64::from(kani::any::<u32>());
        let f_ffree: u64 = u64::from(kani::any::<u32>());
        let frsize_choices: [u32; 5] = [0, 1, 512, 4096, 65536];
        let f_frsize: u32 = frsize_choices[(kani::any::<u8>() % 5) as usize];

        let host = HostStatvfsModel {
            f_blocks,
            f_bfree,
            f_bavail,
            f_files,
            f_ffree,
            f_bsize: f_frsize,
            f_frsize,
            f_namemax: 255,
        };
        let out = gate.do_statfs(host);

        assert_eq!(out.blocks, f_blocks);
        assert!(out.bfree <= f_bfree);
        assert!(out.bavail <= f_bavail);
        if f_bavail <= f_bfree && f_bfree <= f_blocks {
            assert!(out.bavail <= out.bfree && out.bfree <= out.blocks);
        }

        // Exact alignment with SpaceGate::has_room whenever fragment >= 1 and products do not saturate.
        if f_frsize >= 1 {
            let frag = u64::from(f_frsize);
            if let (Some(total_bytes), Some(avail_bytes)) =
                (f_blocks.checked_mul(frag), f_bavail.checked_mul(frag))
            {
                let wf = r.write_floor(total_bytes);
                if wf % frag != 0 {
                    assert_eq!(out.bavail == 0, avail_bytes < wf);
                    kani::cover!(out.bavail == 0 && avail_bytes < wf, "non-divisible floor exact ENOSPC zero");
                    kani::cover!(out.bavail > 0 && avail_bytes >= wf, "non-divisible floor exact positive");
                } else if wf > 0 {
                    assert_eq!(out.bavail == 0, avail_bytes <= wf);
                    kani::cover!(
                        out.bavail == 0 && avail_bytes == wf,
                        "divisible floor exact 1-block boundary (statfs=0, has_room=true)"
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_smoke_space_gate_and_statfs_alignment() {
        let r = DiskReserveModel::from_settings(None, None);
        assert_eq!(r.max_bytes, 5 * GIB);
        assert_eq!(r.percent, 5);
        assert_eq!(r.write_floor(1024 * GIB), 5 * GIB / 2);

        let mut gate = SpaceGateModel::new(Some(r));
        let ok_space = Some(FilesystemSpaceModel {
            total_bytes: 1024 * GIB,
            free_bytes: 100 * GIB,
            available_bytes: 100 * GIB,
        });
        assert_eq!(gate.has_room(MIB, 0, ok_space), (true, true));
        // 62 more 1 MiB writes stay cached (< 64 MiB and < 250 ms)
        for _ in 0..62 {
            assert_eq!(gate.has_room(MIB, 10, ok_space), (true, false));
        }
        assert_eq!(gate.written, 63 * MIB);
        // 64th 1 MiB triggers recheck; now low space -> ENOSPC
        let low_space = Some(FilesystemSpaceModel {
            total_bytes: 1024 * GIB,
            free_bytes: GIB,
            available_bytes: GIB,
        });
        assert_eq!(gate.has_room(MIB, 20, low_space), (false, true));
        assert_eq!(gate.written, MIB);

        // Non-divisible floor (10 GiB volume, 5% = 536,870,910 B, floor = 268,435,455 B)
        let total_blocks = (10 * GIB) / 4096;
        let wf = r.write_floor(total_blocks * 4096);
        assert_ne!(wf % 4096, 0);
        let q = wf / 4096;
        let host_below = HostStatvfsModel {
            f_blocks: total_blocks,
            f_bfree: q,
            f_bavail: q,
            f_files: 1000,
            f_ffree: 1000,
            f_bsize: 4096,
            f_frsize: 4096,
            f_namemax: 255,
        };
        assert_eq!(gate.do_statfs(host_below).bavail, 0);
        assert!(q * 4096 < wf);
    }
}
