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

//! Differential grounding suite comparing the verified `virtiofs-budgets`
//! models (`virtiofs-budgets-kani`, mirroring the zero-TCB Verus specs)
//! against live unmodified Capsem `upstream-main` (`6d4508018aad`):
//!   - Live `capsem_core::host_disk::DiskReserve` & `SpaceGate` withholding math (`e0016e43d`)
//!   - Live unmodified `dir_listing.rs` compiled directly from detached worktree (`be6a9bb91`)
//!   - Verified `BoundedDirHandleTable` & `BoundedInodeTable` `proptest!` invariants
//!   - 12 SHA-256 source-file pins verifying zero silent drift at `6d4508018aad`.

use capsem_config::VmSettings;
use capsem_core::host_disk::DiskReserve as ProdDiskReserve;
use proptest::prelude::*;
use sha2::{Digest, Sha256};
use std::path::PathBuf;
use virtiofs_budgets_grounding::upstream_dir_listing::{
    DirBudgetExceeded as ProdDirBudgetExceeded, DirListing as ProdDirListing,
};
use virtiofs_budgets_kani::dir_listing::{
    BoundedDirHandleTable, DirBudgetExceeded as ModelDirBudgetExceeded, VecDirListing,
    MAX_DIR_LISTING_BYTES,
};
use virtiofs_budgets_kani::inode_table::{BoundedInodeTable, SmallPath, ERRNO_ENOMEM};
use virtiofs_budgets_kani::space_gate::{
    DiskReserveModel, FilesystemSpaceModel, HostStatvfsModel, SpaceGateModel, GIB, MIB,
};

const PINNED_FILES: &[(&str, &str)] = &[
    (
        "crates/capsem-core/src/host_disk.rs",
        "874c638d23e3ba34266032fb87b7ba9302fabbb2e17e85891e4f805be77100c5",
    ),
    (
        "crates/capsem-core/src/hypervisor/kvm/virtio_fs/space_gate.rs",
        "85c6238548b27c707f9e19b7fcce355dae0c3cdf3a8762d8809b4800387f8a57",
    ),
    (
        "crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_meta.rs",
        "e5fcbeba56c723af53190b5d12aa308c8807861e5951cddfe73b6f430d9c0853",
    ),
    (
        "crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_dir.rs",
        "616636e63488f8717c43302db5e450256fcdf9cbf5e7b3288f38932488a7e666",
    ),
    (
        "crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_file.rs",
        "e40f99ea629999d7e48691b1514ccb5406c2c0e1999e667146ea38578f338b6b",
    ),
    (
        "crates/capsem-core/src/hypervisor/kvm/virtio_fs/mod.rs",
        "d00d7ca98f382b8932e5f20894bf1e807a0e7bf557f7bd16ccfd0ae09dce6c36",
    ),
    (
        "crates/capsem-foundation/src/unix/fs.rs",
        "26c5427984c2d2afa55eb1204e9d69b37865382065ca61147af8eb66726f3c8d",
    ),
    (
        "crates/capsem-core/src/hypervisor/fuse/dir_listing.rs",
        "627415447ef4a53e757840c71d731fc0cc7d5315caf5aee22b4be547ce1bd53b",
    ),
    (
        "crates/capsem-core/src/hypervisor/fuse/file_handles.rs",
        "a79552d19b6e8b990ffbe0a02e0385e877e02056c15903bb40e94ee1f7dc0770",
    ),
    (
        "crates/capsem-core/src/hypervisor/fuse/inode_table.rs",
        "faa5cdf54c479f5dc30eac92127fa8f8b9146bd83b1b01998a254fe01cbcd3f2",
    ),
    (
        "crates/capsem-core/src/hypervisor/fuse/mod.rs",
        "4f7d49d70b831ca73d24c0620094bda445bd16dbbcdd4353e85c131e90908544",
    ),
    (
        "crates/capsem-core/src/hypervisor/kvm/virtio_fs/checkpoint_state.rs",
        "45b08dc36d49dd9bb1131f818d57eecbc626b65cb516a4d18ffbcc786b87a937",
    ),
];

fn capsem_root() -> PathBuf {
    PathBuf::from(
        std::env::var("CAPSEM_AUDIT_ROOT")
            .expect("CAPSEM_AUDIT_ROOT must point to the detached Capsem worktree"),
    )
}

#[test]
fn pinned_upstream_source_hashes_match_6d4508018aad() {
    let root = capsem_root();
    for &(rel, expected_hex) in PINNED_FILES {
        let bytes =
            std::fs::read(root.join(rel)).unwrap_or_else(|e| panic!("failed to read {rel}: {e}"));
        let actual_hex = format!("{:x}", Sha256::digest(&bytes));
        assert_eq!(actual_hex, expected_hex, "upstream drift detected in {rel}");
    }
}

/// Constructive reproducer of Bug #1 (`inode_table.rs:264-291`, loop `277-290`, `remove`/`insert` at `288-289`):
/// `rename_path` re-inserts moved entries at longer paths without checking
/// `max_bytes`, pushing `charged_bytes` past `max_bytes` while preserving bijection.
#[test]
fn repro_bug1_rename_path_exceeds_max_bytes() {
    let root = SmallPath::new([1, 0, 0, 0], 1, 2); // 194 B
    let dir_a = SmallPath::new([1, 2, 0, 0], 2, 4); // 196 B
    let file_f = SmallPath::new([1, 2, 4, 0], 3, 6); // 198 B
    let long_dir = SmallPath::new([1, 5, 0, 0], 2, 258); // +254 B per moved entry
    let tight_cap = 194 + 196 + 198; // 588 B: 100% saturated
    let mut tbl: BoundedInodeTable<8> = BoundedInodeTable::new(root, tight_cap);
    assert!(tbl.lookup(Some(dir_a)).is_ok());
    assert!(tbl.lookup(Some(file_f)).is_ok());
    assert_eq!(tbl.charged_bytes, tight_cap);
    assert_eq!(
        tbl.lookup(Some(SmallPath::new([1, 3, 0, 0], 2, 4))),
        Err(ERRNO_ENOMEM)
    );
    tbl.rename_path(dir_a, long_dir, false);
    tbl.assert_bijection_and_accounting();
    assert_eq!(tbl.charged_bytes, tight_cap + 508);
    assert!(tbl.charged_bytes > tbl.max_bytes);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4096))]

    #[test]
    fn diff_disk_reserve_bytes_and_write_floor_parity(
        gb_opt in prop::option::of(any::<u32>()),
        pct_opt in prop::option::of(any::<u32>()),
        total_bytes in any::<u64>(),
    ) {
        let mut settings = VmSettings::default();
        settings.disk_reserve_gb = gb_opt;
        settings.disk_reserve_percent = pct_opt;

        let prod = ProdDiskReserve::from_settings(&settings);
        let model = DiskReserveModel::from_settings(gb_opt, pct_opt);

        prop_assert_eq!(model.bytes(total_bytes), prod.bytes(total_bytes));
        prop_assert_eq!(model.write_floor(total_bytes), prod.write_floor(total_bytes));
    }

    #[test]
    fn diff_statfs_withholding_parity_with_prod_disk_reserve(
        gb_opt in prop::option::of(0u32..2000),
        pct_opt in prop::option::of(0u32..100),
        f_blocks in 1u64..(1u64 << 42),
        f_bfree_frac in 0u64..=1000,
        f_bavail_frac in 0u64..=1000,
        frsize in prop_oneof![Just(512u32), Just(4096u32), Just(16384u32), Just(65536u32)],
    ) {
        let mut settings = VmSettings::default();
        settings.disk_reserve_gb = gb_opt;
        settings.disk_reserve_percent = pct_opt;
        let prod = ProdDiskReserve::from_settings(&settings);
        let model = DiskReserveModel::from_settings(gb_opt, pct_opt);

        let f_bfree = f_blocks * f_bfree_frac / 1000;
        let f_bavail = f_bfree * f_bavail_frac / 1000;
        let frag = u64::from(frsize).max(1);
        let total_bytes = f_blocks.saturating_mul(frag);
        let prod_withheld = prod.write_floor(total_bytes) / frag;

        let gate = SpaceGateModel::new(Some(model));
        let host = HostStatvfsModel {
            f_blocks,
            f_bfree,
            f_bavail,
            f_files: 1_000_000,
            f_ffree: 900_000,
            f_bsize: frsize,
            f_frsize: frsize,
            f_namemax: 255,
        };
        let out = gate.do_statfs(host);
        prop_assert_eq!(out.bfree, f_bfree.saturating_sub(prod_withheld));
        prop_assert_eq!(out.bavail, f_bavail.saturating_sub(prod_withheld));
        prop_assert!(out.bavail <= out.bfree && out.bfree <= out.blocks);
    }

    #[test]
    fn diff_space_gate_multi_step_write_flood_rechecks_within_64mib(
        chunk_kib in 1u64..=1024,
        init_avail_gib in 10u64..=500,
        drop_avail_mib in 0u64..=2000,
    ) {
        let model_r = DiskReserveModel::from_settings(None, None);
        let mut gate = SpaceGateModel::new(Some(model_r));
        let chunk = chunk_kib * 1024;
        let total = 1024 * GIB;
        let ok_space = Some(FilesystemSpaceModel {
            total_bytes: total,
            free_bytes: init_avail_gib * GIB,
            available_bytes: init_avail_gib * GIB,
        });
        let (ok0, rec0) = gate.has_room(chunk, 0, ok_space);
        prop_assert!(ok0 && rec0);

        let low_space = Some(FilesystemSpaceModel {
            total_bytes: total,
            free_bytes: drop_avail_mib * MIB,
            available_bytes: drop_avail_mib * MIB,
        });
        let mut admitted_after_drop: u64 = 0;
        let mut saw_enospc = false;
        for step in 1u64..=70_000 {
            let (allowed, rechecked) = gate.has_room(chunk, 10, low_space);
            if rechecked {
                prop_assert!(!allowed);
                saw_enospc = true;
                break;
            }
            prop_assert!(allowed);
            admitted_after_drop += chunk;
            prop_assert!(step < 70_000);
        }
        prop_assert!(saw_enospc);
        prop_assert!(chunk + admitted_after_drop < 64 * MIB);
    }

    #[test]
    fn diff_live_upstream_dir_listing_push_and_iter_from_parity(
        budget in 0usize..512,
        entries in prop::collection::vec(
            (prop::collection::vec(1u8..=126u8, 0..32), any::<u64>(), any::<u32>()),
            0..20,
        ),
        starts in prop::collection::vec(prop_oneof![0usize..25, Just(usize::MAX)], 1..6),
    ) {
        let mut prod = ProdDirListing::default();
        let mut model = VecDirListing::default();

        for (name, ino, type_) in &entries {
            let prod_res = prod.push(name, *ino, *type_, budget);
            let model_res = model.push(name, *ino, *type_, budget);
            match (prod_res, model_res) {
                (Ok(()), Ok(())) => {}
                (Err(ProdDirBudgetExceeded), Err(ModelDirBudgetExceeded)) => {}
                (p, m) => prop_assert!(false, "push mismatch: prod={p:?}, model={m:?}"),
            }
            prop_assert_eq!(prod.len(), model.slots.len());
            prop_assert_eq!(prod.is_empty(), model.slots.is_empty());
            prop_assert_eq!(prod.charged_bytes(), model.charged_bytes());
            prop_assert!(prod.charged_bytes() <= budget.min(MAX_DIR_LISTING_BYTES));
        }

        prod.shrink();
        for start in starts {
            let prod_slice: Vec<(&[u8], u64, u32)> = prod
                .iter_from(start)
                .map(|e| (e.name, e.ino, e.type_))
                .collect();
            let model_slice = model.iter_from(start);
            prop_assert_eq!(prod_slice, model_slice);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2048))]

    #[test]
    fn diff_dir_handle_table_and_live_dir_listing_conservation(
        dir_budget in 64usize..2048,
        ops in prop::collection::vec((0u8..4, 1usize..64, 0u8..8), 1..24),
    ) {
        let mut model: BoundedDirHandleTable<8> = BoundedDirHandleTable::new(dir_budget);
        let mut fhs: Vec<u64> = Vec::new();

        for (op, name_len, idx) in ops {
            match op {
                0 | 1 => {
                    let rem = model.dir_budget_remaining();
                    let mut listing = ProdDirListing::default();
                    let name = vec![b'a'; name_len];
                    if listing.push(&name, 2, 8, rem).is_ok() {
                        let charged = listing.charged_bytes();
                        prop_assert!(charged <= rem);
                        if let Ok(fh) = model.opendir_commit(charged) {
                            fhs.push(fh);
                        }
                    } else {
                        prop_assert!(16 + name_len > rem);
                    }
                }
                2 => {
                    if !fhs.is_empty() {
                        let fh = fhs[usize::from(idx) % fhs.len()];
                        model.remove(fh);
                        let after = model.dir_bytes;
                        model.remove(fh);
                        prop_assert_eq!(model.dir_bytes, after);
                    }
                }
                _ => {
                    model.remove(999_999);
                }
            }
            prop_assert_eq!(model.dir_bytes, model.sum_dir_charges());
            prop_assert!(model.dir_bytes <= dir_budget);
        }

        for fh in fhs {
            model.remove(fh);
        }
        prop_assert_eq!(model.dir_bytes, 0);
        prop_assert_eq!(model.dir_budget_remaining(), dir_budget);
    }

    #[test]
    fn diff_inode_table_randomized_bijection_and_accounting(
        budget_extra in 0usize..1200,
        ops in prop::collection::vec((0u8..5, 0u8..5, 0u8..5, 1u64..4), 1..20),
    ) {
        let root = SmallPath::new([1, 0, 0, 0], 1, 2);
        let max_bytes = 194 + budget_extra;
        let mut tbl: BoundedInodeTable<8> = BoundedInodeTable::new(root, max_bytes);
        let paths = [
            SmallPath::new([1, 2, 0, 0], 2, 4),
            SmallPath::new([1, 3, 0, 0], 2, 4),
            SmallPath::new([1, 2, 4, 0], 3, 6),
            SmallPath::new([1, 3, 4, 0], 3, 6),
            SmallPath::new([1, 5, 0, 0], 2, 20),
        ];
        for (op, i1, i2, nlookup) in ops {
            match op {
                0 | 1 => {
                    let _ = tbl.lookup(Some(paths[usize::from(i1)]));
                }
                2 => {
                    tbl.forget(u64::from(i1), nlookup);
                }
                3 => {
                    let p1 = paths[usize::from(i1)];
                    let p2 = paths[usize::from(i2)];
                    if p1.depth == 2 && p2.depth == 2 && p1 != p2 {
                        tbl.rename_path(p1, p2, true);
                    }
                }
                _ => {
                    tbl.invalidate_tree(paths[0]);
                }
            }
            tbl.assert_bijection_and_accounting();
        }
    }
}
