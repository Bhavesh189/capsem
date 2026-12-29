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

//! Verbatim copy of pure `parse_gzip_header` and `cap_decoded` from
//! `crates/capsem-core/src/net/mitm_proxy/decompression_hook.rs:45-124` at `c1018eacb`.

pub const GZIP_MAGIC: [u8; 2] = [0x1f, 0x8b];
pub const MIN_HEADER_LEN: usize = 10;
pub const FHCRC: u8 = 0b0000_0010;
pub const FEXTRA: u8 = 0b0000_0100;
pub const FNAME: u8 = 0b0000_1000;
pub const FCOMMENT: u8 = 0b0001_0000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeaderParse {
    Parsed { header_len: usize },
    NeedMore,
    NotGzip,
    Malformed,
}

/// Verbatim `decompression_hook.rs:59-107` (with optional seeded mutant).
pub fn parse_gzip_header(buf: &[u8]) -> HeaderParse {
    if buf.len() < 2 {
        return HeaderParse::NeedMore;
    }
    if buf[..2] != GZIP_MAGIC {
        return HeaderParse::NotGzip;
    }
    if buf.len() < MIN_HEADER_LEN {
        return HeaderParse::NeedMore;
    }
    if buf[2] != 8 {
        return HeaderParse::Malformed;
    }
    let flg = buf[3];
    let mut pos = MIN_HEADER_LEN;

    if flg & FEXTRA != 0 {
        if buf.len() < pos + 2 {
            return HeaderParse::NeedMore;
        }
        let xlen = u16::from_le_bytes([buf[pos], buf[pos + 1]]) as usize;
        pos += 2;
        #[cfg(not(mutant_c06_fextra_oob))]
        if buf.len() < pos + xlen {
            return HeaderParse::NeedMore;
        }
        pos += xlen;
    }
    if flg & FNAME != 0 {
        match buf.get(pos..).and_then(|s| s.iter().position(|&b| b == 0)) {
            Some(off) => pos += off + 1,
            None => return HeaderParse::NeedMore,
        }
    }
    if flg & FCOMMENT != 0 {
        match buf.get(pos..).and_then(|s| s.iter().position(|&b| b == 0)) {
            Some(off) => pos += off + 1,
            None => return HeaderParse::NeedMore,
        }
    }
    if flg & FHCRC != 0 {
        if buf.len() < pos + 2 {
            return HeaderParse::NeedMore;
        }
        pos += 2;
    }
    HeaderParse::Parsed { header_len: pos }
}

/// Note: verbatim `decompression_hook.rs:89,95` does `&buf[pos..]` which relies on
/// `pos <= buf.len()`! If `FEXTRA` omitted its `buf.len() < pos + xlen` check
/// (mutant `mutant_c06_fextra_oob`), `&buf[pos..]` panics! Let's also mirror exact
/// `&buf[pos..]` indexing so Kani catches the OOB slice panic directly.
pub fn parse_gzip_header_verbatim_slice(buf: &[u8]) -> HeaderParse {
    if buf.len() < 2 {
        return HeaderParse::NeedMore;
    }
    if buf[..2] != GZIP_MAGIC {
        return HeaderParse::NotGzip;
    }
    if buf.len() < MIN_HEADER_LEN {
        return HeaderParse::NeedMore;
    }
    if buf[2] != 8 {
        return HeaderParse::Malformed;
    }
    let flg = buf[3];
    let mut pos = MIN_HEADER_LEN;

    if flg & FEXTRA != 0 {
        if buf.len() < pos + 2 {
            return HeaderParse::NeedMore;
        }
        let xlen = u16::from_le_bytes([buf[pos], buf[pos + 1]]) as usize;
        pos += 2;
        #[cfg(not(mutant_c06_fextra_oob))]
        if buf.len() < pos + xlen {
            return HeaderParse::NeedMore;
        }
        pos += xlen;
    }
    if flg & FNAME != 0 {
        match buf[pos..].iter().position(|&b| b == 0) {
            Some(off) => pos += off + 1,
            None => return HeaderParse::NeedMore,
        }
    }
    if flg & FCOMMENT != 0 {
        match buf[pos..].iter().position(|&b| b == 0) {
            Some(off) => pos += off + 1,
            None => return HeaderParse::NeedMore,
        }
    }
    if flg & FHCRC != 0 {
        if buf.len() < pos + 2 {
            return HeaderParse::NeedMore;
        }
        pos += 2;
    }
    HeaderParse::Parsed { header_len: pos }
}

/// Verbatim `decompression_hook.rs:115-124`.
pub fn cap_decoded(total: usize, mut decoded: Vec<u8>, cap: usize) -> (Vec<u8>, usize, bool) {
    let remaining = cap.saturating_sub(total);
    #[cfg(mutant_c06_cap_off_by_one)]
    let hit = decoded.len() > remaining;
    #[cfg(not(mutant_c06_cap_off_by_one))]
    let hit = decoded.len() >= remaining;
    if hit {
        decoded.truncate(remaining);
        (decoded, cap, true)
    } else {
        let new_total = total + decoded.len();
        (decoded, new_total, false)
    }
}

#[cfg(kani)]
mod proofs;
