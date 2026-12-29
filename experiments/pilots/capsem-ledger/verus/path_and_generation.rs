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

//! Executable + verified models for `capsem-ledger` startup path/identity
//! confinement guards:
//!   1. `session_directory_range`: faithfully models `std::path::Path::parent()`
//!      for `capsem-ledger::session_directory`, rejecting empty/relative paths,
//!      non-`session.db` filenames, and root-equivalent `/` parent directories
//!      (including `///session.db`, `/./session.db`, `/.//session.db`,
//!      `/././session.db`, and trailing `/` or `/.` variants).
//!   2. `parse_generation`: exact 32-byte lowercase-hex non-zero 128-bit
//!      generation parser, with injectivity & malformed-input refusal lemmas.
//!   3. `validate_identity`: preinstall non-root UID + effective UID equality +
//!      absolute home check (`preinstall.rs`).
//!
//! Zero TCB: ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.

use vstd::prelude::*;
use crate::spec::*;

verus! {

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum PathError {
    NotAbsolute,
    WrongFileName,
    RootParent,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum GenerationError {
    InvalidFormat,
    ZeroGeneration,
}

/// Declarative spec matching Unix `std::path::Path` trailing `/` and `/.`
/// normalization while preserving the leading root `/`.
pub open spec fn spec_strip_trailing_slashes_and_dots(s: Seq<u8>, end: int) -> int
    recommends
        1 <= end <= s.len(),
    decreases end,
{
    if end <= 1 {
        1
    } else if s[end - 1] == b'/' {
        spec_strip_trailing_slashes_and_dots(s, end - 1)
    } else if s[end - 1] == b'.' && s[end - 2] == b'/' {
        spec_strip_trailing_slashes_and_dots(s, end - 1)
    } else {
        end
    }
}

/// Exact declarative specification of `capsem-ledger::session_directory(database: &Path)`
/// on Unix byte paths (including embedded NULs in parent directories, which
/// `std::path::Path::parent()` accepts and upstream rejects later at the OS
/// `symlink_metadata` syscall boundary).
pub open spec fn spec_session_directory_range(s: Seq<u8>) -> Result<int, PathError> {
    if s.len() == 0 || s[0] != b'/' {
        Err(PathError::NotAbsolute)
    } else {
        let end = spec_strip_trailing_slashes_and_dots(s, s.len() as int);
        if end < 11 {
            Err(PathError::WrongFileName)
        } else {
            let name_start = end - 10;
            if s[name_start - 1] != b'/'
                || !spec_has_session_db_suffix(s.subrange(0, end), name_start)
            {
                Err(PathError::WrongFileName)
            } else {
                let parent_end = spec_strip_trailing_slashes_and_dots(s, name_start);
                if parent_end <= 1 {
                    Err(PathError::RootParent)
                } else {
                    Ok(parent_end)
                }
            }
        }
    }
}

fn strip_trailing_slashes_and_dots(path: &[u8], start_end: usize) -> (end: usize)
    requires
        1 <= start_end <= path.len(),
    ensures
        1 <= end <= start_end,
        end == spec_strip_trailing_slashes_and_dots(path@, start_end as int),
        end > 1 ==> path[end - 1] != b'/',
        end > 1 ==> !(path[end - 1] == b'.' && path[end - 2] == b'/'),
        end > 1 ==> !spec_all_slashes(path@, end as int),
{
    let mut end = start_end;
    while end > 1 && (path[end - 1] == b'/' || (path[end - 1] == b'.' && path[end - 2] == b'/'))
        invariant
            1 <= end <= start_end,
            start_end <= path.len(),
            spec_strip_trailing_slashes_and_dots(path@, end as int)
                == spec_strip_trailing_slashes_and_dots(path@, start_end as int),
        decreases end
    {
        end = end - 1;
    }
    proof {
        if end > 1 {
            assert(path@[(end - 1) as int] != b'/');
        }
    }
    end
}

/// Pure slice model of `capsem-ledger::session_directory(database: &Path)`.
/// Returns `Ok(parent_end)` representing `database[..parent_end]`, matching
/// Unix `std::path::Path::parent()` byte-for-byte (normalizing trailing `/`
/// and `/.` components while preserving internal components and non-root
/// parent bytes).
pub fn session_directory_range(path: &[u8]) -> (res: Result<usize, PathError>)
    ensures
        match res {
            Ok(parent_end) => {
                &&& Ok(parent_end as int) == spec_session_directory_range(path@)
                &&& parent_end > 1
                &&& parent_end + 11 <= path.len()
                &&& path[0] == b'/'
                &&& path[parent_end - 1] != b'/'
                &&& !(path[parent_end - 1] == b'.' && path[parent_end - 2] == b'/')
                &&& !spec_all_slashes(path@, parent_end as int)
            }
            Err(e) => {
                &&& Err(e) == spec_session_directory_range(path@)
                &&& (e == PathError::NotAbsolute ==> (path.len() == 0 || path[0] != b'/'))
            }
        }
{
    #[cfg(not(mutant_allow_relative_path))]
    {
        if path.is_empty() || path[0] != b'/' {
            return Err(PathError::NotAbsolute);
        }
    }
    #[cfg(mutant_allow_relative_path)]
    {
        if path.is_empty() {
            return Err(PathError::NotAbsolute);
        }
    }

    // Strip trailing '/' and '/.' components matching `std::path::Path` normalization.
    let end = strip_trailing_slashes_and_dots(path, path.len());

    // Must end with "/session.db" (11 bytes) after trailing normalization.
    if end < 11 {
        return Err(PathError::WrongFileName);
    }
    let name_start = end - 10;
    if path[name_start - 1] != b'/'
        || !(path[name_start] == b's'
            && path[name_start + 1] == b'e'
            && path[name_start + 2] == b's'
            && path[name_start + 3] == b's'
            && path[name_start + 4] == b'i'
            && path[name_start + 5] == b'o'
            && path[name_start + 6] == b'n'
            && path[name_start + 7] == b'.'
            && path[name_start + 8] == b'd'
            && path[name_start + 9] == b'b')
    {
        return Err(PathError::WrongFileName);
    }

    // Collapse trailing '/' and '/.' components immediately preceding "session.db"
    // to match `std::path::Path::parent()`.
    let parent_end = strip_trailing_slashes_and_dots(path, name_start);

    #[cfg(not(mutant_allow_root_parent))]
    {
        if parent_end <= 1 {
            return Err(PathError::RootParent);
        }
    }

    #[cfg(mutant_allow_root_parent)]
    {
        // Mutant fails to reject `/session.db` or `/./session.db` where parent_end == 1.
        if parent_end == 0 {
            return Err(PathError::RootParent);
        }
    }

    Ok(parent_end)
}

pub proof fn theorem_session_directory_rejects_relative(path: Seq<u8>)
    requires
        path.len() == 0 || path[0] != b'/',
    ensures
        spec_session_directory_range(path) == Err::<int, PathError>(PathError::NotAbsolute),
{
}

pub fn check_session_directory_rejects_bad_inputs() {
    proof {
        reveal_with_fuel(spec_strip_trailing_slashes_and_dots, 8);
    }

    let rel: [u8; 10] = [b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b'];
    let r_rel = session_directory_range(&rel);
    assert(r_rel == Err::<usize, PathError>(PathError::NotAbsolute));

    let dot_rel: [u8; 12] = [b'.', b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b'];
    let r_dot_rel = session_directory_range(&dot_rel);
    assert(r_dot_rel == Err::<usize, PathError>(PathError::NotAbsolute));

    let root_db: [u8; 11] = [b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b'];
    let r_root_db = session_directory_range(&root_db);
    assert(r_root_db == Err::<usize, PathError>(PathError::RootParent));

    let dot_root: [u8; 13] = [
        b'/', b'.', b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b',
    ];
    let r_dot_root = session_directory_range(&dot_root);
    assert(r_dot_root == Err::<usize, PathError>(PathError::RootParent));

    let dot_slash_root: [u8; 14] = [
        b'/', b'.', b'/', b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b',
    ];
    let r_dot_slash_root = session_directory_range(&dot_slash_root);
    assert(r_dot_slash_root == Err::<usize, PathError>(PathError::RootParent));

    let dot_dot_root: [u8; 15] = [
        b'/', b'.', b'/', b'.', b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b',
    ];
    let r_dot_dot_root = session_directory_range(&dot_dot_root);
    assert(r_dot_dot_root == Err::<usize, PathError>(PathError::RootParent));

    let wrong_name: [u8; 11] = [b'/', b'a', b'/', b'o', b't', b'h', b'e', b'r', b'.', b'd', b'b'];
    let r_wrong_name = session_directory_range(&wrong_name);
    assert(r_wrong_name == Err::<usize, PathError>(PathError::WrongFileName));

    // Valid path: `/a/session.db` -> `/a` (end = 2)
    let valid: [u8; 13] = [b'/', b'a', b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b'];
    let r_valid = session_directory_range(&valid);
    assert(r_valid == Ok::<usize, PathError>(2));

    // Trailing `/.` before filename: `/a/./session.db` -> `/a` (end = 2)
    let valid_dot: [u8; 15] = [
        b'/', b'a', b'/', b'.', b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b',
    ];
    let r_valid_dot = session_directory_range(&valid_dot);
    assert(r_valid_dot == Ok::<usize, PathError>(2));

    // Trailing `/.` after filename: `/a/session.db/.` -> `/a` (end = 2)
    let valid_trailing_dot: [u8; 15] = [
        b'/', b'a', b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b', b'/', b'.',
    ];
    let r_valid_trailing_dot = session_directory_range(&valid_trailing_dot);
    assert(r_valid_trailing_dot == Ok::<usize, PathError>(2));

    // Embedded NUL in parent directory matches Unix `std::path::Path::parent()`:
    // `/a\0/session.db` -> `/a\0` (end = 3)
    let nul_parent: [u8; 14] = [
        b'/', b'a', 0u8, b'/', b's', b'e', b's', b's', b'i', b'o', b'n', b'.', b'd', b'b',
    ];
    let r_nul_parent = session_directory_range(&nul_parent);
    assert(r_nul_parent == Ok::<usize, PathError>(3));
}

fn is_lower_hex(b: u8) -> (ok: bool)
    ensures ok <==> spec_is_lower_hex(b)
{
    #[cfg(not(mutant_allow_uppercase_hex))]
    {
        (b'0' <= b && b <= b'9') || (b'a' <= b && b <= b'f')
    }
    #[cfg(mutant_allow_uppercase_hex)]
    {
        (b'0' <= b && b <= b'9') || (b'a' <= b && b <= b'f') || (b'A' <= b && b <= b'F')
    }
}

fn hex_nibble(b: u8) -> (n: u8)
    requires spec_is_lower_hex(b)
    ensures
        n == spec_hex_nibble(b),
        n < 16,
{
    if b'0' <= b && b <= b'9' {
        b - b'0'
    } else {
        b - b'a' + 10
    }
}

fn hex_byte(hi: u8, lo: u8) -> (byte: u8)
    requires
        spec_is_lower_hex(hi),
        spec_is_lower_hex(lo),
    ensures
        byte == ((spec_hex_nibble(hi) * 16 + spec_hex_nibble(lo)) as u8),
        byte == 0 <==> (spec_hex_nibble(hi) == 0 && spec_hex_nibble(lo) == 0),
{
    let h = hex_nibble(hi);
    let l = hex_nibble(lo);
    h * 16 + l
}

pub open spec fn spec_hex_byte(s: Seq<u8>, idx: int) -> u8
    recommends 0 <= idx && 2 * idx + 1 < s.len() && spec_is_lower_hex(s[2 * idx]) && spec_is_lower_hex(s[2 * idx + 1])
{
    ((spec_hex_nibble(s[2 * idx]) * 16 + spec_hex_nibble(s[2 * idx + 1])) as u8)
}

/// Verified model of `capsem-ledger::parse_generation`.
pub fn parse_generation(value: &[u8]) -> (res: Result<Generation, GenerationError>)
    ensures
        match res {
            Ok(gen) => {
                &&& value.len() == GENERATION_HEX_LEN
                &&& !gen.spec_is_zero()
                &&& forall|k: int| 0 <= k < 32 ==> spec_is_lower_hex(value[k])
                &&& forall|i: int| 0 <= i < 16 ==> gen.spec_byte(i) == spec_hex_byte(value@, i)
            }
            Err(GenerationError::InvalidFormat) => {
                value.len() != GENERATION_HEX_LEN
                    || exists|k: int| 0 <= k < 32 && !spec_is_lower_hex(value[k])
            }
            Err(GenerationError::ZeroGeneration) => {
                &&& value.len() == GENERATION_HEX_LEN
                &&& forall|k: int| 0 <= k < 32 ==> spec_is_lower_hex(value[k])
                &&& forall|i: int| 0 <= i < 16 ==> spec_hex_byte(value@, i) == 0
            }
        }
{
    if value.len() != GENERATION_HEX_LEN {
        return Err(GenerationError::InvalidFormat);
    }
    let mut k: usize = 0;
    while k < GENERATION_HEX_LEN
        invariant
            0 <= k <= GENERATION_HEX_LEN,
            value.len() == GENERATION_HEX_LEN,
            forall|j: int| 0 <= j < k ==> spec_is_lower_hex(value[j]),
        decreases GENERATION_HEX_LEN - k
    {
        if !is_lower_hex(value[k]) {
            return Err(GenerationError::InvalidFormat);
        }
        k = k + 1;
    }

    let b0 = hex_byte(value[0], value[1]);
    let b1 = hex_byte(value[2], value[3]);
    let b2 = hex_byte(value[4], value[5]);
    let b3 = hex_byte(value[6], value[7]);
    let b4 = hex_byte(value[8], value[9]);
    let b5 = hex_byte(value[10], value[11]);
    let b6 = hex_byte(value[12], value[13]);
    let b7 = hex_byte(value[14], value[15]);
    let b8 = hex_byte(value[16], value[17]);
    let b9 = hex_byte(value[18], value[19]);
    let b10 = hex_byte(value[20], value[21]);
    let b11 = hex_byte(value[22], value[23]);
    let b12 = hex_byte(value[24], value[25]);
    let b13 = hex_byte(value[26], value[27]);
    let b14 = hex_byte(value[28], value[29]);
    let b15 = hex_byte(value[30], value[31]);

    let gen = Generation(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15);
    if b0 == 0 && b1 == 0 && b2 == 0 && b3 == 0
        && b4 == 0 && b5 == 0 && b6 == 0 && b7 == 0
        && b8 == 0 && b9 == 0 && b10 == 0 && b11 == 0
        && b12 == 0 && b13 == 0 && b14 == 0 && b15 == 0
    {
        return Err(GenerationError::ZeroGeneration);
    }
    Ok(gen)
}

pub proof fn lemma_hex_nibble_injective(a: u8, b: u8)
    requires
        spec_is_lower_hex(a),
        spec_is_lower_hex(b),
        spec_hex_nibble(a) == spec_hex_nibble(b),
    ensures
        a == b,
{
}

pub proof fn theorem_parse_generation_injective(s1: Seq<u8>, s2: Seq<u8>)
    requires
        s1.len() == 32,
        s2.len() == 32,
        forall|k: int| 0 <= k < 32 ==> spec_is_lower_hex(s1[k]),
        forall|k: int| 0 <= k < 32 ==> spec_is_lower_hex(s2[k]),
        forall|i: int| 0 <= i < 16 ==> spec_hex_byte(s1, i) == spec_hex_byte(s2, i),
    ensures
        s1 =~= s2,
{
    assert forall|k: int| 0 <= k < 32 implies s1[k] == s2[k] by {
        let i = k / 2;
        assert(0 <= i < 16);
        assert(spec_hex_byte(s1, i) == spec_hex_byte(s2, i));
        let h1 = spec_hex_nibble(s1[2 * i]);
        let l1 = spec_hex_nibble(s1[2 * i + 1]);
        let h2 = spec_hex_nibble(s2[2 * i]);
        let l2 = spec_hex_nibble(s2[2 * i + 1]);
        assert(h1 < 16 && l1 < 16 && h2 < 16 && l2 < 16);
        assert((h1 * 16 + l1) < 256 && (h2 * 16 + l2) < 256);
        assert(h1 * 16 + l1 == h2 * 16 + l2);
        assert(h1 == h2 && l1 == l2);
        lemma_hex_nibble_injective(s1[2 * i], s2[2 * i]);
        lemma_hex_nibble_injective(s1[2 * i + 1], s2[2 * i + 1]);
    }
}

pub fn check_parse_generation_cases() {
    let valid: [u8; 32] = [
        b'0', b'1', b'0', b'1', b'0', b'1', b'0', b'1',
        b'0', b'1', b'0', b'1', b'0', b'1', b'0', b'1',
        b'0', b'1', b'0', b'1', b'0', b'1', b'0', b'1',
        b'0', b'1', b'0', b'1', b'0', b'1', b'0', b'1',
    ];
    assert forall|k: int| 0 <= k < 32 implies spec_is_lower_hex(valid[k]) by {};
    assert(spec_hex_byte(valid@, 0) == 1);
    let r_valid = parse_generation(&valid);
    assert(r_valid.is_ok());

    let zeros: [u8; 32] = [b'0'; 32];
    assert forall|i: int| 0 <= i < 16 implies spec_hex_byte(zeros@, i) == 0 by {
        assert(zeros[2 * i] == b'0');
        assert(zeros[2 * i + 1] == b'0');
    };
    let r_zeros = parse_generation(&zeros);
    match r_zeros {
        Ok(g) => {
            assert(g.spec_byte(0) == 0 && g.spec_byte(1) == 0 && g.spec_byte(2) == 0 && g.spec_byte(3) == 0
                && g.spec_byte(4) == 0 && g.spec_byte(5) == 0 && g.spec_byte(6) == 0 && g.spec_byte(7) == 0
                && g.spec_byte(8) == 0 && g.spec_byte(9) == 0 && g.spec_byte(10) == 0 && g.spec_byte(11) == 0
                && g.spec_byte(12) == 0 && g.spec_byte(13) == 0 && g.spec_byte(14) == 0 && g.spec_byte(15) == 0);
            assert(false);
        }
        Err(_) => {}
    }

    let upper: [u8; 32] = [
        b'0', b'1', b'0', b'1', b'0', b'1', b'0', b'1',
        b'0', b'1', b'0', b'1', b'0', b'1', b'0', b'1',
        b'0', b'1', b'0', b'1', b'0', b'1', b'0', b'1',
        b'0', b'1', b'0', b'1', b'0', b'1', b'0', b'A',
    ];
    assert(!spec_is_lower_hex(upper[31]));
    let r_upper = parse_generation(&upper);
    assert(r_upper.is_err());
}

/// Verified model of `preinstall::validate_identity`.
pub fn validate_identity(
    target_uid: u32,
    target_home_abs: bool,
    current_uid: u32,
    effective_uid: u32,
) -> (ok: bool)
    ensures
        ok <==> spec_identity_valid(target_uid, target_home_abs, current_uid, effective_uid),
{
    target_uid != 0
        && target_uid == current_uid
        && target_uid == effective_uid
        && target_home_abs
}

} // verus!
