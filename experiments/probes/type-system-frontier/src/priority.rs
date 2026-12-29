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

//! Target 2: Sealed `CorpPriority`, `UserPriority`, and `DefaultPriority` newtypes.
//!
//! Mirrors `crates/capsem-config/src/security_rule_profile.rs`.
//! Private inner fields keep construction inside this module's smart constructors,
//! making out-of-band priorities (`< -1000`, `-9..=9`, `> 1001`) and source-band
//! confusion (`UserPriority` smuggled into `CorpPriority`) compile-time / total invariants.

pub const CORP_PRIORITY_MIN: i32 = -1000;
pub const CORP_PRIORITY_MAX: i32 = -10;
pub const USER_PRIORITY_MIN: i32 = 10;
pub const USER_PRIORITY_MAX: i32 = 1000;
pub const DEFAULT_RULE_PRIORITY: i32 = USER_PRIORITY_MAX + 1;

mod sealed {
    pub trait Sealed {}
}

/// Marker trait implemented strictly for the three sealed priority-band newtypes.
pub trait PriorityBand: sealed::Sealed + Copy + Eq + Ord {
    fn as_i32(self) -> i32;
}

/// Corporate priority band: `-1000..=-10` (private inner field).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CorpPriority(i32);

impl sealed::Sealed for CorpPriority {}
impl PriorityBand for CorpPriority {
    fn as_i32(self) -> i32 {
        self.0
    }
}

impl CorpPriority {
    pub const MIN: Self = Self(CORP_PRIORITY_MIN);
    pub const MAX: Self = Self(CORP_PRIORITY_MAX);

    pub fn try_new(rule_name: &str, raw: i32) -> Result<Self, String> {
        if !(CORP_PRIORITY_MIN..=USER_PRIORITY_MAX).contains(&raw) {
            return Err(format!(
                "rule '{rule_name}' priority {raw} must be between -1000 and 1000"
            ));
        }
        if raw <= CORP_PRIORITY_MAX {
            Ok(Self(raw))
        } else {
            Err(format!("rule '{rule_name}' corp priority {raw} must be <= -10"))
        }
    }

    pub const fn get(self) -> i32 {
        self.0
    }
}

/// User / provider / plugin priority band: `10..=1000` (private inner field).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UserPriority(i32);

impl sealed::Sealed for UserPriority {}
impl PriorityBand for UserPriority {
    fn as_i32(self) -> i32 {
        self.0
    }
}

impl UserPriority {
    pub const MIN: Self = Self(USER_PRIORITY_MIN);
    pub const MAX: Self = Self(USER_PRIORITY_MAX);

    pub fn try_new(rule_name: &str, raw: i32) -> Result<Self, String> {
        if !(CORP_PRIORITY_MIN..=USER_PRIORITY_MAX).contains(&raw) {
            return Err(format!(
                "rule '{rule_name}' priority {raw} must be between -1000 and 1000"
            ));
        }
        if raw < 0 {
            Err(format!(
                "rule '{rule_name}' user/plugin priority {raw} cannot use negative priority"
            ))
        } else if raw >= USER_PRIORITY_MIN {
            Ok(Self(raw))
        } else {
            Err(format!(
                "rule '{rule_name}' user/plugin priority {raw} must be >= 10"
            ))
        }
    }

    pub const fn get(self) -> i32 {
        self.0
    }
}

/// Built-in / named-default priority band: singleton `1001` (zero-sized proof token).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct DefaultPriority(());

impl sealed::Sealed for DefaultPriority {}
impl PriorityBand for DefaultPriority {
    fn as_i32(self) -> i32 {
        DEFAULT_RULE_PRIORITY
    }
}

impl DefaultPriority {
    pub const VALUE: Self = Self(());

    pub const fn get(self) -> i32 {
        DEFAULT_RULE_PRIORITY
    }
}

/// Priorities a non-corporate source (`User` or `BuiltinDefault`) is permitted to mint.
/// Notice `CorpPriority` is absent: a user compiler returning `NonCorpPriority`
/// cannot produce a corporate-band priority even by logic bug.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NonCorpPriority {
    User(UserPriority),
    Default(DefaultPriority),
}

impl NonCorpPriority {
    pub const fn into_compiled(self) -> CompiledRulePriority {
        match self {
            Self::User(p) => CompiledRulePriority::User(p),
            Self::Default(p) => CompiledRulePriority::Default(p),
        }
    }
}

/// Total compiled priority across all three disjoint bands.
/// Derived `Ord` orders `Corp(_) < User(_) < Default(_)` by discriminant first,
/// guaranteeing corporate dominance structurally as well as numerically.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompiledRulePriority {
    Corp(CorpPriority),
    User(UserPriority),
    Default(DefaultPriority),
}

impl CompiledRulePriority {
    pub const fn as_i32(self) -> i32 {
        match self {
            Self::Corp(p) => p.get(),
            Self::User(p) => p.get(),
            Self::Default(p) => p.get(),
        }
    }
}

/// Function accepting only a `CorpPriority` — passing a `UserPriority` is a type error.
pub const fn require_corp_band(priority: CorpPriority) -> CompiledRulePriority {
    CompiledRulePriority::Corp(priority)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_band_partition_and_strict_dominance() {
        for raw in -1050..=1050 {
            let corp = CorpPriority::try_new("r", raw);
            let user = UserPriority::try_new("r", raw);
            assert_eq!(corp.is_ok(), (-1000..=-10).contains(&raw));
            assert_eq!(user.is_ok(), (10..=1000).contains(&raw));
            assert!(!(corp.is_ok() && user.is_ok()), "bands must be disjoint at {raw}");
        }

        let weakest_corp = CompiledRulePriority::Corp(CorpPriority::MAX);
        let strongest_user = CompiledRulePriority::User(UserPriority::MIN);
        let builtin_default = CompiledRulePriority::Default(DefaultPriority::VALUE);

        assert!(weakest_corp < strongest_user);
        assert!(strongest_user < builtin_default);
        assert!(weakest_corp.as_i32() < strongest_user.as_i32());
        assert!(strongest_user.as_i32() < builtin_default.as_i32());
    }
}
