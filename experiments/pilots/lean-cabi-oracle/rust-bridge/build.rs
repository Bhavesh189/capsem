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

use std::path::PathBuf;

fn main() {
    println!("cargo:rerun-if-env-changed=CAPSEM_LEAN_CABI_LIB_DIR");
    let lib_dir = std::env::var("CAPSEM_LEAN_CABI_LIB_DIR").unwrap_or_else(|_| {
        let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        p.push("../build");
        p.to_string_lossy().into_owned()
    });
    println!("cargo:rustc-link-search=native={lib_dir}");
    println!("cargo:rustc-link-lib=dylib=capsem_lean_cabi");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{lib_dir}");
}
