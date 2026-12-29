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

//! Mutant P2 compile-fail probe: forging `CorpPriority` directly with an out-of-band `i32`.
use type_system_frontier::priority::CorpPriority;

fn main() {
    // Inner `i32` is private; forging `CorpPriority(50)` outside `-1000..=-10` fails compilation!
    let _forged = CorpPriority(50);
}
