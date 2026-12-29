// Copyright 2026 Google LLC
// SPDX-License-Identifier: Apache-2.0
//! Audited Cryptographic, CSPRNG & Async Transport TCB (`<= 80` LoC).
//! Every `#[verifier::external_body]` in Pilot C-04 is isolated in this single file.
use vstd::prelude::*;
use crate::spec::*;

verus! {

/// Models `GrantAuthority::new_handle` (`grants.rs:257-265`): fills 32 bytes from
/// `capsem_crypto::random::fill` and rejects collisions with existing grant handles.
#[verifier::external_body]
pub fn sys_csprng_fresh_handle(existing_handles: &Vec<u64>) -> (res: Result<u64, GrantError>)
    ensures
        match res {
            Ok(h) => h != 0u64 && !existing_handles@.contains(h),
            Err(e) => e == GrantError::Unavailable,
        },
{ unimplemented!() }

/// Models `capsem_logger::credential_reference(provider.as_str(), raw_value)`
/// (`credential_broker.rs:51, 259`): domain-separated `credential:blake3:<64-hex>` digest.
#[verifier::external_body]
pub fn sys_blake3_credential_ref(provider: CredentialProvider, raw_value: &Vec<u8>) -> (cred_ref: Vec<u8>)
    ensures
        cred_ref@ == spec_blake3_ref(provider, raw_value@),
        spec_is_broker_reference(cred_ref@),
        forall|i: int| 0 <= i < cred_ref@.len() ==> cred_ref@[i] != b'%' && cred_ref@[i] != b'+',
{ unimplemented!() }

/// Models the async OAuth refresh/lease acquisition boundary `grant.connection.access(now).await`
/// (`grants.rs:309` + `connection.rs:152-208`) between Lock 1 and Lock 2 of `with_token`.
#[verifier::external_body]
pub fn sys_oauth_acquire_lease(
    conn_before: Ghost<SpecOAuthConn>,
    now: u64,
) -> (res: Result<ExecAccessLease, GrantError>)
    ensures
        match res {
            Ok(lease) => {
                lease.revision >= 1u64
                && lease.authorization_generation == conn_before@.generation
                && conn_before@.connected
                && !conn_before@.denied
            }
            Err(e) => e == GrantError::Denied,
        },
{ unimplemented!() }

} // verus!
