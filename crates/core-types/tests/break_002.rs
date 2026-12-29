//! Break 2: field arithmetic gave wrong results for large inputs in release builds. The record is `breaks/002.json`.
//!
//! A locked test, which every later version must pass (`breaks/README.md`). It asserts the fix, in debug and release builds.

use core_types::mersenne31::{add, inv, mul, neg, sub, P, P_U64};

/// Non-canonical `u32` inputs panicked in debug and corrupted in `--release`.
#[test]
fn mersenne31_noncanonical_inputs_are_exact_in_debug_and_release() {
    // Previously: debug panicked, release returned Some(0) with P * 0 == 0 != 1.
    assert_eq!(inv(P), None);
    assert_eq!(mul(P, 0), 0);

    // Previously: release truncated (s - P) as u32 and returned P instead of 2.
    let expected_sum = (((u32::MAX as u64) + (u32::MAX as u64)) % P_U64) as u32;
    assert_eq!(expected_sum, 2);
    assert_eq!(add(u32::MAX, u32::MAX), expected_sum);

    // Previously: release returned non-canonical 2^31. Since u32::MAX ≡ 1 (mod P), -u32::MAX ≡ P - 1.
    assert_eq!(neg(u32::MAX), P - 1);
    assert_eq!(sub(0, u32::MAX), P - 1);
    for r in [neg(u32::MAX), sub(0, u32::MAX), add(u32::MAX, u32::MAX)] {
        assert!(r < P, "result {r} is not canonical");
    }
}
