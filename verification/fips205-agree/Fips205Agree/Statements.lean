import SlhVerifyAeneas.Fips205
import Spec.SlhDsa

/-!
What this package claims: two texts of FIPS 205, written separately, give the same verdict.

* `Fips205` is ours. It is what `crates/slh-verify` is proved to follow.
* `Spec` is rust-pq's (`rust-pq/README.md`).

Our text takes SHA-256 and SHAKE256 as arguments. Theirs defines them. So the statements put their
hash functions under our §11, and say nothing about whether those definitions are right.
-/

namespace Fips205Agree

/-- Our bytes as theirs: the same eight bits, in `BitVec 8` instead of `UInt8`. -/
def v (X : Fips205.Bytes) : Spec.Bytes := X.map UInt8.toBitVec
/-- Their bytes as ours. -/
def u (X : Spec.Bytes) : Fips205.Bytes := X.map UInt8.ofBitVec

/-- Algorithm 24 for `SLH-DSA-SHA2-128s`: the same verdict on every message, signature, context and
public key, of any length. -/
def Sha2AgreeStmt : Prop := ∀ M SIG ctx PK : Fips205.Bytes,
  Fips205.slh_verify (Fips205.sha2_128s fun X => u (Spec.sha256 (v X))) M SIG ctx PK =
    Spec.slhVerify Spec.sha2_128s (v M) (v SIG) (v ctx) (v PK)

/-- The same for `SLH-DSA-SHAKE-128s`. Our text gives SHAKE256 a length in bits, theirs in bytes. -/
def ShakeAgreeStmt : Prop := ∀ M SIG ctx PK : Fips205.Bytes,
  Fips205.slh_verify (Fips205.shake_128s fun X l => u (Spec.shake256 (v X) (l / 8))) M SIG ctx PK =
    Spec.slhVerify Spec.shake_128s (v M) (v SIG) (v ctx) (v PK)

end Fips205Agree
