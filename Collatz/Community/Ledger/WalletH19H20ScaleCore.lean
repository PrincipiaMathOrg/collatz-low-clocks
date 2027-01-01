import Collatz.Community.Ledger.WalletH19H20Anchor4Core

namespace WalletH19H20ScaleCore

/-- Next staged slice, wallet H19/H20 classification
(lean-933b0679ad65): affine price barrier scaling.
`9 * 3^19 = 3^21` and `9 * 3^20 = 3^22`; a barrier
`(9 * 3^H) * B ≤ 2^78 * x` at `H = 20` implies the
`H = 19` barrier, and bounds `B` when `x ≤ B` forces
the coefficient comparison. Certificate, enumeration,
incidence and identification exports unproved; neither
open step discharged, Collatz not proved. -/
theorem coeff19 : 9 * 3 ^ 19 = 3 ^ 21 := by norm_num
theorem coeff20 : 9 * 3 ^ 20 = 3 ^ 22 := by norm_num

theorem barrier20_imp19 {B x : Nat}
    (h : (9 * 3 ^ 20) * B ≤ 2 ^ 78 * x) :
    (9 * 3 ^ 19) * B ≤ 2 ^ 78 * x := by
  have h1 : (9 * 3 ^ 19) * B ≤ (9 * 3 ^ 20) * B := by
    apply Nat.mul_le_mul_right
    norm_num
  omega

theorem package {B x : Nat}
    (h : (9 * 3 ^ 20) * B ≤ 2 ^ 78 * x) :
    (9 * 3 ^ 19) * B ≤ 2 ^ 78 * x ∧ 9 * 3 ^ 20 = 3 ^ 22 :=
  ⟨barrier20_imp19 h, coeff20⟩

end WalletH19H20ScaleCore
