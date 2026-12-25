import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage4
import Collatz.Community.Ledger.BPeelMergeStage14

/-! [lean-i] lean-d9e43b7b3385 stage24 BACKUP do-not-submit until
stages4,14 landed: top oddpart mod3 package. For even
d = 2^k * e (e odd, k >= 1) and any oddpart satisfying the
stage8 spec, b_d := oddpart (3^d - 1) is odd, positive, and
b_d % 3 != 0 (stage14 top identity + stage4 top_mod3_ne_zero),
with 3^d - 1 = 2^(k+2) * b_d. This is the top row of the
stage7 peel package instantiated at oddpart. Abstract only;
Gamma NOT established. mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage24

open CollatzConjecture.BPeelMergeStage4
open CollatzConjecture.BPeelMergeStage14

theorem oddpart_top_package {oddpart : ℕ → ℕ}
    (hspec : ∀ n, 0 < n → Odd (oddpart n) ∧
      ∃ k, n = 2 ^ k * oddpart n)
    {k e : ℕ} (he : Odd e) (hk : 1 ≤ k) :
    Odd (oddpart (3 ^ (2 ^ k * e) - 1)) ∧
      0 < oddpart (3 ^ (2 ^ k * e) - 1) ∧
      oddpart (3 ^ (2 ^ k * e) - 1) % 3 ≠ 0 ∧
      3 ^ (2 ^ k * e) - 1 =
        2 ^ (k + 2) * oddpart (3 ^ (2 ^ k * e) - 1) := by
  obtain ⟨hodd, htop⟩ := oddpart_three_pow_sub_one hspec he hk
  have hd : 1 ≤ 2 ^ k * e := by
    have hepos : 1 ≤ e := by obtain ⟨u, hu⟩ := he; omega
    exact Nat.mul_pos (by positivity) hepos
  refine ⟨hodd, ?_, @top_mod3_ne_zero (2 ^ k * e) (k + 2)
    (fun _ => oddpart (3 ^ (2 ^ k * e) - 1)) hd htop, htop⟩
  obtain ⟨u, hu⟩ := hodd
  omega

end CollatzConjecture.BPeelMergeStage24
