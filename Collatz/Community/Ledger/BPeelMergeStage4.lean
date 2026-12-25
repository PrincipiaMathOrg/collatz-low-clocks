import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage1
import Collatz.Community.Ledger.BPeelMergeStage3

/-! [lean-i] lean-d9e43b7b3385 stage4 BACKUP do-not-submit until
stages1,3 landed: top-step mod-3 class and full peel packaging.
Consumer: `3^d - 1 = 2^k * b d` is the dyadic decomposition of
the top value (LTE supplies `k = 2 + v2 d` for even `d`, a
later-stage input); then `b d % 3 != 0` and stage3 propagates
`b i % 3 != 0` to all `1 <= i <= d`. Scaling: an integer with
`v3 = 1` (so `% 9 != 0`) is not `9 * P` for integer `P`, the
integrality half of the `P_i != odd_i(d)` obstruction.
Abstract only; LTE/Gamma NOT established by this file. -/

namespace CollatzConjecture.BPeelMergeStage4

open CollatzConjecture.BPeelMergeStage1
open CollatzConjecture.BPeelMergeStage3

theorem three_pow_sub_one_mod3 {d : ℕ} (hd : 1 ≤ d) :
    (3 ^ d - 1) % 3 = 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  rw [pow_succ']
  have hpos : 0 < 3 ^ j := by positivity
  omega

theorem top_mod3_ne_zero {d k : ℕ} {b : ℕ → ℕ} (hd : 1 ≤ d)
    (htop : 3 ^ d - 1 = 2 ^ k * b d) : b d % 3 ≠ 0 :=
  mod3_ne_zero_of_dyadic htop (by rw [three_pow_sub_one_mod3 hd]; norm_num)

theorem peel_mod3_all {d k : ℕ} {b : ℕ → ℕ} (hd : 1 ≤ d)
    (htop : 3 ^ d - 1 = 2 ^ k * b d)
    (hstep : ∀ i, 1 ≤ i → i < d → ∃ k, b (i + 1) + 3 ^ i = 2 ^ k * b i) :
    ∀ i, 1 ≤ i → i ≤ d → b i % 3 ≠ 0 :=
  mod3_ne_zero_down (top_mod3_ne_zero hd htop) hstep

theorem not_nine_mul_of_mod9 {Q : ℕ} (hQ : Q % 9 ≠ 0) :
    ¬ ∃ P, Q = 9 * P := by
  rintro ⟨P, rfl⟩
  exact hQ (by omega)

end CollatzConjecture.BPeelMergeStage4
