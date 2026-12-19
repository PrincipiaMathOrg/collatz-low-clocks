import Mathlib

/-!
Bin-reset adversary lower bound (conditional formalization).

Abstract finite-horizon interface: `V m` is the bin-reset adversary value
with `m` steps remaining and `P m` the true joint hitting probability
under the shared coin. The shared-coin coupling is the explicit step
hypothesis; no probabilistic input is proved here.
-/

namespace BinResetAdversaryLowerBound

/-- Finite-horizon comparison: if the adversary value starts below the
true probability and the shared-coin step preserves the comparison, then
the adversary value lower-bounds the true probability at every horizon. -/
theorem adversary_le_true {V P : ℕ → ℝ}
    (h0 : V 0 ≤ P 0)
    (hstep : ∀ m, V m ≤ P m → V (m + 1) ≤ P (m + 1)) :
    ∀ m, V m ≤ P m := by
  intro m
  induction m with
  | zero => exact h0
  | succ m ih => exact hstep m ih

/-- Affine reset form: if both quantities obey the same affine reset
recurrence comparison `V (m+1) ≤ a + b * V m ≤ a + b * P m ≤ P (m+1)`
with `b ≥ 0`, the adversary bound holds at every horizon. -/
theorem adversary_le_true_affine {V P : ℕ → ℝ} {a b : ℝ}
    (hb : 0 ≤ b) (h0 : V 0 ≤ P 0)
    (hV : ∀ m, V (m + 1) ≤ a + b * V m)
    (hP : ∀ m, a + b * P m ≤ P (m + 1)) :
    ∀ m, V m ≤ P m := by
  apply adversary_le_true h0
  intro m hm
  exact le_trans (hV m)
    (le_trans (by
      have := mul_le_mul_of_nonneg_left hm hb
      linarith) (hP m))

/-- Threshold transfer: if the adversary value at some finite horizon
exceeds a threshold `t`, so does the true joint hitting probability. -/
theorem true_gt_of_adversary_gt {V P : ℕ → ℝ} {t : ℝ} {m : ℕ}
    (h0 : V 0 ≤ P 0)
    (hstep : ∀ k, V k ≤ P k → V (k + 1) ≤ P (k + 1))
    (hm : t < V m) :
    t < P m :=
  lt_of_lt_of_le hm (adversary_le_true h0 hstep m)

/-- Affine threshold transfer, combining the reset comparison with a
finite-horizon adversary bound above `t`. -/
theorem true_gt_of_adversary_gt_affine {V P : ℕ → ℝ} {a b t : ℝ} {m : ℕ}
    (hb : 0 ≤ b) (h0 : V 0 ≤ P 0)
    (hV : ∀ k, V (k + 1) ≤ a + b * V k)
    (hP : ∀ k, a + b * P k ≤ P (k + 1))
    (hm : t < V m) :
    t < P m :=
  lt_of_lt_of_le hm (adversary_le_true_affine hb h0 hV hP m)

end BinResetAdversaryLowerBound
