import Mathlib

/-! [lean-c] Stage 104 for lean-18a4a177c455: identification-gap
counterexample. The count hypotheses hsr/hrk/hrle/hD alone do NOT
imply the hcase ratio range 2 < (3/2)^k / 2^(s+delta) <= 3:
s=0, delta=1, r=1, k=1, D=3 satisfies them with ratio 3/4.
Hence ratio/case identification must come from the paper-side
z*/counts identification, not from counts alone. This does not
discharge hcase; extremality/Gamma NOT established. -/

namespace CollatzConjecture.ThrDCountsRatioGap

theorem counts_do_not_imply_ratio_range :
    ¬ ∀ s delta r k D : ℕ, s < r → r ≤ k → r ≤ 2 * s + delta →
      3 ≤ D → 2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧
        ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3 := by
  intro h
  have h1 := h 0 1 1 1 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1

end CollatzConjecture.ThrDCountsRatioGap
