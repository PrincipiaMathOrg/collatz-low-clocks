import Mathlib

namespace CollatzConjecture.Fe71MarginMonotonicity

-- Abstract conditional form of n-7c501ab09f (thinking-n fe71 slice3).
-- DT = 179 and QT = 306 are the abstract DP bounds. The finite-check
-- equality HB = H at dep20 states is an explicit hypothesis below; it is
-- NOT established here. Gamma is likewise not established here.

theorem child_t_eq {D : ℕ} (hD : D ≤ 80) :
    min 40 (179 - D) = 40 := by
  omega

theorem parent_t_eq {D : ℕ} (hD : D ≤ 76) :
    min 41 (179 - D) = 41 := by
  omega

theorem eband_counts_total :
    834 + 835 + 818 + 722 + 1665 = 4874 := by
  norm_num

-- If the dep20 finite check gives HB = H at the child state and the
-- potential is the HB value there (maximum over t attained at t_c),
-- then the child potential equals the H value.
theorem pot_child_eq_H {H HB : ℕ → ℕ → ℕ → ℝ} {D Q : ℕ}
    (hgap : HB D Q (min 40 (179 - D)) = H D Q (min 40 (179 - D)))
    {potChild : ℝ}
    (hpot : potChild = HB D Q (min 40 (179 - D))) :
    potChild = H D Q (min 40 (179 - D)) := by
  rw [hpot, hgap]

-- Margin monotonicity along an exact dep19 -> dep20 step, conditional on:
--   * the finite-check gap equality HB = H at the child (explicit hyp),
--   * pot(child) = HB[child][t_c] (max attained at t_c),
--   * the abstract DP option inequality: the exact step taken is one
--     abstract option, so gamma_d / 2^e_parent + H[child][t_c]
--     <= pot(parent),
--   * the margin definitions from the note.
-- Conclusion: pot(parent) >= gamma_d / 2^e_parent + pot(child) and
-- marg(child) <= marg(parent).
theorem margin_monotone {H HB : ℕ → ℕ → ℕ → ℝ} {D Q e : ℕ}
    {gamma potParent potChild margParent margChild Cparent creq : ℝ}
    (hgap : HB D Q (min 40 (179 - D)) = H D Q (min 40 (179 - D)))
    (hpot : potChild = HB D Q (min 40 (179 - D)))
    (hdp : gamma / (2 : ℝ) ^ e + H D Q (min 40 (179 - D)) ≤ potParent)
    (hmargChild : margChild
      = Cparent + gamma / (2 : ℝ) ^ e + potChild - creq)
    (hmargParent : margParent = Cparent + potParent - creq) :
    gamma / (2 : ℝ) ^ e + potChild ≤ potParent
      ∧ margChild ≤ margParent := by
  have hchild : potChild = H D Q (min 40 (179 - D)) :=
    pot_child_eq_H hgap hpot
  constructor
  · rw [hchild]
    exact hdp
  · rw [hmargChild, hmargParent, hchild]
    linarith

-- Hence a dep20 child margin is bounded by any bound on the dep19
-- parent margin (the margMax form used in the note), under the same
-- explicit hypotheses.
theorem marg_child_le_of_parent_le {H HB : ℕ → ℕ → ℕ → ℝ} {D Q e : ℕ}
    {gamma potParent potChild margParent margChild Cparent creq M : ℝ}
    (hgap : HB D Q (min 40 (179 - D)) = H D Q (min 40 (179 - D)))
    (hpot : potChild = HB D Q (min 40 (179 - D)))
    (hdp : gamma / (2 : ℝ) ^ e + H D Q (min 40 (179 - D)) ≤ potParent)
    (hmargChild : margChild
      = Cparent + gamma / (2 : ℝ) ^ e + potChild - creq)
    (hmargParent : margParent = Cparent + potParent - creq)
    (hM : margParent ≤ M) :
    margChild ≤ M :=
  le_trans (margin_monotone hgap hpot hdp hmargChild hmargParent).2 hM

end CollatzConjecture.Fe71MarginMonotonicity
