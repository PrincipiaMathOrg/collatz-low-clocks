import Mathlib

/- [lean-f] lean-e0b640307e8c: mw sum bound mw_full <= mw_0 + mw_1
   plus defect (max) form, abstract finite supports (consumer:
   6225 amended classifier, n-aca45d0b49). Rows in S0 cap S1 are
   convex mixtures lam*v0 + (1-lam)*v1; one-sided rows keep their
   own value (absent term omitted). Weights w >= 0, normalized by
   the support weight sum. Abstract only: no census, no proxy
   identification, StepOnS/Gamma NOT established. -/

namespace MwSumBound

variable {ι : Type*} [DecidableEq ι] {S0 S1 : Finset ι} {w v0 v1 vfull lam : ι → ℝ}

/-- Weighted mean absolute value on a support: sum of
    (w i / sum w) * |v i| over the support. -/
noncomputable def mw (S : Finset ι) (w v : ι → ℝ) : ℝ :=
  (∑ i ∈ S, w i * |v i|) / (∑ i ∈ S, w i)

theorem mw_eq_sum_wt (S : Finset ι) (w v : ι → ℝ) :
    mw S w v = ∑ i ∈ S, (w i / ∑ j ∈ S, w j) * |v i| := by
  rw [mw, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Pointwise bound on the union: the full weighted term is at
    most the sum of the two half terms present at that row. -/
theorem pointwise_weighted_le
    (hw : ∀ i, 0 ≤ w i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hmix : ∀ i ∈ S0, i ∈ S1 →
      vfull i = lam i * v0 i + (1 - lam i) * v1 i)
    (honly0 : ∀ i ∈ S0, i ∉ S1 → vfull i = v0 i)
    (honly1 : ∀ i ∈ S1, i ∉ S0 → vfull i = v1 i)
    {i : ι} (hi : i ∈ S0 ∪ S1) :
    w i * |vfull i| ≤
      (if i ∈ S0 then w i * |v0 i| else 0) +
        (if i ∈ S1 then w i * |v1 i| else 0) := by
  by_cases hi0 : i ∈ S0
  · by_cases hi1 : i ∈ S1
    · rw [if_pos hi0, if_pos hi1, hmix i hi0 hi1]
      have h1lam : 0 ≤ 1 - lam i := by linarith [hlam1 i]
      have habs : |lam i * v0 i + (1 - lam i) * v1 i| ≤
          lam i * |v0 i| + (1 - lam i) * |v1 i| := by
        calc |lam i * v0 i + (1 - lam i) * v1 i|
            ≤ |lam i * v0 i| + |(1 - lam i) * v1 i| := abs_add_le _ _
          _ = lam i * |v0 i| + (1 - lam i) * |v1 i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hlam0 i),
                abs_of_nonneg h1lam]
      have hle0 : w i * (lam i * |v0 i|) ≤ w i * |v0 i| := by
        have h : lam i * |v0 i| ≤ |v0 i| := by
          have h' := mul_le_mul_of_nonneg_right (hlam1 i) (abs_nonneg (v0 i))
          simpa using h'
        exact mul_le_mul_of_nonneg_left h (hw i)
      have hle1 : w i * ((1 - lam i) * |v1 i|) ≤ w i * |v1 i| := by
        have h : (1 - lam i) * |v1 i| ≤ |v1 i| := by
          have h' := mul_le_mul_of_nonneg_right
            (show 1 - lam i ≤ 1 by linarith [hlam0 i]) (abs_nonneg (v1 i))
          simpa using h'
        exact mul_le_mul_of_nonneg_left h (hw i)
      have hmul := mul_le_mul_of_nonneg_left habs (hw i)
      rw [mul_add] at hmul
      linarith
    · rw [if_pos hi0, if_neg hi1, honly0 i hi0 hi1]
      simp
  · have hi1 : i ∈ S1 := by
      rcases Finset.mem_union.mp hi with h | h
      · exact absurd h hi0
      · exact h
    rw [if_neg hi0, if_pos hi1, honly1 i hi1 hi0]
    simp

theorem sum_weighted_le
    (hw : ∀ i, 0 ≤ w i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hmix : ∀ i ∈ S0, i ∈ S1 →
      vfull i = lam i * v0 i + (1 - lam i) * v1 i)
    (honly0 : ∀ i ∈ S0, i ∉ S1 → vfull i = v0 i)
    (honly1 : ∀ i ∈ S1, i ∉ S0 → vfull i = v1 i) :
    (∑ i ∈ S0 ∪ S1, w i * |vfull i|) ≤
      (∑ i ∈ S0, w i * |v0 i|) + (∑ i ∈ S1, w i * |v1 i|) := by
  have hsum := Finset.sum_le_sum
    (fun i hi => pointwise_weighted_le hw hlam0 hlam1 hmix honly0 honly1 hi)
  rw [Finset.sum_add_distrib] at hsum
  have e0 : (∑ i ∈ S0 ∪ S1, (if i ∈ S0 then w i * |v0 i| else 0)) =
      ∑ i ∈ S0, w i * |v0 i| := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos hi]
    · intro i _ hi0
      rw [if_neg hi0]
  have e1 : (∑ i ∈ S0 ∪ S1, (if i ∈ S1 then w i * |v1 i| else 0)) =
      ∑ i ∈ S1, w i * |v1 i| := by
    rw [← Finset.sum_subset Finset.subset_union_right]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos hi]
    · intro i _ hi1
      rw [if_neg hi1]
  rw [e0, e1] at hsum
  exact hsum

/-- Division step: for nonnegative numerator and a support weight
    sum no larger than the full weight sum, normalizing by the
    full sum only shrinks the ratio (zero denominators give the
    Lean value 0 on the side whose numerator then vanishes). -/
theorem div_le_div_of_weight_le {A W Wf : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hWf : 0 ≤ Wf) (hle : W ≤ Wf)
    (hzero : W = 0 → A = 0) :
    A / Wf ≤ A / W := by
  by_cases hWf0 : Wf = 0
  · have hW0 : W = 0 := le_antisymm (by rw [hWf0] at hle; exact hle) hW
    rw [hzero hW0]
    simp
  · by_cases hW0 : W = 0
    · rw [hzero hW0]
      simp
    · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
      have hWfpos : 0 < Wf := lt_of_le_of_ne hWf (Ne.symm hWf0)
      rw [div_le_iff₀ hWfpos, div_mul_eq_mul_div, le_div_iff₀ hWpos]
      have h := mul_le_mul_of_nonneg_left hle hA
      linarith

/-- Main bound: mw_full <= mw_0 + mw_1. The sum form is sharp:
    mw_full <= max mw_h is false in general (n-aca45d0b49). -/
theorem mw_full_le_sum
    (hw : ∀ i, 0 ≤ w i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hmix : ∀ i ∈ S0, i ∈ S1 →
      vfull i = lam i * v0 i + (1 - lam i) * v1 i)
    (honly0 : ∀ i ∈ S0, i ∉ S1 → vfull i = v0 i)
    (honly1 : ∀ i ∈ S1, i ∉ S0 → vfull i = v1 i) :
    mw (S0 ∪ S1) w vfull ≤ mw S0 w v0 + mw S1 w v1 := by
  set A := ∑ i ∈ S0 ∪ S1, w i * |vfull i| with hAdef
  set A0 := ∑ i ∈ S0, w i * |v0 i| with hA0def
  set A1 := ∑ i ∈ S1, w i * |v1 i| with hA1def
  set W := ∑ i ∈ S0 ∪ S1, w i with hWdef
  set W0 := ∑ i ∈ S0, w i with hW0def
  set W1 := ∑ i ∈ S1, w i with hW1def
  have hA0nn : 0 ≤ A0 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (abs_nonneg _))
  have hA1nn : 0 ≤ A1 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (abs_nonneg _))
  have hWnn : 0 ≤ W := Finset.sum_nonneg (fun i _ => hw i)
  have hW0nn : 0 ≤ W0 := Finset.sum_nonneg (fun i _ => hw i)
  have hW1nn : 0 ≤ W1 := Finset.sum_nonneg (fun i _ => hw i)
  have hW0le : W0 ≤ W :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun i _ _ => hw i)
  have hW1le : W1 ≤ W :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun i _ _ => hw i)
  have hsum := sum_weighted_le hw hlam0 hlam1 hmix honly0 honly1
  have hzero0 : W0 = 0 → A0 = 0 := by
    intro h
    have hall : ∀ i ∈ S0, w i = 0 := by
      have h' := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => hw i)).mp h
      exact h'
    apply Finset.sum_eq_zero
    intro i hi
    rw [hall i hi]
    simp
  have hzero1 : W1 = 0 → A1 = 0 := by
    intro h
    have hall : ∀ i ∈ S1, w i = 0 := by
      have h' := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => hw i)).mp h
      exact h'
    apply Finset.sum_eq_zero
    intro i hi
    rw [hall i hi]
    simp
  have hdiv0 : A0 / W ≤ A0 / W0 :=
    div_le_div_of_weight_le hA0nn hW0nn hWnn hW0le hzero0
  have hdiv1 : A1 / W ≤ A1 / W1 :=
    div_le_div_of_weight_le hA1nn hW1nn hWnn hW1le hzero1
  have hmain : A / W ≤ A0 / W + A1 / W := by
    by_cases hW0' : W = 0
    · have hA' : A = 0 := by
        have hall : ∀ i ∈ S0 ∪ S1, w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp hW0'
        apply Finset.sum_eq_zero
        intro i hi
        rw [hall i hi]
        simp
      rw [hA', hW0']
      simp
    · have hWpos : 0 < W := lt_of_le_of_ne hWnn (Ne.symm hW0')
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsum hWpos.le
  show A / W ≤ A0 / W0 + A1 / W1
  linarith

/-- Defect form, threshold version: a common bound on both halves
    bounds every full row. -/
theorem defect_le_of_forall
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hmix : ∀ i ∈ S0, i ∈ S1 →
      vfull i = lam i * v0 i + (1 - lam i) * v1 i)
    (honly0 : ∀ i ∈ S0, i ∉ S1 → vfull i = v0 i)
    (honly1 : ∀ i ∈ S1, i ∉ S0 → vfull i = v1 i)
    {thr : ℝ}
    (h0 : ∀ i ∈ S0, |v0 i| ≤ thr)
    (h1 : ∀ i ∈ S1, |v1 i| ≤ thr)
    {i : ι} (hi : i ∈ S0 ∪ S1) :
    |vfull i| ≤ thr := by
  by_cases hi0 : i ∈ S0
  · by_cases hi1 : i ∈ S1
    · rw [hmix i hi0 hi1]
      have h1lam : 0 ≤ 1 - lam i := by linarith [hlam1 i]
      have habs : |lam i * v0 i + (1 - lam i) * v1 i| ≤
          lam i * |v0 i| + (1 - lam i) * |v1 i| := by
        calc |lam i * v0 i + (1 - lam i) * v1 i|
            ≤ |lam i * v0 i| + |(1 - lam i) * v1 i| := abs_add_le _ _
          _ = lam i * |v0 i| + (1 - lam i) * |v1 i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hlam0 i),
                abs_of_nonneg h1lam]
      have ha := mul_le_mul_of_nonneg_left (h0 i hi0) (hlam0 i)
      have hb := mul_le_mul_of_nonneg_left (h1 i hi1) h1lam
      linarith
    · rw [honly0 i hi0 hi1]
      exact h0 i hi0
  · have hi1 : i ∈ S1 := by
      rcases Finset.mem_union.mp hi with h | h
      · exact absurd h hi0
      · exact h
    rw [honly1 i hi1 hi0]
    exact h1 i hi1

/-- Defect form, max version for nonempty supports:
    max over the union of |vfull| is at most
    max (max over S0 of |v0|) (max over S1 of |v1|). -/
theorem defect_sup_le_max
    (hS0 : S0.Nonempty) (hS1 : S1.Nonempty)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hmix : ∀ i ∈ S0, i ∈ S1 →
      vfull i = lam i * v0 i + (1 - lam i) * v1 i)
    (honly0 : ∀ i ∈ S0, i ∉ S1 → vfull i = v0 i)
    (honly1 : ∀ i ∈ S1, i ∉ S0 → vfull i = v1 i) :
    (S0 ∪ S1).sup' (hS0.mono Finset.subset_union_left)
        (fun i => |vfull i|) ≤
      max (S0.sup' hS0 (fun i => |v0 i|))
        (S1.sup' hS1 (fun i => |v1 i|)) := by
  apply Finset.sup'_le
  intro i hi
  apply defect_le_of_forall hlam0 hlam1 hmix honly0 honly1 _ _ hi
  · intro j hj
    exact le_trans (Finset.le_sup' (fun j => |v0 j|) hj) (le_max_left _ _)
  · intro j hj
    exact le_trans (Finset.le_sup' (fun j => |v1 j|) hj) (le_max_right _ _)

end MwSumBound

#print axioms MwSumBound.mw_full_le_sum
#print axioms MwSumBound.defect_sup_le_max
