import Collatz.Ledger.EndpointFractionalMoment

/-! # Counting a finite checkpoint preimage by grade and affine error -/

namespace CollatzConjecture

open Finset Function
open scoped BigOperators Classical

/-- All starts in a finite set with a common checkpoint and grade lie
in an interval whose width is the error cap divided by their slope. -/
theorem shortcutCheckpoint_fibre_card_le (P : Finset ℕ) (t y k : ℕ) {D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ n ∈ P, shortcutStep^[t] n = y ∧ shortcutOddCount t n = k ∧
      shortcutAbsoluteEndpointError t n ≤ D) :
    (P.card : ℝ) ≤ 1 + D*(2 : ℝ)^t/(3 : ℝ)^k := by
  by_cases hne : P.Nonempty
  · let a := P.min' hne
    let b := P.max' hne
    have ha : a ∈ P := min'_mem _ _
    have hb : b ∈ P := max'_mem _ _
    have hab : a ≤ b := min'_le _ _ hb
    have hsub : P ⊆ Icc a b := fun n hn => mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
    have hc : P.card ≤ b+1-a := by simpa [Nat.card_Icc] using card_le_card hsub
    have hcR : (P.card : ℝ) ≤ ((b+1-a : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : a ≤ b+1), Nat.cast_add, Nat.cast_one] at hcR
    obtain ⟨hay, hak, hEa⟩ := h a ha
    obtain ⟨hby, hbk, _⟩ := h b hb
    rw [shortcutAbsoluteEndpointError_eq, hay, hak] at hEa
    have hEb := shortcutAbsoluteEndpointError_nonneg t b
    rw [shortcutAbsoluteEndpointError_eq, hby, hbk] at hEb
    have htwo : (0:ℝ) < 2^t := by positivity
    have hthree : (0:ℝ) < 3^k := by positivity
    have hm : (3:ℝ)^k * (b:ℝ)/(2:ℝ)^t - 3^k * (a:ℝ)/2^t ≤ D :=
      (sub_le_sub (sub_nonneg.mp hEb) le_rfl).trans hEa
    have hdiam : (b:ℝ)-(a:ℝ) ≤ D*(2:ℝ)^t/(3:ℝ)^k := by
      apply (le_div_iff₀ hthree).2
      have hm' : (((b:ℝ)-(a:ℝ))*(3:ℝ)^k)/(2:ℝ)^t ≤ D := by
        rw [sub_mul, sub_div, mul_comm (b:ℝ), mul_comm (a:ℝ)]
        exact hm
      exact (div_le_iff₀ htwo).1 hm'
    linarith only [hcR,hdiam]
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    positivity

/-- Preserve the true finite endpoint and odd grade when selecting
the original starts from a finite sampling set. -/
noncomputable def shortcutCheckpointPreimage (P S G : Finset ℕ) (t : ℕ) (D : ℝ) : Finset ℕ :=
  P.filter fun n => shortcutAbsoluteEndpointError t n ≤ D ∧
    shortcutStep^[t] n ∈ S ∧ shortcutOddCount t n ∈ G

/-- An arbitrary downstream set is counted by its cardinality times the
exact sum of the inverse slope bounds for the retained grades. -/
theorem shortcutCheckpointPreimage_card_le (P S G : Finset ℕ) (t : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ((shortcutCheckpointPreimage P S G t D).card : ℝ) ≤
      (S.card : ℝ) * ∑ k ∈ G, (1 + D*(2:ℝ)^t/(3:ℝ)^k) := by
  let Q := P.filter (fun n => shortcutAbsoluteEndpointError t n ≤ D)
  let f := fun n => (shortcutStep^[t] n, shortcutOddCount t n)
  have heq : Q.filter (fun n => f n ∈ S ×ˢ G) = shortcutCheckpointPreimage P S G t D := by
    ext n
    simp only [Q, f, shortcutCheckpointPreimage, mem_filter, mem_product]
    tauto
  rw [← heq, ← sum_card_fiberwise_eq_card_filter Q (S ×ˢ G) f, Nat.cast_sum]
  calc
    _ ≤ ∑ yg ∈ S ×ˢ G, (1 + D*(2:ℝ)^t/(3:ℝ)^yg.2) := by
      apply sum_le_sum
      intro yg _
      apply shortcutCheckpoint_fibre_card_le _ t yg.1 yg.2 hD
      intro n hn
      have hn' : (n ∈ P ∧ shortcutAbsoluteEndpointError t n ≤ D) ∧
          (shortcutStep^[t] n, shortcutOddCount t n) = yg := by
        simpa only [Q, f, mem_filter] using hn
      exact ⟨congrArg Prod.fst hn'.2, congrArg Prod.snd hn'.2, hn'.1.2⟩
    _ = _ := by
      rw [sum_product]
      change (∑ _x ∈ S, ∑ k ∈ G, (1 + D*(2:ℝ)^t/(3:ℝ)^k)) = _
      rw [sum_const, nsmul_eq_mul]

/-- A lower bound on the retained grades gives a single explicit
multiplicity factor. -/
theorem shortcutCheckpointPreimage_card_le_of_grade_floor (P S G : Finset ℕ) (t k₀ : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (hG : ∀ k ∈ G, k₀ ≤ k) :
    ((shortcutCheckpointPreimage P S G t D).card : ℝ) ≤
      (S.card : ℝ)*(G.card : ℝ)*(1 + D*(2:ℝ)^t/(3:ℝ)^k₀) := by
  have hs : (∑ k ∈ G, (1+D*(2:ℝ)^t/(3:ℝ)^k)) ≤
      ∑ _k ∈ G, (1+D*(2:ℝ)^t/(3:ℝ)^k₀) := by
    apply sum_le_sum
    intro k hk
    have hpow : (3:ℝ)^k₀ ≤ (3:ℝ)^k := pow_le_pow_right₀ (by norm_num) (hG k hk)
    have hmul : 0 ≤ D*(2:ℝ)^t := mul_nonneg hD (by positivity)
    have hdiv := div_le_div_of_nonneg_left hmul (by positivity : 0 < (3:ℝ)^k₀) hpow
    linarith only [hdiv]
  rw [sum_const, nsmul_eq_mul] at hs
  exact (shortcutCheckpointPreimage_card_le P S G t hD).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (show 0 ≤ (S.card:ℝ) by positivity))

#print axioms shortcutCheckpoint_fibre_card_le
#print axioms shortcutCheckpointPreimage_card_le
#print axioms shortcutCheckpointPreimage_card_le_of_grade_floor

end CollatzConjecture
