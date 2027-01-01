import Mathlib

/-!
# Two-level cycles: `Λ ≤ (1 + ln K)/3` (part 29, §1)

The `K` odd states of a cycle are distinct positive integers. For any finite set `s` of positive
integers, `∑_{x ∈ s} 1/x ≤ H_{|s|}` (`sum_inv_le_harmonic`: remove the largest element, which is
at least `|s|`), and `H_K ≤ 1 + ln K` (Mathlib's `harmonic_le_one_add_log`). With
`ln(1+t) ≤ t` this gives `Λ = ∑ ln(1 + 1/(3x_i)) ≤ (1 + ln K)/3` (`lam_le`), as used in
n-87a4d9ef0f, §1.
-/

namespace CollatzConjecture.TwoLevelHarmonic

open Finset

theorem sum_inv_le_harmonic (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    ∑ x ∈ s, (1 : ℝ) / x ≤ ∑ i ∈ range s.card, (1 : ℝ) / ((i : ℝ) + 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hpos : ∀ x ∈ s, 0 < x := fun x hx => hs x (mem_insert_of_mem hx)
    have hcard : s.card + 1 ≤ a := by
      have hsub : s ⊆ Finset.Ico 1 a := by
        intro x hx
        simp only [Finset.mem_Ico]
        exact ⟨hpos x hx, hlt x hx⟩
      have h3 : s.card ≤ (Finset.Ico 1 a).card := card_le_card hsub
      rw [Nat.card_Ico] at h3
      have h4 : 0 < a := by
        rcases s.eq_empty_or_nonempty with he | ⟨y, hy⟩
        · exact hs a (mem_insert_self a s)
        · exact lt_of_le_of_lt (Nat.zero_le y) (hlt y hy)
      omega
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ]
    have h1 : (1 : ℝ) / a ≤ 1 / ((s.card : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hcard
    linarith [ih hpos]

theorem harmonic_real_le (K : ℕ) :
    ∑ i ∈ range K, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  have e : ((harmonic K : ℚ) : ℝ) = ∑ i ∈ range K, (1 : ℝ) / ((i : ℝ) + 1) := by
    simp [harmonic]
  rw [← e]; exact h

theorem lam_le (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    ∑ x ∈ s, Real.log (1 + 1 / (3 * (x : ℝ))) ≤ (1 + Real.log s.card) / 3 := by
  have h1 : ∑ x ∈ s, Real.log (1 + 1 / (3 * (x : ℝ))) ≤ ∑ x ∈ s, (1 : ℝ) / x / 3 := by
    apply sum_le_sum
    intro x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast hs x hx
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)))
    have e : (1 : ℝ) / (3 * x) = 1 / x / 3 := by field_simp
    linarith
  rw [← sum_div] at h1
  have h2 := le_trans (sum_inv_le_harmonic s hs) (harmonic_real_le s.card)
  linarith

end CollatzConjecture.TwoLevelHarmonic
