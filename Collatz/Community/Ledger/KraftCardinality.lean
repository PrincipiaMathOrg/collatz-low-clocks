import Mathlib
import Collatz.Community.Routes.KraftMatching

namespace CollatzConjecture.KraftCardinality

open scoped BigOperators

/-- An integer supporting line for the dyadic exponential. -/
theorem dyadic_tangent (S k : ℕ) :
    (1 : ℝ) + S - k ≤ (2 : ℝ) ^ S * (1 / 2 : ℝ) ^ k := by
  have hp (d : ℕ) : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [pow_succ]
      push_cast
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
  by_cases h : k ≤ S
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    have he : (2 : ℝ) ^ k * (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ d := by
      calc
        _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ d := by ring
        _ = _ := by rw [hc, one_mul]
    rw [pow_add, he]
    push_cast
    nlinarith [hp d]
  · have hk : S + 1 ≤ k := by omega
    have hk' : (S : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ S * (1 / 2 : ℝ) ^ k := by positivity
    linarith

/-- Kraft mass and an average-cost budget bound the number of finite labels. -/
theorem card_le_two_pow_of_kraft {ι : Type} [Fintype ι]
    (cost : ι → ℕ) (S : ℕ)
    (hbudget : ∑ i, cost i ≤ S * Fintype.card ι)
    (hkraft : ∑ i, (1 / 2 : ℝ) ^ cost i ≤ 1) :
    Fintype.card ι ≤ 2 ^ S := by
  classical
  have hb : (∑ i, (cost i : ℝ)) ≤ (S : ℝ) * Fintype.card ι := by
    exact_mod_cast hbudget
  have hleft : (Fintype.card ι : ℝ) ≤ ∑ i, ((1 : ℝ) + S - cost i) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith
  have hright : (∑ i, ((1 : ℝ) + S - cost i)) ≤ (2 : ℝ) ^ S := by
    calc
      _ ≤ ∑ i, (2 : ℝ) ^ S * (1 / 2 : ℝ) ^ cost i :=
        Finset.sum_le_sum (fun i _ => dyadic_tangent S (cost i))
      _ = (2 : ℝ) ^ S * ∑ i, (1 / 2 : ℝ) ^ cost i := by rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ S := by
        have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ S := by positivity
        nlinarith
  have hc : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ S := hleft.trans hright
  exact_mod_cast hc

end CollatzConjecture.KraftCardinality
