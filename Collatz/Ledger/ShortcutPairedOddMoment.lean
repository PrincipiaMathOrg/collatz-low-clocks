import Collatz.Ledger.ShortcutEndpointChildren

/-! # The joint odd-count moment for a translated pair -/

namespace CollatzConjecture

open Finset Function

/-- Count times at which the two shortcut inputs have different parity. -/
def shortcutMixedParityCount (t n d : ℕ) : ℕ :=
  ∑ j ∈ range t, if (Even (shortcutStep^[j] n) ↔ Even (shortcutStep^[j] (n + d))) then 0 else 1

private theorem shortcutParity_flip_at_child (t n : ℕ) :
    Even (shortcutStep^[t] (n + 2 ^ t)) ↔ ¬ Even (shortcutStep^[t] n) := by
  have hshift := shortcutIterate_add_pow t n 1
  rw [mul_one, mul_one, shortcutSlope_eq_three_pow] at hshift
  rw [hshift, Nat.even_iff, Nat.even_iff]
  have hodd : Odd ((3 : ℕ) ^ shortcutOddCount t n) := (by decide : Odd (3 : ℕ)).pow
  have hmod := Nat.odd_iff.mp hodd
  omega

private theorem shortcutMixedParityCount_child (t n d : ℕ) :
    shortcutMixedParityCount t (n + 2 ^ t) d = shortcutMixedParityCount t n d := by
  unfold shortcutMixedParityCount
  apply sum_congr rfl
  intro j hj
  have hlt : j < t := mem_range.mp hj
  have h₁ := shortcut_parity_before_of_add_pow hlt n 1
  have h₂ := shortcut_parity_before_of_add_pow hlt (n + d) 1
  rw [mul_one] at h₁ h₂
  rw [show n + 2 ^ t + d = n + d + 2 ^ t by omega]
  simp only [h₁, h₂]

private theorem shortcutOddCount_pair_snoc (t n : ℕ) :
    shortcutOddCount (t + 1) n = shortcutOddCount t n +
      if Even (shortcutStep^[t] n) then 0 else 1 := by
  rw [shortcutOddCount_add]
  simp [shortcutOddCount]

private def pairedParityWeight (a b : ℝ) (t n d : ℕ) : ℝ :=
  a ^ (shortcutOddCount t n + shortcutOddCount t (n + d)) *
    b ^ shortcutMixedParityCount t n d

private theorem pairedParityWeight_children {a b : ℝ} (hab : 2 * a * b = 1 + a ^ 2)
    (t n d : ℕ) :
    pairedParityWeight a b (t + 1) n d + pairedParityWeight a b (t + 1) (n + 2 ^ t) d =
      (1 + a ^ 2) * pairedParityWeight a b t n d := by
  have hcount₁ : shortcutOddCount t (n + 2 ^ t) = shortcutOddCount t n := by
    simpa only [mul_one] using shortcutOddCount_add_pow t n 1
  have hcount₂ : shortcutOddCount t (n + 2 ^ t + d) = shortcutOddCount t (n + d) := by
    rw [show n + 2 ^ t + d = n + d + 2 ^ t by omega]
    simpa only [mul_one] using shortcutOddCount_add_pow t (n + d) 1
  have hflip₁ := shortcutParity_flip_at_child t n
  have hflip₂ : Even (shortcutStep^[t] (n + 2 ^ t + d)) ↔ ¬ Even (shortcutStep^[t] (n + d)) := by
    rw [show n + 2 ^ t + d = n + d + 2 ^ t by omega]
    exact shortcutParity_flip_at_child t (n + d)
  have hsnoc (m : ℕ) : shortcutMixedParityCount (t + 1) m d =
      shortcutMixedParityCount t m d +
        if (Even (shortcutStep^[t] m) ↔ Even (shortcutStep^[t] (m + d))) then 0 else 1 := by
    unfold shortcutMixedParityCount
    rw [sum_range_succ]
  simp only [pairedParityWeight, shortcutOddCount_pair_snoc, hcount₁, hcount₂, hsnoc,
    shortcutMixedParityCount_child, hflip₁, hflip₂]
  by_cases hx : Even (shortcutStep^[t] n) <;>
    by_cases hy : Even (shortcutStep^[t] (n + d)) <;>
    simp [hx, hy, pow_add] <;>
    first
    | (ring_nf; done)
    | linear_combination (norm := ring)
        (a ^ shortcutOddCount t n * a ^ shortcutOddCount t (n + d) *
          b ^ shortcutMixedParityCount t n d) * hab

/-- The generating moment is exact on a full dyadic block. The mixed-parity
weight compensates for the fact that a mixed step contributes exactly one odd input. -/
theorem shortcutPairedOddMoment_sum {a b : ℝ} (hab : 2 * a * b = 1 + a ^ 2) (t d : ℕ) :
    (∑ n ∈ range (2 ^ t), a ^ (shortcutOddCount t n + shortcutOddCount t (n + d)) *
      b ^ shortcutMixedParityCount t n d) = (1 + a ^ 2) ^ t := by
  change (∑ n ∈ range (2 ^ t), pairedParityWeight a b t n d) = _
  induction t with
  | zero => simp [pairedParityWeight, shortcutMixedParityCount, shortcutOddCount]
  | succ t ih =>
    rw [show (2 : ℕ) ^ (t + 1) = 2 ^ t + 2 ^ t by ring, sum_range_add,
      ← sum_add_distrib, pow_succ, ← ih]
    calc
      _ = ∑ n ∈ range (2 ^ t), (1 + a ^ 2) * pairedParityWeight a b t n d := by
        apply sum_congr rfl
        intro n _
        simpa only [Nat.add_comm (2 ^ t) n] using pairedParityWeight_children hab t n d
      _ = _ := by rw [← mul_sum, mul_comm]

/-- A high odd count in both paths costs more when many inputs have opposite parity. -/
theorem shortcutPairedOddMoment_high_card_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 2 * a * b = 1 + a ^ 2) (t d k m : ℕ) :
    (((range (2 ^ t)).filter (fun n => k ≤ shortcutOddCount t n ∧
      k ≤ shortcutOddCount t (n + d) ∧ m ≤ shortcutMixedParityCount t n d)).card : ℝ) *
      (a ^ (2 * k) * b ^ m) ≤ (1 + a ^ 2) ^ t := by
  let all := range ((2 : ℕ) ^ t)
  let high := all.filter (fun n => k ≤ shortcutOddCount t n ∧
    k ≤ shortcutOddCount t (n + d) ∧ m ≤ shortcutMixedParityCount t n d)
  change (high.card : ℝ) * (a ^ (2 * k) * b ^ m) ≤ _
  rw [← shortcutPairedOddMoment_sum hab t d, ← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ n ∈ high, pairedParityWeight a b t n d := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hu, hv, hm⟩ := (mem_filter.mp hn).2
      exact mul_le_mul (pow_le_pow_right₀ ha (by omega)) (pow_le_pow_right₀ hb hm)
        (by positivity) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by
      unfold pairedParityWeight
      positivity)

#print axioms shortcutPairedOddMoment_sum
#print axioms shortcutPairedOddMoment_high_card_le

end CollatzConjecture
