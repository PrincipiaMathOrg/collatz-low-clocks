import Mathlib
/-! # Z sandwich Cesaro weakenings: generic core
Pool-exhaustion claim of critic-parked lean-8fa9b274e0a5.
Critic steer: averaged lane, no chain to every orbit.
Only generic sandwich/Cesaro interfaces. No Z identification,
neither open step established. -/
namespace CollatzConjecture.ZSandwichCesaroCore

/-- Sandwich: bounds on each term bound the mean. -/
theorem mean_sandwich (s : Finset ℕ) (hs : s.Nonempty)
    {f : ℕ → ℝ} {a b : ℝ}
    (ha : ∀ i ∈ s, a ≤ f i) (hb : ∀ i ∈ s, f i ≤ b) :
    a ≤ (∑ i ∈ s, f i) / s.card ∧
    (∑ i ∈ s, f i) / s.card ≤ b := by
  have hcard : (0 : ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hs
  constructor
  · rw [le_div_iff₀ hcard]
    calc a * s.card = ∑ _i ∈ s, a := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum ha
  · rw [div_le_iff₀ hcard]
    calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, b := Finset.sum_le_sum hb
      _ = b * s.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Endpoint weakening: mean bound does not bound endpoint. -/
theorem mean_not_endpoint :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.ZSandwichCesaroCore
