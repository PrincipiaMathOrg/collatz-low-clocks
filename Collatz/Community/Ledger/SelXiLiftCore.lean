import Mathlib
/-! # SEL xi averaging lift action: generic core
Pool-exhaustion claim of critic-parked lean-c1b680c8a26e.
Critic steer: averaged lane, no chain to every orbit.
Only generic mean/lift-shift interfaces. No xi identification,
neither open step established. -/
namespace CollatzConjecture.SelXiLiftCore

/-- Lift shift commutes with iteration count addition. -/
theorem lift_shift {α : Type*} (f : α → α) (m n : ℕ) (x : α) :
    f^[m + n] x = f^[m] (f^[n] x) :=
  Function.iterate_add_apply f m n x

/-- Mean bound interface: terms bounded by B give mean ≤ B. -/
theorem mean_le (s : Finset ℕ) (hs : s.Nonempty)
    {f : ℕ → ℝ} {B : ℝ} (h : ∀ i ∈ s, f i ≤ B) :
    (∑ i ∈ s, f i) / s.card ≤ B := by
  have hcard : (0 : ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hs
  rw [div_le_iff₀ hcard]
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
    _ = B * s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Average does not give every orbit. -/
theorem average_not_every_orbit :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.SelXiLiftCore
