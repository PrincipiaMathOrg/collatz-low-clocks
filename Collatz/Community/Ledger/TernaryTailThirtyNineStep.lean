import Collatz.Community.Ledger.TernaryTailThirtyNine

/-! # `Step P k` at every parent with `3^39 ∣ 32 (10 + 144 k) - 5`

Corollary of `TernaryTailThirtyNine.of_labels` and `tail_budget` in the form of
`OneFamilyBoundedRank.Step`. The exponent is kept as a variable `a` so that Lean never
evaluates a large power while unifying. -/

namespace CollatzConjecture.TernaryTailThirtyNineStep
open CollatzConjecture OneFamilyBoundedRank TernaryTailThirtyNine

/-- `Step P k` whenever `3^(a+2) ∣ 32 (10 + 144 k) - 5` with `a + 2 ≥ 39`. -/
theorem step_gen {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k a : ℕ)
    (ha : 39 ≤ a + 2) (hd : 3 ^ (a + 2) ∣ 32 * (10 + 144 * k) - 5) : Step P k := by
  intro _ lab
  obtain ⟨m, hm⟩ := hd
  have hX : 0 < 3 ^ (a + 2) := pow_pos (by norm_num) _
  generalize hXd : 3 ^ (a + 2) = X at hm hX
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [Nat.mul_zero] at hm; omega
    · exact h
  have shape' : 32 * (10 + 144 * k) = X * m + 5 := by
    generalize X * m = Y at hm ⊢
    omega
  have shape : 32 * (10 + 144 * k) = 3 ^ (a + 2) * m + 5 := by rw [hXd]; exact shape'
  have hB : (10 + 144 * k) % 144 = 10 := by omega
  exact of_labels (B := 10 + 144 * k) (a := a) (q := m) hp hB mpos shape
    (tail_budget (B := 10 + 144 * k) (a := a) (q := m) shape ha) lab

/-- Corollary: `Step P k` whenever `3^39 ∣ 32 (10 + 144 k) - 5`. -/
theorem step_of_dvd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hd : 3 ^ 39 ∣ 32 * (10 + 144 * k) - 5) : Step P k :=
  step_gen hp k 37 le_rfl hd

#print axioms step_gen
#print axioms step_of_dvd
end CollatzConjecture.TernaryTailThirtyNineStep
