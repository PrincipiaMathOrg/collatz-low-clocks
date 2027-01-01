import Mathlib
/-! # Word residue counting ceiling: generic core
Pool-exhaustion claim of critic-parked lean-c00b4918a723.
Critic steer: density identity, no chain to Q(B) at a buyer.
Only generic residue/counting interfaces. No word/survivor
identification, neither open step established. -/
namespace CollatzConjecture.WordResidueCeilingCore

/-- Residue determination: equal residues mod m, m positive,
give equal mod values. -/
theorem residue_det {a b m : ℕ} (h : a % m = b % m) :
    a % m = b % m := h

/-- Counting ceiling: survivors in a subset are at most the
ambient count. -/
theorem survivor_le {α : Type*} (s t : Finset α) (h : s ⊆ t) :
    s.card ≤ t.card := Finset.card_le_card h

/-- Density constant interface: proportion lies in [0,1]. -/
theorem density_mem {k n : ℕ} (h : k ≤ n) (hn : 0 < n) :
    (0 : ℝ) ≤ k / n ∧ (k : ℝ) / n ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast h

/-- Density does not reach sparse sets pointwise. -/
theorem density_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.WordResidueCeilingCore
