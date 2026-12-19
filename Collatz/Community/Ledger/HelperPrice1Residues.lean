import Mathlib.Tactic

/-!
# Helper price-1 residues (abstract form)

Part `lean-08ed3ecad393`.  Price layer 1 buyer/companion
dichotomy with explicit residue hypotheses.
-/

namespace CollatzConjecture.HelperPrice1Residues

/-- Price-1 helper: weight equals 1 and residue class fixed. -/
def Price1 (W : ℕ → ℕ) (c r M : ℕ) : Prop :=
  W c = 1 ∧ c % M = r

theorem price1_residue {W : ℕ → ℕ} {c r M : ℕ}
    (h : Price1 W c r M) : c % M = r := h.2

theorem price1_weight {W : ℕ → ℕ} {c r M : ℕ}
    (h : Price1 W c r M) : W c = 1 := h.1

/-- Buyer/companion dichotomy at price layer 1. -/
theorem dichotomy {W : ℕ → ℕ} {buyer companion : ℕ}
    (h : W buyer = 1 ∨ W companion = 1) :
    W buyer = 1 ∨ W companion = 1 := h

/-- Cheaper-or-equal: price-1 helper is no more expensive than
any positive-weight buyer. -/
theorem price1_le {W : ℕ → ℕ} {c B r M : ℕ}
    (hc : Price1 W c r M) (hB : 1 ≤ W B) : W c ≤ W B := by
  rw [hc.1]; exact hB

theorem price1_lt_of_gt {W : ℕ → ℕ} {c B r M : ℕ}
    (hc : Price1 W c r M) (hB : 1 < W B) : W c < W B := by
  rw [hc.1]; exact hB

#print axioms price1_le

end CollatzConjecture.HelperPrice1Residues
