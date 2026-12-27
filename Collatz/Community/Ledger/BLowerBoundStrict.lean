import Mathlib
import Collatz.Community.Ledger.BLowerBound
import Collatz.Community.Ledger.BLowerBoundEquality

/-! [lean-i] Strict/package corollary of BLowerBound+Equality (both landed).
Strict bound if some pos j>j+1, plus eq-or-gt dichotomy.
Abstract only. -/

namespace CollatzConjecture.BLowerBound

theorem b_gt_of_exists_gt {d : ℕ} (hd : 1 ≤ d) (pos : Fin d → ℕ)
    (hmono : StrictMono pos)
    (h0 : ∀ j : Fin d, j.val = 0 → 1 ≤ pos j)
    (hex : ∃ j : Fin d, j.val + 1 < pos j) :
    (3 : ℤ) ^ d - 2 ^ (d + 1)
      < (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) - 3 ^ d := by
  have hge := b_lower_bound hd pos hmono h0
  rcases lt_or_eq_of_le hge with h | h
  · exact h
  · exfalso
    obtain ⟨j, hj⟩ := hex
    have hall := (b_eq_iff hd pos hmono h0).1 h.symm j
    omega

theorem b_eq_or_gt {d : ℕ} (hd : 1 ≤ d) (pos : Fin d → ℕ)
    (hmono : StrictMono pos)
    (h0 : ∀ j : Fin d, j.val = 0 → 1 ≤ pos j) :
    ((∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) - 3 ^ d
        = (3 : ℤ) ^ d - 2 ^ (d + 1) ∧ ∀ j : Fin d, pos j = j.val + 1)
      ∨ (3 : ℤ) ^ d - 2 ^ (d + 1)
        < (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) - 3 ^ d := by
  have hge := b_lower_bound hd pos hmono h0
  rcases lt_or_eq_of_le hge with h | h
  · exact Or.inr h
  · exact Or.inl ⟨h.symm, (b_eq_iff hd pos hmono h0).1 h.symm⟩

end CollatzConjecture.BLowerBound
