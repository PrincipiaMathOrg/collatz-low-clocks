import Collatz.Community.Ledger.ProtectedCrestMerger

/-!
# Residual parent `B = 82 + 576t` drops in one shortcut step

Residual parents satisfy `B = 82 + 288h` with `B ≡ 82 [MOD 576]`,
hence `h` even and `B = 82 + 576t`, in particular `B` even.
Therefore `shortcutStep B = B / 2 < B`: first-drop clock exactly 1,
so merger exceptions in the residual family are not drop failures.
-/

namespace CollatzConjecture.ResidualBEvenDrop

theorem drop (t : ℕ) :
    shortcutStep (82 + 576 * t) = 41 + 288 * t ∧
    41 + 288 * t < 82 + 576 * t := by
  refine ⟨?_, by omega⟩
  have heven : Even (82 + 576 * t) := ⟨41 + 288 * t, by ring⟩
  simp only [shortcutStep, if_pos heven]
  omega

#print axioms drop

end CollatzConjecture.ResidualBEvenDrop
