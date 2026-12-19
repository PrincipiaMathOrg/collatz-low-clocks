import Collatz.Community.Ledger.ProtectedCrestMerger

/-!
# Residual partner `c = 28` criterion

If `251` lies in the shortcut orbit of a residual parent
`B = 82 + 576t` with `28 < B`, then `c = 28` is a partner below
`B`: `c ≡ 1 [MOD 9]` and `9c - 1 = 251`.
-/

namespace CollatzConjecture.ResidualPartner28

theorem partner28 {t i : ℕ} (hB : 28 < 82 + 576 * t)
    (horbit : shortcutStep^[i] (82 + 576 * t) = 251) :
    28 % 9 = 1 ∧ 28 < 82 + 576 * t ∧
    9 * 28 - 1 = shortcutStep^[i] (82 + 576 * t) := by
  refine ⟨by norm_num, hB, by rw [horbit]⟩

#print axioms partner28

end CollatzConjecture.ResidualPartner28
