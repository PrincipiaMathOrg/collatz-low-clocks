import Collatz.Community.Ledger.ProtectedCrestMerger

/-!
# Residual `t = 1 mod 3` partner at clock 2

Residual parents `B = 82 + 576t` with `t = 3s + 1` are
`B = 658 + 1728s`.  Then `shortcutStep B = 329 + 864s` (odd) and
`shortcutStep^[2] B = 494 + 1296s = 9 * (55 + 144s) - 1`, so
`c = 55 + 144s` is a partner below `B` with `c ≡ 1 [MOD 9]`.
This uniformly covers one third of the residual family.
-/

namespace CollatzConjecture.ResidualPartnerClock2

theorem partner (s : ℕ) :
    shortcutStep^[2] (658 + 1728 * s) = 494 + 1296 * s ∧
    (55 + 144 * s) % 9 = 1 ∧ 10 ≤ 55 + 144 * s ∧
    55 + 144 * s < 658 + 1728 * s ∧
    9 * (55 + 144 * s) - 1 = shortcutStep^[2] (658 + 1728 * s) := by
  have step1 : shortcutStep (658 + 1728 * s) = 329 + 864 * s := by
    have heven : Even (658 + 1728 * s) := ⟨329 + 864 * s, by ring⟩
    simp only [shortcutStep, if_pos heven]
    omega
  have step2 : shortcutStep (329 + 864 * s) = 494 + 1296 * s := by
    have hodd : ¬ Even (329 + 864 * s) := by
      rintro ⟨r, hr⟩
      omega
    simp only [shortcutStep, if_neg hodd]
    omega
  have h2 : shortcutStep^[2] (658 + 1728 * s) = 494 + 1296 * s := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply,
      Function.iterate_one, step1, step2]
  refine ⟨h2, by omega, by omega, by omega, by rw [h2]; omega⟩

#print axioms partner

end CollatzConjecture.ResidualPartnerClock2
