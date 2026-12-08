import Collatz.Ledger.GapTwoMinusTen

/-! A mixed signed comparison avoids a second dyadic replay. -/

namespace CollatzConjecture

open Function

/-- A base in the ternary center modulo 243 has a paired predecessor at
dyadic depth two. The two arms are exchanged after ten shortcuts. -/
theorem shortcut_gapTwo_highTernary_from_depthTwo {z : ℕ} (hz : 243 ∣ z + 1) :
    ∃ w, w % 3 = 2 ∧ w % 8 = 3 ∧
      shortcutStep^[10] w = 9 * z + 2 ∧ shortcutStep^[10] (9 * w + 2) = z := by
  have hd := Nat.mod_eq_zero_of_dvd hz
  let k := z / 243
  have hk : z = 242 + 243 * k := by dsimp [k]; omega
  refine ⟨3059 + 3072 * k, by omega, by omega, ?_, ?_⟩
  · rw [hk, show 3059 + 3072 * k = 3059 + 2 ^ 10 * (3 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[10] 3059 = 2180 by decide,
      show shortcutSlope 10 3059 = 729 by decide]
    ring
  · rw [hk, show 9 * (3059 + 3072 * k) + 2 = 27533 + 2 ^ 10 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[10] 27533 = 242 by decide,
      show shortcutSlope 10 27533 = 9 by decide]
    ring

#print axioms shortcut_gapTwo_highTernary_from_depthTwo

end CollatzConjecture
