import Collatz.Ledger.GapTwoInverseSwap

namespace CollatzConjecture

open Function

/-- An odd unit below the physical comparison origin reaches it in three
shortcuts for two of the nine ternary lifts of the valuation-two cofactor. -/
theorem gapTwo_physical_evenTwo_smallerUnit {m : ℕ}
    (hm : m % 243 = 68 ∨ m % 243 = 149) :
    ∃ w : ℕ, 0 < w ∧ w < (128 * m - 1) / 9 ∧ Odd w ∧ ¬3 ∣ w ∧
      shortcutStep^[3] w = (128 * m - 1) / 9 := by
  obtain ⟨t, ht, hm'⟩ : ∃ t : ℕ, m = 68 + 81 * t ∧ (t % 3 = 0 ∨ t % 3 = 1) := by
    rcases hm with hm | hm
    · exact ⟨3 * (m / 243), by omega, Or.inl (by omega)⟩
    · exact ⟨1 + 3 * (m / 243), by omega, Or.inr (by omega)⟩
  have ha : (128 * m - 1) / 9 = 967 + 1152 * t := by omega
  rw [ha]
  refine ⟨859 + 1024 * t, by omega, by omega, ⟨429 + 512 * t, by omega⟩, ?_, ?_⟩
  · rcases hm' with ht₀ | ht₁ <;> omega
  · rw [show 859 + 1024 * t = 859 + 2 ^ 3 * (128 * t) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 859 = 967 by decide,
      show shortcutSlope 3 859 = 9 by decide]
    ring

#print axioms gapTwo_physical_evenTwo_smallerUnit

end CollatzConjecture
