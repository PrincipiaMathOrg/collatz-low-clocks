import Mathlib
import Collatz.Community.Ledger.SignedSuffixGapTwo

namespace CollatzConjecture.SignedPrefixGate

open Function

/-- Every complementary gate with at least one odd departure has lower entry 2 mod 9. -/
theorem complementary_lower_mod_nine (G K r : ℕ) (hK : 1 ≤ K)
    (hc : 3 ^ (G + 2) * (3 ^ K * r) % 4 = 3) :
    ((3 ^ (G + 1) * (3 ^ K * r) - 1) / 4) % 9 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  let z := 3 ^ G * (3 ^ k * r)
  have h : 3 ^ (G + 1) * (3 ^ (k + 1) * r) = 9 * z := by
    simp only [z, pow_succ]; ring
  have h' : 3 ^ (G + 2) * (3 ^ (k + 1) * r) = 27 * z := by
    simp only [z, pow_succ]; ring
  rw [h'] at hc
  rw [h]
  omega

/-- An explicit physical realization with no prefix, one odd shortcut, and G=0. -/
theorem complementary_one_step_realization (w : ℕ) (hw : w % 9 = 2) :
    ∃ a r : ℕ, Odd a ∧ Odd r ∧ oddCount 1 a = 1 ∧
      shortcutStep a + 1 = 2 ^ 2 * (3 ^ 1 * r) ∧
      3 * 2 ^ 1 * (2 ^ 0 * r) ≤ a ∧
      3 ^ 2 * (3 ^ 1 * r) % 4 = 3 ∧
      (3 ^ 1 * (3 ^ 1 * r) - 1) / 4 = w := by
  let t := w / 9
  have ht : w = 9 * t + 2 := by dsimp [t]; omega
  refine ⟨32 * t + 7, 4 * t + 1, ⟨16 * t + 3, by omega⟩,
    ⟨2 * t, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hn : ¬Even (32 * t + 7) := by rintro ⟨b, hb⟩; omega
    simp [oddCount, hn]
  · have hn : ¬Even (32 * t + 7) := by rintro ⟨b, hb⟩; omega
    simp only [shortcutStep, ite_eq_right hn]; norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega

/-- For all signed suffixes passing the public size test, it suffices to
    establish arbitrary-clock mergers on the exact lower-entry class. -/
theorem meetsSmaller_of_signedSuffix_mod_nine (a H0 H G r : ℕ)
    (hK : 1 ≤ oddCount H (shortcutStep^[H0] a))
    (hb : shortcutStep^[H] (shortcutStep^[H0] a) + 1 =
      2 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r))
    (hr : Odd r)
    (hsize : 3 * 2 ^ oddCount H (shortcutStep^[H0] a) * (2 ^ G * r) ≤ a)
    (hmerge : ∀ w : ℕ, w % 9 = 2 →
      ∃ s t : ℕ, shortcutStep^[s] w = shortcutStep^[t] (9 * w + 2)) :
    MeetsSmaller a := by
  apply meetsSmaller_of_signedSuffix_complete a H0 H G r hK hb hr hsize
  intro hc
  exact hmerge _ (complementary_lower_mod_nine G _ r hK hc)

#print axioms complementary_lower_mod_nine
#print axioms complementary_one_step_realization
#print axioms meetsSmaller_of_signedSuffix_mod_nine

end CollatzConjecture.SignedPrefixGate
