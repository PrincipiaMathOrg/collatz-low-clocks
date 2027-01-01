import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.MixedDescentExactStrength

/-!
# A first slice of the mixed-descent open step: candidate classes with a clock-12 merger

`MixedShortcutCandidate` depends only on `n % 8957952` (`8957952 = 2^12 * 3^7`).
For the candidate class `n ≡ 63 (mod 8957952)` every member stays at or above its start for
twelve shortcut steps and meets the strictly smaller start `47 + 2^10 * 3^8 * t` at shortcut
clocks `(12, 10)`. The visitor stride carries a power of three, which the ledger's
`ShortcutMergerCertificate` (stride `2^i` only) does not allow, so the class survives the filter.
-/

namespace CollatzConjecture.MergerSliceClock12

open Function

/-- The filter is periodic modulo `2^12 * 3^7`. -/
theorem mixedShortcutCandidate_iff_mod (n : ℕ) :
    MixedShortcutCandidate n ↔ MixedShortcutCandidate (n % 8957952) := by
  have key : ∀ d, d ∣ 8957952 → n % 8957952 % d = n % d := fun d h => Nat.mod_mod_of_dvd n h
  have hdiv : ∀ c ∈ additionalShortcutMergers, c.modulus ∣ 8957952 := by decide
  have h4096 : n % 8957952 % 4096 = n % 4096 := key 4096 (by norm_num)
  unfold MixedShortcutCandidate MixedResidueCandidate
  rw [key 16 (by norm_num), key 9 (by norm_num), key 81 (by norm_num), key 729 (by norm_num),
    key 2187 (by norm_num), h4096]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun c hc => by rw [key _ (hdiv c hc)]; exact h3 c hc⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun c hc => by have := h3 c hc; rwa [key _ (hdiv c hc)] at this⟩

instance (n : ℕ) : Decidable (MixedShortcutCandidate n) := by
  unfold MixedShortcutCandidate MixedResidueCandidate HasShortShortcutDescent
  infer_instance

/-- An affine merger certificate at target clock 12 and target stride `2^12 * 3^7`,
with visitor stride `2^i * 3^b`. -/
structure Cert12 where
  residue : ℕ
  visitor : ℕ
  visitorSteps : ℕ
  visitorThree : ℕ

def Cert12.Valid (c : Cert12) : Prop :=
  c.residue < 8957952 ∧ MixedShortcutCandidate c.residue ∧
  0 < c.visitor ∧ c.visitor < c.residue ∧
  2 ^ c.visitorSteps * 3 ^ c.visitorThree ≤ 2 ^ 12 * 2187 ∧
  shortcutStep^[12] c.residue = shortcutStep^[c.visitorSteps] c.visitor ∧
  shortcutSlope 12 c.residue * 2187 = shortcutSlope c.visitorSteps c.visitor * 3 ^ c.visitorThree ∧
  (∀ j : Fin 13, c.residue ≤ shortcutStep^[j.val] c.residue ∧ 2 ^ j.val ≤ shortcutSlope j.val c.residue)

instance (c : Cert12) : Decidable c.Valid := by unfold Cert12.Valid; infer_instance

/-- Every member of a certified class is a genuine candidate, merges with a smaller start at
target clock 12, and has no forward drop below itself through clock 12. -/
theorem Cert12.family (c : Cert12) (hc : c.Valid) (t : ℕ) :
    MixedShortcutCandidate (c.residue + 8957952 * t) ∧ MeetsSmaller (c.residue + 8957952 * t) ∧
      c.visitor + 2 ^ c.visitorSteps * 3 ^ c.visitorThree * t < c.residue + 8957952 * t ∧
      shortcutStep^[12] (c.residue + 8957952 * t) =
        shortcutStep^[c.visitorSteps] (c.visitor + 2 ^ c.visitorSteps * 3 ^ c.visitorThree * t) ∧
      ∀ j ≤ 12, c.residue + 8957952 * t ≤ shortcutStep^[j] (c.residue + 8957952 * t) := by
  obtain ⟨hlt, hcand, hs, hsr, hsize, hbase, hslope, hgrow⟩ := hc
  have hM : (8957952 : ℕ) = 2 ^ 12 * 2187 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mixedShortcutCandidate_iff_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    exact hcand
  · rw [hM]
    exact meetsSmaller_of_affine_shortcut_merger 12 c.visitorSteps 2187 (3 ^ c.visitorThree)
      c.residue c.visitor hs hsr hsize hbase hslope t
  · rw [hM]
    exact Nat.add_lt_add_of_lt_of_le hsr (Nat.mul_le_mul_right t hsize)
  · rw [hM, Nat.mul_assoc, Nat.mul_assoc, shortcutIterate_add_pow, shortcutIterate_add_pow,
      hbase, ← Nat.mul_assoc, ← Nat.mul_assoc, hslope]
  · intro j hj
    obtain ⟨h1, h2⟩ := hgrow ⟨j, by omega⟩
    have hp : (8957952 : ℕ) * t = 2 ^ j * (2 ^ (12 - j) * 2187 * t) := by
      rw [hM, ← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    rw [hp, shortcutIterate_add_pow]
    exact Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2)

/-- The explicit first family: `n ≡ 63 (mod 2^12 * 3^7)`, visitor `47 + 2^10 * 3^8 * t`. -/
def cert63 : Cert12 := ⟨63, 47, 10, 8⟩

theorem cert63_valid : cert63.Valid := by decide

theorem slice_mod_8957952_63 (t : ℕ) :
    MixedShortcutCandidate (63 + 8957952 * t) ∧ MeetsSmaller (63 + 8957952 * t) ∧
      47 + 6718464 * t < 63 + 8957952 * t ∧
      shortcutStep^[12] (63 + 8957952 * t) = shortcutStep^[10] (47 + 6718464 * t) ∧
      ∀ j ≤ 12, 63 + 8957952 * t ≤ shortcutStep^[j] (63 + 8957952 * t) :=
  cert63.family cert63_valid t


end CollatzConjecture.MergerSliceClock12
