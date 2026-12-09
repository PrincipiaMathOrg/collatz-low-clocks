import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutForkFirstContact

/-! The direct affine switch from the signed control −17 to −1. -/

namespace CollatzConjecture

open Function

/-- The affine lift of the base starts `10639` and `1331` has a common
shortcut target with explicitly different final odd parents. -/
theorem directSignedCycleGate_parents (k : ℕ) :
    shortcutStep^[23] (10639 + 2 ^ 24 * k) = 25 + 2 * 3 ^ 9 * k ∧
    shortcutStep^[18] (1331 + 2 ^ 21 * k) = 101 + 8 * 3 ^ 9 * k ∧
    shortcutStep^[24] (10639 + 2 ^ 24 * k) = 38 + 3 ^ 10 * k ∧
    shortcutStep^[21] (1331 + 2 ^ 21 * k) = 38 + 3 ^ 10 * k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 10639 + 2 ^ 24 * k = 10639 + 2 ^ 23 * (2 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[23] 10639 = 25 by decide,
      show shortcutSlope 23 10639 = 3 ^ 9 by decide]
    ring
  · rw [show 1331 + 2 ^ 21 * k = 1331 + 2 ^ 18 * (8 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[18] 1331 = 101 by decide,
      show shortcutSlope 18 1331 = 3 ^ 9 by decide]
    ring
  · rw [shortcutIterate_add_pow, show shortcutStep^[24] 10639 = 38 by decide,
      show shortcutSlope 24 10639 = 3 ^ 10 by decide]
  · rw [shortcutIterate_add_pow, show shortcutStep^[21] 1331 = 38 by decide,
      show shortcutSlope 21 1331 = 3 ^ 10 by decide]

/-- The two lifted prefixes first contact at their displayed state if its
forward continuation is unbounded. -/
theorem directSignedCycleGate_firstContact (k : ℕ)
    (hescape : HasUnboundedOrbit (38 + 3 ^ 10 * k)) :
    ∀ i < 24, ∀ j < 21,
      shortcutStep^[i] (10639 + 2 ^ 24 * k) ≠ shortcutStep^[j] (1331 + 2 ^ 21 * k) := by
  obtain ⟨hp, hq, _, _⟩ := directSignedCycleGate_parents k
  have hp' : Odd (25 + 2 * 3 ^ 9 * k) := by rw [Nat.odd_iff]; omega
  have hq' : Odd (101 + 8 * 3 ^ 9 * k) := by rw [Nat.odd_iff]; omega
  have hne : 25 + 2 * 3 ^ 9 * k ≠ 101 + 8 * 3 ^ 9 * k := by omega
  have he : 3 * (25 + 2 * 3 ^ 9 * k) + 1 = 2 ^ (0 + 1) * (38 + 3 ^ 10 * k) := by ring
  have hf : 3 * (101 + 8 * 3 ^ 9 * k) + 1 = 2 ^ (2 + 1) * (38 + 3 ^ 10 * k) := by ring
  have h := shortcutFork_firstContact_of_independent_prefixes hp' hq' hne hescape
    hp hq he hf (by decide)
  simpa using h.2.2

/-- An old state in the gate residue joins the visitor `(b + 9) / 8`. -/
theorem directSignedCycleGate_of_residue {b : ℕ} (hgate : b % 2 ^ 24 = 10639) :
    let v := (b + 9) / 8
    let z := 38 + 3 ^ 10 * (b / 2 ^ 24)
    Odd v ∧ shortcutStep^[24] b = z ∧ shortcutStep^[21] v = z := by
  let k := b / 2 ^ 24
  have hb : b = 10639 + 2 ^ 24 * k := by dsimp [k]; omega
  have hv : (b + 9) / 8 = 1331 + 2 ^ 21 * k := by rw [hb]; omega
  have ⟨_, _, hbz, hvz⟩ := directSignedCycleGate_parents k
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, Nat.odd_iff]
    omega
  · simpa only [← hb] using hbz
  · simpa only [← hv] using hvz

#print axioms directSignedCycleGate_parents
#print axioms directSignedCycleGate_firstContact
#print axioms directSignedCycleGate_of_residue

end CollatzConjecture
