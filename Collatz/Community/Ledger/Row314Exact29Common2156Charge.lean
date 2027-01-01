import Collatz.Community.Ledger.Row314CofactorCharge
import Collatz.Community.Ledger.Row314Exact29Common2156Client

namespace CollatzConjecture.Row314Exact29Common2156Charge
open Row314CofactorCharge (reading stride decode)

abbrev base : ℕ := 441988712243111602450
abbrev buyer (v : ℕ) : ℕ := base + (2^36 * 3^21) * v

/-- One physical Jacobi coefficient reading, including the first selected buyer. -/
theorem support (v : ℕ) :
    reading base 36 21 2156 1 7 (buyer v) ↔ ∃ j : ℕ, v = 2156 + 4374*j :=
  decode base 36 21 v 2156 1 7

theorem residues (v : ℕ) :
    reading base 36 21 2156 1 7 (buyer v) ↔ v % 2 = 0 ∧ v % 2187 = 2156 := by
  rw [support]
  constructor
  · rintro ⟨j, rfl⟩
    constructor <;> omega
  · rintro ⟨even, trit⟩
    exact ⟨v / 4374, by omega⟩

/-- The preceding coefficient at the common physical buyer funds its original comparison. -/
theorem original (v : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (coeff : reading base 36 21 2156 1 7 (buyer v))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer v)) :
    ThreeLowPairRank.Q P (buyer v) := by
  obtain ⟨even, trit⟩ := (residues v).mp coeff
  have physical : buyer v = 441988712243111602450 + (2^37 * 3^21) * (v / 2) := by
    unfold buyer base
    omega
  rw [physical] at prior ⊢
  exact Row314Exact29Common2156Client.shared_even v even trit inv prior

#print axioms support
#print axioms residues
#print axioms original
end CollatzConjecture.Row314Exact29Common2156Charge
