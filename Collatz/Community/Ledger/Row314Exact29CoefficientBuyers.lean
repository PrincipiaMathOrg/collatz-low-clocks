import Collatz.Community.Ledger.Row314CofactorCharge
import Collatz.Community.Ledger.Row314Exact29TwoTritBuyers

namespace CollatzConjecture.Row314Exact29CoefficientBuyers
open Row314CofactorCharge (reading stride decode)
open Row314Exact29Crest1865 (tubeIndex)

abbrev base : ℕ := 441988712243111602450
abbrev buyer (t : ℕ) : ℕ := base + stride 37 21 * t

def Selected (b : ℕ) : Prop :=
  reading base 37 21 2764046 0 14 b ∨ reading base 37 21 82784 0 14 b

/-- Either physical coefficient reading includes its first lift and every subsequent lift. -/
theorem support (t : ℕ) : Selected (buyer t) ↔
    (∃ j, t = 2764046 + 4782969*j) ∨ (∃ j, t = 82784 + 4782969*j) :=
  or_congr (decode base 37 21 t 2764046 0 14) (decode base 37 21 t 82784 0 14)

private theorem atTube (k : ℕ) : buyer (Row314Exact29Crest1865.t k) =
    82+576*(14923+16384*tubeIndex k) := by
  dsimp only [buyer, base, stride, tubeIndex, Row314Exact29Crest1865.sourceIndex,
    Row314Exact29Crest1865.t]
  ring

/-- The selected buyer uses its own original Below on both complete ternary progressions. -/
theorem original {P : ℕ → Prop} (t : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (read : Selected (buyer t)) (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  rcases (support t).mp read with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← Row314Exact29TwoTritBuyers.calledParameter j, atTube] at prior ⊢
    exact Row314Exact29TwoTritBuyers.calledOriginal j inv prior
  · rw [← Row314Exact29TwoTritBuyers.interiorParameter j, atTube] at prior ⊢
    exact Row314Exact29TwoTritBuyers.interiorOriginal j inv prior

#print axioms support
#print axioms original
end CollatzConjecture.Row314Exact29CoefficientBuyers
