import Collatz.Community.Ledger.Row314ThirteenStepOriginal
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314ThirteenStepCharge

open Row314CofactorCharge (stride reading decode)

abbrev base : ℕ := 4036138705162619529490
abbrev buyer (w : ℕ) := base + stride 39 21 * w
abbrev selected (b : ℕ) := reading base 39 21 17480356 0 16 b

theorem support (w : ℕ) : selected (buyer w) ↔ ∃ k, w=17480356+43046721*k :=
  decode base 39 21 w 17480356 0 16

theorem selected_original (w : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (obs : selected (buyer w)) (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer w)) :
    ThreeLowPairRank.Q P (buyer w) := by
  obtain ⟨k,rfl⟩ := (support w).mp obs
  have atBuyer : buyer (17480356+43046721*k)=Row314ThirteenStepOriginal.buyer k := by
    dsimp [buyer, base, stride, Row314ThirteenStepOriginal.buyer,
      Row314ThirteenStepOriginal.tubeIndex, Row314ThirteenStepOriginal.sourceIndex]
    ring
  rw [atBuyer] at prior ⊢
  exact Row314ThirteenStepOriginal.original k inv prior

#print axioms support
#print axioms selected_original
end CollatzConjecture.Row314ThirteenStepCharge
