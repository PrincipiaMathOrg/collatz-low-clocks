import Collatz.Community.Ledger.GapSixOrderedTerminal
import Collatz.Community.Ledger.GapSixPhysicalReturn

namespace CollatzConjecture.GapSixMixedReturns
open GapSixPhysicalReturn
set_option maxHeartbeats 1500000

/-- One original-rank comparison for the clock-two 4510 progression and
the two exceptional clock-thirteen square progressions. The terminal
test or the number of completed returns is the retained cofactor guard. -/
theorem mixedReturnsOnThreeParents {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B y x k : ℕ} (family : GapSixParent B y) (it : Itinerary k y x)
    (exit : x%256=69 ∨ 27≤k) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  obtain ⟨_,budget,hparent⟩:=gapSixParentGeometry hp hw family below
  apply hparent.mpr
  rcases exit with small|many
  · obtain ⟨t,rfl⟩ : ∃ t,x=69+256*t := ⟨x/256,by omega⟩
    exact ordinaryExit hp t it
  · have hy : 0<y := by
      cases it with
      | stop => omega
      | step r _ => exact lt_trans (returnDecreases r).1 (returnDecreases r).2.1
    exact fundedExit hp hw it many hy budget below

#print axioms mixedReturnsOnThreeParents
end CollatzConjecture.GapSixMixedReturns

namespace CollatzConjecture.GapSixMixedReturns
open GapSixPhysicalReturn

/-- One ordered block is enough on the low 4510 and depth-24 physical
families. At depth 38 this theorem uses three earlier mixed returns.
The terminal cofactor is unrestricted. -/
theorem orderedTerminalOnThreeParents {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B y k : ℕ} (family : GapSixParent B y) (t : ℕ) (it : Itinerary k y (897+8192*t))
    (depthGuard : B%2^38≠0 ∨ 3≤k) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  obtain ⟨orig,budget,hparent⟩:=gapSixParentGeometry hp hw family below
  apply hparent.mpr
  apply fundedOrderedTerminal hp hw t it orig budget _ below
  rcases depthGuard with h|h
  · left
    cases family with
    | low j => clear * - ;omega
    | @deep d u v yy row _ _ shape =>
      rcases row with ⟨rfl,ve⟩|⟨rfl,_⟩
      · clear * - shape ve
        norm_num1 at shape ⊢
        omega
      · exact False.elim (h (Nat.mul_mod_right _ _))
  · exact Or.inr h

#print axioms orderedTerminalOnThreeParents
end CollatzConjecture.GapSixMixedReturns
