import Collatz.Community.Ledger.OriginalZeroDirect
import Collatz.Community.Ledger.OriginalZeroChain
import Collatz.Community.Ledger.OriginalUpperPath
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.OriginalZeroPurchase
open MixedNamedEvenHelper MersenneFiveWords TriplingNineStackedThree EvenCoverActualParent
set_option maxHeartbeats 3000000

theorem direct {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*OriginalZeroDirect.index u))) :
    P (B (9*OriginalZeroDirect.index u)) ↔ P (9*B (9*OriginalZeroDirect.index u)-1) := by
  obtain ⟨k,e⟩:=OriginalZeroDirect.coordinate u
  have src : B (9*OriginalZeroDirect.index u)=val k OriginalZeroDirect.B0 := by
    unfold B;rw [e];unfold val OriginalZeroDirect.B0 OriginalZeroDirect.scale;omega
  have row : normal (val k OriginalZeroDirect.B0) := by
    unfold val OriginalZeroDirect.B0;refine Or.inl ⟨by omega,?_,by omega⟩;rintro ⟨j,h⟩;omega
  apply OriginalZeroDirect.chain inv (TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv)) u k e
  intro g mem
  obtain ⟨gr,pos,unit,small⟩:=OriginalZeroDirect.prices k g mem
  apply below _ pos unit
  rw [src,MersenneAdjacentPrice.exact_fee row,MersenneAdjacentPrice.exact_fee gr];omega

theorem four {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*OriginalZeroChain.index u))) :
    P (B (9*OriginalZeroChain.index u)) ↔ P (9*B (9*OriginalZeroChain.index u)-1) := by
  obtain ⟨k,e⟩:=OriginalZeroChain.coordinate u
  have src : B (9*OriginalZeroChain.index u)=val k OriginalZeroChain.B0 := by
    unfold B;rw [e];unfold val OriginalZeroChain.B0 OriginalZeroChain.scale;omega
  have row : normal (val k OriginalZeroChain.B0) := by
    unfold val OriginalZeroChain.B0;refine Or.inl ⟨by omega,?_,by omega⟩;rintro ⟨j,h⟩;omega
  apply OriginalZeroChain.chain inv (TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv)) u k e
  intro g mem
  obtain ⟨gr,pos,unit,small⟩:=OriginalZeroChain.prices k g mem
  apply below _ pos unit
  rw [src,MersenneAdjacentPrice.exact_fee row,MersenneAdjacentPrice.exact_fee gr];omega

theorem five {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*OriginalUpperPath.index u))) :
    P (B (9*OriginalUpperPath.index u)) ↔ P (9*B (9*OriginalUpperPath.index u)-1) := by
  obtain ⟨k,e⟩:=OriginalUpperPath.coordinate u
  have src : B (9*OriginalUpperPath.index u)=val k OriginalUpperPath.B0 := by
    unfold B;rw [e];unfold val OriginalUpperPath.B0 OriginalUpperPath.scale;omega
  have row : normal (val k OriginalUpperPath.B0) := by
    unfold val OriginalUpperPath.B0;refine Or.inl ⟨by omega,?_,by omega⟩;rintro ⟨j,h⟩;omega
  apply OriginalUpperPath.chain inv (TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv)) u k e
  intro g mem
  obtain ⟨gr,pos,unit,small⟩:=OriginalUpperPath.prices k g mem
  apply below _ pos unit
  rw [src,MersenneAdjacentPrice.exact_fee row,MersenneAdjacentPrice.exact_fee gr];omega

theorem zero_classes (u : ℕ) :
    OriginalZeroDirect.index u%81=0 ∧ OriginalZeroChain.index u%81=0 := by
  unfold OriginalZeroDirect.index OriginalZeroChain.index;omega

#print axioms direct
#print axioms four
#print axioms five
end CollatzConjecture.OriginalZeroPurchase
