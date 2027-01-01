import Collatz.Community.Ledger.Remaining729Anchor
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.Remaining729AnchorCash
open Function Remaining729Anchor EvenCoverActualParent
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N q-12)) : P (N q/16-1) ↔ P (N q/8-1) := by
  have fee : W (N q-12)=81000*(N q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have matchCost : EvenCoverActualParent.cost=price := by decide +kernel
  have paid {x : ℕ} (pos : 0<x) (cap : price*x≤81000*(N q-12)) : P x↔P 1 :=
    EvenCoverActualParent.small_label inv below pos (by rwa [matchCost,fee])
  obtain ⟨x,xpos,xcap,l⟩:=landing4 q
  obtain ⟨y,ypos,ycap,r⟩:=landing3 q
  have a:=lab inv 3435 (N q/16-1)
  have b:=lab inv 3274 (N q/8-1)
  rw [l] at a;rw [r] at b
  exact (a.trans (paid xpos xcap)).trans (b.trans (paid ypos ycap)).symm

theorem zero {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B 0)) :
    P (MixedNamedEvenHelper.c 0) ↔ P (9*MixedNamedEvenHelper.c 0-1) := by
  have eq : N 0=(2:ℕ)^770 := by simp [N]
  have bl : TriplingAgreementBelowWith W P (N 0-12) := by rw [eq];exact below
  have edge:=original inv 0 bl
  apply (MersenneAdjacentPrice.source inv 0 below).mpr
  rw [eq] at edge
  exact edge

theorem live {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (M q-12)) : P (C q) ↔ P (9*C q-1) := by
  have fee : W (M q-12)=81000*(M q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold M;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have matchCost : EvenCoverActualParent.cost=price := by decide +kernel
  have paid {x : ℕ} (pos : 0<x) (cap : price*x≤81000*(M q-12)) : P x↔P 1 :=
    EvenCoverActualParent.small_label inv below pos (by rwa [matchCost,fee])
  obtain ⟨x,xpos,xcap,l⟩:=live0 q
  obtain ⟨y,ypos,ycap,r⟩:=live1 q
  have a:=lab inv 1446 (C q)
  have b:=lab inv 3136 (9*C q-1)
  rw [l] at a;rw [r] at b
  exact (a.trans (paid xpos xcap)).trans (b.trans (paid ypos ycap)).symm

theorem literal_zero {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    P (MixedNamedEvenHelper.c 0) ↔ P (9*MixedNamedEvenHelper.c 0-1) := by
  let x:=72*2^770-854
  have a:=lab inv 4694 x
  have b:=lab inv 6122 (9*x-1)
  have contact : shortcutStep^[4694] x=shortcutStep^[6122] (9*x-1) := Remaining729Anchor.literal
  rw [contact] at a
  exact a.trans b.symm

#print axioms literal_zero
#print axioms live
#print axioms original
#print axioms zero
end CollatzConjecture.Remaining729AnchorCash
