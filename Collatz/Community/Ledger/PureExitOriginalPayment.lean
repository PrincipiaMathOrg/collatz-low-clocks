import Collatz.Community.Ledger.PureExitCertificates
import Collatz.Community.Ledger.MixedForwardWall
namespace CollatzConjecture.PureExitOriginalPayment
open Function TriplingNineStackedThree EvenCoverActualParent MixedLateSquare
open PureExitCertificates (Certified)

theorem controlled {t : ℕ} (cert : Certified t) :
    (∃ p,9*p≤exponent t ∧ 196609*shortcutStep^[p+exponent t] (9*source t-1)<81000*source t) ∧
    MixedLateActualWallet.witness (source t) (5*exponent t) := by
  obtain ⟨p,i,j,hp,hi,hj,_,phys,px,cx,py,cy⟩:=cert
  refine ⟨⟨p,hp,phys⟩,?_⟩
  let a:=exponent t
  let b:=source t
  let x:=shortcutStep^[i+a] b
  let y:=shortcutStep^[j+a] (9*b-1)
  have price : W b=81000*b := by
    unfold b;rw [(origin t).2,MixedForwardWall.shape,MixedPhysicalMember.price]
  have full (z : ℕ) (pos : 0<z) (cash : PureExitCertificates.rate*196609*z<81000*b) :
      MixedLateActualWallet.full b z := by
    refine ⟨pos,?_⟩
    intro f fit
    rw [ExactEvenGatePrice.price,price]
    change 10+288*f.val<196609*z at fit
    have cap:=Nat.mul_le_mul_left ExactEvenGatePrice.rate fit.le
    rw [←Nat.mul_assoc] at cap
    exact cap.trans_lt cash
  refine ⟨⟨i+a,by change i+a<5*a+1;change i≤4*a at hi;omega⟩,
    ⟨j+a,by change j+a<5*a+1;change j≤a at hj;omega⟩,
    Or.inr (Or.inr (Or.inr ⟨full x px cx,full y py cy⟩))⟩

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ) (cert : Certified t)
    (below : TriplingAgreementBelowWith W P (source t)) : P (source t) ↔ P (9*source t-1) :=
  MixedLateActualWallet.pays inv below (controlled cert).2

theorem strict (t : ℕ) (low : 20≤t) (cert : Certified t) :
    ¬MixedLateActualWallet.witness (source t) (exponent t) ∧
    MixedLateActualWallet.witness (source t) (5*exponent t) ∧
    ExactEvenGateCriterion.accepts (source t)=false := by
  have prev:=MixedLateActualWallet.fails t 0 (by unfold MixedLateSquare.grade;omega)
  exact ⟨by simpa using prev,(controlled cert).2,
    by rw [(origin t).2];exact MixedForwardWall.rejected t low⟩

#print axioms controlled
#print axioms pay
#print axioms strict
end CollatzConjecture.PureExitOriginalPayment
