import Collatz.Community.Ledger.DepthEightPowerContacts
import Collatz.Community.Ledger.AdjacentReversePurchase
import Collatz.Community.Ledger.Cell28MiddleRows
namespace CollatzConjecture.DepthEightPowerCallback
open Function DepthEightPowerContacts
open Row314TwoFamilyIndependentFootprints (Shield)
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

def h (q : ℕ) := (b q-82)/288

theorem demand (q : ℕ) : Row314TariffBottom.parent (h q)=b q ∧ h q%2=0 ∧ Shield (b q) := by
  obtain ⟨_,_,_,_,_,entry,_,_⟩:=geometry q
  constructor
  · change 82+288*((b q-82)/288)=b q
    rw [entry];omega
  constructor
  · unfold h;rw [entry];omega
  rw [entry]
  exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray14 _)

theorem named_iff {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (MixedNamedEvenHelper.B (9*s z))) :
    ∃ q,2^(770+54*s z)=N q ∧ Shield (b q) ∧
      ((P (MixedNamedEvenHelper.c (9*s z)) ↔ P (9*MixedNamedEvenHelper.c (9*s z)-1)) ↔
        (P (b q) ↔ P (9*b q-1))) := by
  let j:=9*s z
  let e:=MixedNamedEvenHelper.a j
  obtain ⟨q,power⟩:=powers z
  refine ⟨q,power,(demand q).2.2,?_⟩
  have ee : e=770+54*s z := by unfold e j MixedNamedEvenHelper.a;omega
  have e5 : 5≤e := by rw [ee];omega
  have scale : (2:ℕ)^e=32*2^(e-5) := by
    calc _=2^(5+(e-5)) := congrArg (fun n:ℕ=>2^n) (by omega)
         _=_ := by rw [pow_add];rfl
  have ahead:= (geometry q).2.1
  rw [←ee,scale] at power
  have edges:=AdjacentReverseWords.heads (X:=2^(e-5)) (v:=v q) (by omega)
  have l:=lab inv 16 (81*v q-1)
  have r:=lab inv 14 (v q-1)
  rw [edges.1] at l;rw [edges.2] at r
  have nxt:=TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv) (e-5) (by unfold e j MixedNamedEvenHelper.a;omega)
  rw [show e-5+1=e-4 by omega] at nxt
  have sc : (2:ℕ)^(e-3)=4*2^(e-5) := by
    calc _=2^(2+(e-5)) := congrArg (fun n:ℕ=>2^n) (by omega)
         _=_ := by rw [pow_add];rfl
  have high : P (81*v q-1) ↔ P (2^(e-4)-1) := l.trans nxt
  have low : P (v q-1) ↔ P (2^(e-3)-1) := by rw [sc];exact r
  exact (MersenneAdjacentPrice.source inv (s z) below).trans
    ((iff_congr high low).symm.trans (equivalent inv q).symm)

#print axioms demand
#print axioms named_iff
end CollatzConjecture.DepthEightPowerCallback
