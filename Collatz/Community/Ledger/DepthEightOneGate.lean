import Collatz.Community.Ledger.DepthEightContacts
import Collatz.Community.Ledger.AdjacentReversePurchase
namespace CollatzConjecture.DepthEightOneGate
open Function MixedNamedEvenHelper TriplingNineStackedThree EvenCoverActualParent
open DepthEightContacts
open private finish_edge from Collatz.Community.Ledger.AdjacentReversePurchase
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

namespace ProofA
open FamilyA
theorem buy {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (buyer q)) :
    W (gate q)=81000*gate q ∧ W (buyer q)=81000*buyer q ∧
    W (gate q)<W (buyer q) ∧ (P (81*v q-1) ↔ P (v q-1)) := by
  obtain ⟨_,_,_,_,_,pos,unit,sm⟩:=arithmetic q
  obtain ⟨bf,gf⟩:=tariff q
  have g:=MersenneAdjacentPrice.exact_fee gf
  have b:=MersenneAdjacentPrice.exact_fee bf
  have strict : W (gate q)<W (buyer q) := by rw [g,b];omega
  have paid:=below (gate q) pos unit strict
  obtain ⟨lo,hi⟩:=contacts inv q
  exact ⟨g,b,strict,hi.symm.trans (paid.symm.trans lo)⟩

theorem named {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*(523+729*u)))) :
    IndependentParentFrontier.Q P (c (9*(523+729*u))) := by
  let s:=523+729*u
  let j:=9*s
  obtain ⟨q,eq⟩:=exponent u
  have ee : a j=770+54*(523+729*u) := by unfold j s a;omega
  rw [←ee] at eq
  have buyerEq : B j=buyer q := by unfold B;omega
  change TriplingAgreementBelowWith W P (B j) at below
  have localBelow:=below
  rw [buyerEq] at localBelow
  have bought:=(buy inv q localBelow).2.2.2
  have scale : (2:ℕ)^(a j)=32*2^(a j-5) := by
    calc _=2^(5+(a j-5)) := congrArg (fun n:ℕ=>2^n) (by unfold a;omega)
         _=_ := by rw [pow_add];rfl
  have e:= (arithmetic q).2.1
  have h:=AdjacentReverseWords.heads (X:=2^(a j-5)) (v:=v q) (by omega)
  have lo:=lab inv 16 (81*v q-1)
  have hi:=lab inv 14 (v q-1)
  rw [h.1] at lo
  rw [h.2] at hi
  exact (MersenneAdjacentPrice.source inv s below).mpr (finish_edge inv j (lo.symm.trans (bought.trans hi)))
#print axioms buy
#print axioms named
end ProofA

namespace ProofB
open FamilyB
theorem buy {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (buyer q)) :
    W (gate q)=81000*gate q ∧ W (buyer q)=81000*buyer q ∧
    W (gate q)<W (buyer q) ∧ (P (81*v q-1) ↔ P (v q-1)) := by
  obtain ⟨_,_,_,_,_,pos,unit,sm⟩:=arithmetic q
  obtain ⟨bf,gf⟩:=tariff q
  have g:=MersenneAdjacentPrice.exact_fee gf
  have b:=MersenneAdjacentPrice.exact_fee bf
  have strict : W (gate q)<W (buyer q) := by rw [g,b];omega
  have paid:=below (gate q) pos unit strict
  obtain ⟨lo,hi⟩:=contacts inv q
  exact ⟨g,b,strict,hi.symm.trans (paid.symm.trans lo)⟩

theorem named {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*(7246+19683*u)))) :
    IndependentParentFrontier.Q P (c (9*(7246+19683*u))) := by
  let s:=7246+19683*u
  let j:=9*s
  obtain ⟨q,eq⟩:=exponent u
  have ee : a j=770+54*(7246+19683*u) := by unfold j s a;omega
  rw [←ee] at eq
  have buyerEq : B j=buyer q := by unfold B;omega
  change TriplingAgreementBelowWith W P (B j) at below
  have localBelow:=below
  rw [buyerEq] at localBelow
  have bought:=(buy inv q localBelow).2.2.2
  have scale : (2:ℕ)^(a j)=32*2^(a j-5) := by
    calc _=2^(5+(a j-5)) := congrArg (fun n:ℕ=>2^n) (by unfold a;omega)
         _=_ := by rw [pow_add];rfl
  have e:= (arithmetic q).2.1
  have h:=AdjacentReverseWords.heads (X:=2^(a j-5)) (v:=v q) (by omega)
  have lo:=lab inv 16 (81*v q-1)
  have hi:=lab inv 14 (v q-1)
  rw [h.1] at lo
  rw [h.2] at hi
  exact (MersenneAdjacentPrice.source inv s below).mpr (finish_edge inv j (lo.symm.trans (bought.trans hi)))
#print axioms buy
#print axioms named
end ProofB
end CollatzConjecture.DepthEightOneGate
