import Collatz.Community.Ledger.Remaining729Words
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.Remaining729Payments
open Function Remaining729Words
open EvenCoverActualParent (W)
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (i : Fin 12) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N i q-12)) :
    W (C i q)=81000*C i q ∧ W (N i q-12)=81000*(N i q-12) ∧ W (C i q)<W (N i q-12) ∧
    (P (N i q/16-1) ↔ P (N i q/8-1)) := by
  obtain ⟨n,even,pos,gate,high,phase,small⟩:=geometry i q
  have norm : MersenneFiveWords.normal (N i q-12) := by
    left;rw [n];refine ⟨by omega,?_,by omega⟩;rintro ⟨x,h⟩;omega
  have old:=MersenneAdjacentPrice.exact_fee norm
  have fee:=MersenneAdjacentPrice.exact_fee (Or.inr ⟨gate,high,phase⟩ : MersenneFiveWords.normal (C i q))
  have strict : W (C i q)<W (N i q-12) := by rw [fee,old];omega
  have buy:=below (C i q) pos (by omega) strict
  obtain ⟨lo,hi⟩:=contacts i q
  let r:=row i
  have x:=lab inv r.t (C i q)
  have y:=lab inv r.u (9*C i q-1)
  rw [lo] at x;rw [hi] at y
  have a:=x.trans (lab inv r.j _).symm
  have b:=y.trans (lab inv r.h _).symm
  have eq:=a.symm.trans (buy.trans b)
  refine ⟨fee,old,strict,?_⟩
  rcases orientation i with ⟨f,g⟩|⟨f,g⟩
  · simpa only [f,g] using eq
  · simpa only [f,g] using eq.symm

theorem named {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (i : Fin 12) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*((row i).s+(row i).period*z)))) :
    let j:=9*((row i).s+(row i).period*z)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=(row i).s+(row i).period*z
  let j:=9*s
  let e:=MixedNamedEvenHelper.a j
  obtain ⟨q,power⟩:=powers i z
  have ee : e=770+54*s := by unfold e j MixedNamedEvenHelper.a;omega
  change 2^(770+54*s)=N i q at power
  rw [←ee] at power
  have small : 4≤e := by rw [ee];omega
  have p4 : (2:ℕ)^e=16*2^(e-4) := by
    calc _=2^(4+(e-4)) := congrArg (fun n:ℕ=>2^n) (by omega)
         _=_ := by rw [pow_add];rfl
  have p3 : (2:ℕ)^e=8*2^(e-3) := by
    calc _=2^(3+(e-3)) := congrArg (fun n:ℕ=>2^n) (by omega)
         _=_ := by rw [pow_add];rfl
  have buyer : MixedNamedEvenHelper.B j=N i q-12 := congrArg (fun n:ℕ=>n-12) power
  have bl:=below
  change TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B j) at bl
  rw [buyer] at bl
  have edge:=(original inv i q bl).2.2.2
  rw [show N i q/16=2^(e-4) by omega,show N i q/8=2^(e-3) by omega] at edge
  exact (MersenneAdjacentPrice.source inv s below).mpr edge

#print axioms original
#print axioms named
end CollatzConjecture.Remaining729Payments
