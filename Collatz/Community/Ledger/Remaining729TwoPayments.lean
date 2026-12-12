import Collatz.Community.Ledger.Remaining729TwoContacts
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.Remaining729TwoPayments
open Function Remaining729TwoContacts
open EvenCoverActualParent (W)
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

theorem fees (q : ℕ) :
    W (X q)=81000*X q ∧ W (Y q)=81000*Y q ∧ W (N q-12)=81000*(N q-12) ∧
    W (X q)<W (N q-12) ∧ W (Y q)<W (N q-12) := by
  obtain ⟨n,_,rx,sx,_,ry,sy⟩:=geometry q
  have normalX : MersenneFiveWords.normal (X q) := by
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨k,h⟩;omega
  have normalY : MersenneFiveWords.normal (Y q) := by
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨k,h⟩;omega
  have normalO : MersenneFiveWords.normal (N q-12) := by
    left;rw [n];refine ⟨by omega,?_,by omega⟩;rintro ⟨k,h⟩;omega
  have fx:=MersenneAdjacentPrice.exact_fee normalX
  have fy:=MersenneAdjacentPrice.exact_fee normalY
  have fo:=MersenneAdjacentPrice.exact_fee normalO
  exact ⟨fx,fy,fo,by rw [fx,fo];omega,by rw [fy,fo];omega⟩

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (N q-12)) : P (N q/16-1) ↔ P (N q/8-1) := by
  obtain ⟨_,xp,xr,_,yp,yr,_⟩:=geometry q
  obtain ⟨_,_,_,xc,yc⟩:=fees q
  have px:=below (X q) xp (by omega) xc
  have py:=below (Y q) yp (by omega) yc
  obtain ⟨entry,middle,exitEq⟩:=paths q
  have a:=lab inv 24 (X q)
  have b:=lab inv 15 (9*X q-1)
  have c:=lab inv 17 (9*Y q-1)
  rw [entry] at a;rw [middle] at b;rw [exitEq] at c
  have ax:=a.trans (lab inv 1 _).symm
  have byGate:=b.trans (lab inv 10 _).symm
  exact ax.symm.trans (px.trans (byGate.trans (py.trans c)))

theorem named {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(10935+59049*u)))) :
    let j:=9*(10935+59049*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=10935+59049*u
  let j:=9*s
  let e:=MixedNamedEvenHelper.a j
  obtain ⟨q,power⟩:=powers u
  have ee : e=770+54*s := by unfold e j MixedNamedEvenHelper.a;omega
  change 2^(770+54*s)=N q at power
  rw [←ee] at power
  have small : 4≤e := by rw [ee];omega
  have p4 : (2:ℕ)^e=16*2^(e-4) := by
    calc _=2^(4+(e-4)) := congrArg (fun n:ℕ=>2^n) (by omega)
         _=_ := by rw [pow_add];rfl
  have p3 : (2:ℕ)^e=8*2^(e-3) := by
    calc _=2^(3+(e-3)) := congrArg (fun n:ℕ=>2^n) (by omega)
         _=_ := by rw [pow_add];rfl
  have buyer : MixedNamedEvenHelper.B j=N q-12 := congrArg (fun n:ℕ=>n-12) power
  have bl:=below
  change TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B j) at bl
  rw [buyer] at bl
  have edge:=original inv q bl
  rw [show N q/16=2^(e-4) by omega,show N q/8=2^(e-3) by omega] at edge
  exact (MersenneAdjacentPrice.source inv s below).mpr edge

#print axioms fees
#print axioms original
#print axioms named
end CollatzConjecture.Remaining729TwoPayments
