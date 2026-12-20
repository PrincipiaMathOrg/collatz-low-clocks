import Collatz.Ledger.PowerPairedUnder24Data

/-!
# A single high join from a low Missing in the class 5 mod 16

The positive and negative arms are obtained at the same invariant.
Only the final trit comparison uses x = 1 mod 9. The price u ≥ 64x + 21
need not be an equality.
-/
namespace CollatzConjecture.PowerPairedInterior
open PowerPairTransfer (Inv)
open PowerShortWitness (Missing)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerPairedGaps (Data U)
set_option maxHeartbeats 4600000
set_option maxRecDepth 44000

variable {s : Data} {x q v : ℕ} {P : ℕ → Prop}

theorem launch (i : Inv P) (g : Missing P x) (a : x%16=5)
    (e : 2*q=9*x+1) : P q ∧ P (3*q) := by
  have h : P (3*x/2) := by
    rcases PowerSixTriple.triple i (m:=3*x) (by omega) with b|b
    · exact b.mp g.last
    have y:=b.mp g.last
    rw [show 2*(3*x)+1=6*x+1 by omega] at y
    exact (g.middle y).elim
  refine ⟨(turn i (by omega) (by omega)).mp g.last,?_⟩
  have b:=(turn i (x:=3*x/2) (y:=(9*x-1)/4) (by omega) (by omega)).mp h
  apply (PowerTriplingBand.seven i (by omega)).mpr
  exact (turn i (by omega) (by omega)).mp b

theorem carry (i : Inv P) (e : 2*q=9*x+1) :
    (P (3*(8*x+1)) ↔ P (6*q+1)) ∧ (P (8*x+1) ↔ P (6*x+1)) := by
  constructor
  · have a:=turn i (x:=3*(8*x+1)) (y:=36*x+5) (by omega) (by omega)
    have b:=turn i (x:=36*x+5) (y:=2*(6*q+1)) (by omega) (by omega)
    exact a.trans (b.trans (halves i _))
  have a:=turn i (x:=8*x+1) (y:=2*(6*x+1)) (by omega) (by omega)
  exact a.trans (halves i _)

theorem arms (d : U s) (g : Missing s.P x) (a : x%16=5)
    (l : s.m≤3*x) (p : 9*x+1<2*s.u) : s.P (3*(8*x+1)) ∧ ¬s.P (8*x+1) := by
  obtain ⟨q,e⟩ : ∃ q, 2*q=9*x+1 := ⟨(9*x+1)/2,by omega⟩
  obtain ⟨b,c⟩:=launch d.frame.inv g a e
  obtain ⟨left,right⟩:=carry d.frame.inv e
  refine ⟨left.mpr ?_,fun h => g.middle (right.mp h)⟩
  exact .join (by omega) (.inr ⟨by omega,.inl (by omega)⟩) b c

theorem down (d : U s) (g : Missing s.P x) (a : x%16=5) (h : x%9=1)
    (l : s.m≤3*x) (p : 9*x+1<2*s.u) : 9*s.z≤8*x+1 := by
  obtain ⟨v,e⟩ : ∃ v, 9*v=8*x+1 := ⟨(8*x+1)/9,by omega⟩
  obtain ⟨b,c⟩:=arms d g a l p
  rw [show 3*(8*x+1)=27*v by omega] at b
  rw [← e] at c
  by_contra! j
  exact c (.walk b (.base (.down (by omega) (by omega) .seed)))

theorem strict (d : U s) (w : s.m≤3*s.w) (g : Missing s.P x)
    (a : x%16=5) (h : x%9=1) (l : s.m≤3*x) (p : 64*x+21 ≤ s.u) :
    3*s.z<s.m := by
  have q:=down d g a h l (by omega)
  have u:=PowerPairedUnder24.price d w
  omega

theorem first (d : U s) (w : s.m≤3*s.w)
    (a : s.w%16=5) (h : s.w%9=1) (p : 64*s.w+21 ≤ s.u) : 3*s.z<s.m := by
  have g : Missing s.P s.w :=
    ⟨d.prices.odd, .start (.inl rfl),
     d.bad (.inr (.inr ⟨s.w,.inl rfl,rfl⟩)), .last (.inl rfl)⟩
  exact strict d w g a h w p

#print axioms launch
#print axioms carry
#print axioms arms
#print axioms down
#print axioms strict
#print axioms first
end CollatzConjecture.PowerPairedInterior
