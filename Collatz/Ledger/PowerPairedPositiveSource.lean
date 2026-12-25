import Collatz.Ledger.PowerPairedPositiveOrder

/-!
# No first tripling source of either near shape

The two signed neighbours independently supply the other input
of a variable-clock fork.  The top possible tie J=k+2 disappears.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


theorem from_five (i : Inv P) (o : a%8=7) (p : P a) (h : P (3*a-5)) :
    P (3*a) := by
  obtain ⟨c,r⟩ : ∃ c, a=8*c-1 ∧ 0<c := ⟨a/8+1,by omega⟩
  have w:=r.1
  have u:=r.2
  rw [PowerTriplingBand.seven i o,show (3*a-1)/4=6*c-1 by omega]
  rcases PowerSixTriple.triple i (m:=6*c-1) (by omega) with b|b
  · apply b.mpr
    rw [show (6*c-1)/2=3*c-1 by omega]
    rwa [show 3*a-5=2*(2*(2*(3*c-1))) by omega,halves i,halves i,halves i] at h
  exact b.mpr ((turn i (x:=a) (by omega) (by omega)).mp p)

theorem from_seven (i : Inv P) (o : a%32=27) (p : P a) (h : P (3*a-7)) :
    P (3*a) := by
  obtain ⟨c,rfl⟩ : ∃ c, a=32*c+27 := ⟨a/32,by omega⟩
  rw [PowerTriplingBand.twentySeven i o,show (9*(32*c+27)-3)/16=18*c+15 by omega]
  rcases PowerSixTriple.triple i (m:=18*c+15) (by omega) with b|b
  · apply b.mpr
    rw [show 3*(32*c+27)-7=2*(48*c+37) by omega,halves i] at h
    have l:=(turn i (x:=48*c+37) (y:=2*(2*(2*(9*c+7)))) (by omega) (by omega)).mp h
    rw [halves i,halves i,halves i] at l
    rwa [show (18*c+15)/2=9*c+7 by omega]
  have g:=(PowerTriplingBand.step i (x:=32*c+27) (by omega)).mp p
  unfold PowerTriplingBand.next at g
  apply b.mpr
  rwa [show 2*(18*c+15)+1=(9*(32*c+27)+5)/8 by omega]

theorem PositiveRow.source (f : PositiveRow s v j) (g : FirstPositive s v j) :
    (3^(j-1)*v)%8≠7 ∧ (3^(j-1)*v)%32≠27 := by
  obtain ⟨_,b,c,_⟩:=f.neighbours g
  have p:=f.tall
  have r : 3*(3^(j-1)*v)=3^j*v := by
    rw [←mul_assoc,←pow_succ',show j-1+1=j by omega]
  rw [←r] at b c
  exact ⟨fun a => f.stop.high (from_five inv a f.stop.low c),
    fun a => f.stop.high (from_seven inv a f.stop.low b)⟩

theorem PositiveRow.no_top (f : PositiveRow s v j) (g : FirstPositive s v j)
    (m : FirstColumn s t k) (b : v=toll t) : j≠k+2 := by
  intro e
  have h:=f.tall
  have r:=m.scale
  rw [←b] at r
  have a : 3^(j-1)*v=3*(4*t+1) := by
    rw [show j-1=k+1 by omega,pow_succ',mul_assoc,←r]
  have y:=(f.source g).1
  rw [a] at y
  have u : s.P (4*t+1-5) := by
    have z:=f.panels (k-2) (by omega) (by omega)
    have c : 9*(3^(k-2)*v)=3^k*v := by
      rw [←mul_assoc,show (9:ℕ)=3^2 by decide,←pow_add,show 2+(k-2)=k by omega]
    rw [r,←c]
    exact z.2.2
  have z : s.P (4*t+1) := by rw [r];exact g.before _ (by omega)
  have w : s.P (3*(4*t+1)) := by rw [←a];exact f.stop.low
  have p : ¬s.P (3*(4*t+1)-1) := by
    have i : Inv s.P := inv
    rw [show 3*(4*t+1)-1=2*(6*t+1) by omega,halves i]
    exact m.high
  rcases pure_fork inv (by omega) p with ⟨_,_⟩|⟨_,q⟩|⟨_,q|q⟩
  · omega
  · exact q w
  · exact q u
  exact q z

theorem PositiveRow.prior (f : PositiveRow s v j) (g : FirstPositive s v j)
    (m : FirstColumn s t k) (d : U s)
    (b : v<toll t ∨ (v=toll t ∧ j≤k+2)) :
    (v<toll t ∨ (v=toll t ∧ j≤k+1)) ∧ s.P (3^(j-1)*v-1) := by
  have hi:=f.tall
  have o:=g.odd
  have l : v<toll t ∨ (v=toll t ∧ j≤k+1) := by
    rcases b with p|⟨p,h⟩
    · exact .inl p
    have :=f.no_top g m p
    exact .inr ⟨p,by omega⟩
  exact ⟨l,m.line d (by omega) (by omega) (by omega)⟩

#print axioms from_five
#print axioms from_seven
#print axioms PositiveRow.source
#print axioms PositiveRow.no_top
#print axioms PositiveRow.prior
end CollatzConjecture.PowerPairedPropagation
