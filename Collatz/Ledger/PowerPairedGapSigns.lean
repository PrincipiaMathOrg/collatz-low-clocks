import Collatz.Ledger.PowerPairedGapPhase
import Collatz.Ledger.PowerRayTernary

/-!
# Two independent clocks in the reversed left comparison

The parity of the length of the first run decides the orientation.
With the appropriate source, the opposite pair is paid. The second
run decides whether the two labels must agree.
-/
namespace CollatzConjecture.PowerPairedGaps
open PowerCofactorJoins (A B left right turn)
open PowerPairedContact (Frame Located Remaining Contact)
open PowerPairedThird (Tree inv early minfail)
open PowerPairedLists (Prices Cross Goal)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Anchor Balance)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
open PowerLeftRay (iterate)
open PowerTradedPrice (factor)
open Row314CriticalTransfer (Inv)

set_option maxHeartbeats 6500000
set_option maxRecDepth 64000

open PowerBoundaryQuartet (halves)
open PowerRayUniversal (transport)
open PowerRayTernary (oddStep)
open PowerPairedHeight (odd_three)
open PowerPairedColumn (Exit)
open PowerPairedLists (Earlier)
open PowerPairedUnit (edge one_mod)
open PowerShortWitness (Missing)

variable {P : ℕ → Prop} {s : Data} {i b X l t a : ℕ}

theorem at_three (z : Inv P) (o : t%2=1) (l : ℕ) :
    P (1+4^l*(9*t)) ↔ P (3*(3^l*t)) := by
  have y:=odd_three o l
  rw [transport z,oddStep z (by omega : 3*(3^l*t)%2=1)]
  ring_nf

theorem at_six (z : Inv P) (t l : ℕ) :
    P (2+4^l*(9*t)) ↔ P (6*(3^l*t)+1) := by
  rw [PowerPositivePair.two z]
  have h:=PowerSixShort.turn z (x:=6*(3^l*t)+1) (y:=2+9*(3^l*t)) (by omega) (by omega)
  rw [h]
  ring_nf

structure Opposed (P : ℕ → Prop) (a : ℕ) : Prop where
  odd : a%2=1
  opposite : (P (3*a) ∧ ¬P (6*a+1)) ∨ (¬P (3*a) ∧ P (6*a+1))

theorem Opposed.stop (o : Opposed P a) (z : Inv P) : ¬Exit (3*a+1) := by
  intro h
  have c:=h.free z
  rw [show 2*(3*a+1)-1=6*a+1 by omega,Nat.add_sub_cancel] at c
  rcases o.opposite with ⟨r,b⟩|⟨r,b⟩
  · exact b (c.mpr r)
  exact r (c.mp b)

theorem Opposed.half (o : Opposed P a) (z : Inv P) :
    P (3*a) ↔ P (3*a/2) := by
  have p:=o.odd
  rcases PowerSixTriple.triple z (by omega : (3*a)%2=1) with h|h
  · exact h
  rw [show 2*(3*a)+1=6*a+1 by omega] at h
  rcases o.opposite with ⟨r,b⟩|⟨r,b⟩
  · exact False.elim (b (h.mp r))
  exact False.elim (r (h.mpr b))

theorem Phase.high (g : Phase s i b X) (o : t%2=1) (e : X=1+2*4^l*t)
    (d : s.P (9*X-7)) : s.P (3*(3^l*t)) ∧ ¬s.P (6*(3^l*t)+1) := by
  have z : Inv s.P:=inv
  have n:=g.bad
  rw [show 9*X-7=2*(1+4^l*(9*t)) by rw [e]; ring_nf; omega,halves z,at_three z o] at d
  rw [show 9*X-5=2*(2+4^l*(9*t)) by rw [e]; ring_nf; omega,halves z,at_six z] at n
  exact ⟨d,n⟩

theorem Phase.low (g : Phase s i b X) (o : t%2=1) (e : X=1+4*4^l*t)
    (d : s.P (3*X-1)) : ¬s.P (3*(3^l*t)) ∧ s.P (6*(3^l*t)+1) := by
  have z : Inv s.P:=inv
  have n:=g.bad
  rw [show 9*X-5=2*(2*(1+4^l*(9*t))) by rw [e]; ring_nf; omega,
    halves z,halves z,at_three z o] at n
  rw [show 3*X-1=2*(1+4^l*(6*t)) by rw [e]; ring_nf; omega,
    halves z,transport z,show 1+3^l*(6*t)=6*(3^l*t)+1 by ring] at d
  exact ⟨n,d⟩

theorem Phase.missing (g : Phase s i b X) (o : t%2=1) (e : X=1+2*4^l*t)
    (d : s.P (9*X-7)) (h : l=0 ∨ s.P (3*X-1)) :
    Missing s.P (3^l*t) ∧ ¬Earlier s.m s.w s.u s.c (3^l*t) := by
  have z : Inv s.P:=inv
  have v:=odd_three o l
  obtain ⟨c,f⟩:=g.high o e d
  have r : s.P (3^l*t) := by
    rcases h with rfl|h
    · have y:=g.start
      rw [e,pow_zero,mul_one,show 1+2*t-1=2*t by omega,halves z] at y
      rwa [pow_zero,one_mul]
    rw [show 3*X-1=2*(1+4^l*(3*t)) by rw [e]; ring_nf; omega,
      halves z,transport z,show 3^l*(3*t)=3*(3^l*t) by ring,← oddStep z v] at h
    exact h
  exact ⟨⟨v,r,f,c⟩,fun b => f (.join v b r c)⟩

theorem Phase.edge (g : Phase s i b X) (u : U s) (o : t%2=1) (e : X=1+4*4^l*t)
    (d : s.P (3*X-1)) : PowerPairedUnit.edge s.m s.w ≤ 3*(3^l*t)/2 := by
  have z:=u.frame.inv
  have a:=odd_three o l
  have c:=g.low o e d
  have p : Opposed s.P (3^l*t) := ⟨a,.inr c⟩
  by_contra! no
  exact c.1 ((p.half z).mpr (one_mod z u.frame.first early (by omega) no))

theorem Phase.both (g : Phase s i b X) (o : t%2=1) (e : X=1+2*4^l*t ∨ X=1+4*4^l*t)
    (d : 0 < i) : Opposed s.P (3^l*t) := by
  refine ⟨odd_three o l,?_⟩
  rcases e with h|h
  · exact .inl (g.high o h (g.seven_later d))
  exact .inr (g.low o h (g.one_later d))

theorem Reverse.exit (r : Reverse s (8^i*b)) (u : U s) (o : t%2=1)
    (e : 3^40*(9^i*b)=1+2*4^l*t ∨ 3^40*(9^i*b)=1+4*4^l*t)
    (d : 0 < i) : ¬Exit (3*(3^l*t)+1) :=
  (((u.pin r).phase (i:=i) (b:=b) u rfl).both o e d).stop u.frame.inv

theorem Reverse.thirteen (r : Reverse s (3*b)) (u : U s) (h : b%16=13) : False := by
  have z:=((u.pin r).phase (i:=0) (b:=3*b) u (by simp))
  simp only [pow_zero,one_mul] at z
  let t:=(3^40*(3*b)-1)/2
  have o : t%8=3 := by unfold t; omega
  have e : 3^40*(3*b)=1+2*4^0*t := by unfold t; omega
  have a:=z.high (by omega : t%2=1) e (z.seven (by simp))
  simp only [pow_zero,one_mul] at a
  have w : Opposed s.P t:=⟨by omega,.inl a⟩
  exact w.stop u.frame.inv ⟨1,(3*t+1)/2,by omega,by omega⟩

#print axioms at_three
#print axioms at_six
#print axioms Opposed.stop
#print axioms Opposed.half
#print axioms Phase.high
#print axioms Phase.low
#print axioms Phase.missing
#print axioms Phase.edge
#print axioms Phase.both
#print axioms Reverse.exit
#print axioms Reverse.thirteen
end CollatzConjecture.PowerPairedGaps
