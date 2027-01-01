import Collatz.Ledger.PowerPairedGapSigns
import Collatz.Ledger.PowerDelayedCentre
import Collatz.Community.Ledger.TriplingSparseWitness

/-!
# Converting every reversed buyer into a sixfold failure

Both parities use clock 41 on A, and 64 against 1 on B.
A first trit failure or a new sixfold failure follows at every step.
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

set_option maxHeartbeats 5800000
set_option maxRecDepth 64000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}

def source (q : ℕ) := shortcutStep (3^40*q-1)

theorem compare_clocks (a : ℕ) :
    shortcutStep (9*a+4)=shortcutStep (6*shortcutStep a+1) := by
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem clocks (p : 0<q) :
    shortcutStep^[41] (A q)=source q ∧
    shortcutStep^[64] (B q)=shortcutStep (6*source q+1) := by
  have j : shortcutStep^[40] (A q) = 3^40*q-1 :=
    Nat.eq_sub_of_add_eq (PowerLeftRay.first_clock p)
  have k : shortcutStep^[63] (B q) = 9*(3^40*q-1)+4 := by
    have h:=PowerLeftRay.second_clock p
    omega
  exact ⟨(Function.iterate_succ_apply' shortcutStep 40 (A q)).trans (congrArg shortcutStep j),
    (Function.iterate_succ_apply' shortcutStep 63 (B q)).trans
      ((congrArg shortcutStep k).trans (compare_clocks _))⟩

theorem residue (p : 0<q) :
    0<source q ∧ source q%3=(if q%2=1 then 1 else 2) := by
  unfold source shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem labels (z : Inv P) (p : 0<q) :
    (P (A q) ↔ P (source q)) ∧ (P (B q) ↔ P (6*source q+1)) := by
  obtain ⟨a,b⟩:=clocks p
  rw [iterate z 41 (A q),a,iterate z 64 (B q),b,← z _]
  simp

structure Loss (P : ℕ → Prop) (t : ℕ) : Prop where
  pos : 0<t
  low : P t
  high : ¬P (6*t+1)

theorem start (d : Reverse s q) (g : U s) : Loss s.P (source q) := by
  have z:=(g.pin d).located
  have c:=labels g.frame.inv z.pos
  exact ⟨(residue z.pos).1,c.1.mp z.low,fun y => z.bad (c.2.mpr y)⟩

theorem norm (p : 0<t) :
    ∃ l u : ℕ, u%2=1 ∧ (t=4^l*u ∨ t=2*4^l*u) := by
  obtain ⟨j,u,o,rfl⟩:=Nat.exists_eq_two_pow_mul_odd p.ne'
  refine ⟨j/2,u,Nat.odd_iff.mp o,?_⟩
  rcases show j=2*(j/2) ∨ j=1+2*(j/2) by omega with y|y
  · exact .inl (by nth_rw 1 [y]; rw [pow_mul]; rfl)
  exact .inr (by nth_rw 1 [y]; rw [pow_add,pow_mul]; rfl)

theorem Loss.input (f : Loss P t) (a : Inv P)
    (e : t=4^l*u ∨ t=2*4^l*u) : P u := by
  have b:=f.low
  rcases e with rfl|rfl
  · rwa [show 4^l=2^(2*l) by rw [pow_mul]; rfl,zero_line a] at b
  rwa [mul_assoc,halves a,show 4^l=2^(2*l) by rw [pow_mul]; rfl,zero_line a] at b

theorem fold (u l : ℕ) :
    shortcutStep^[2*l] (6*(4^l*u)+1)=6*(3^l*u)+1 := by
  rw [show 6*(4^l*u)+1=1+4^l*(6*u) by ring,PowerDelayedCentre.run]
  ring

theorem Loss.one (f : Loss P (4^l*u)) (z : Inv P) : ¬P (6*(3^l*u)+1) := by
  have y:=f.high
  rwa [iterate z (2*l),fold] at y

theorem Loss.two (f : Loss P (2*4^l*u)) (z : Inv P) (o : u%2=1) : ¬P (3*(3^l*u)) := by
  have x:=odd_three o l
  have y:=f.high
  rw [show 6*(2*4^l*u)+1=1+4^(l+1)*(3*u) by ring,
    PowerRayUniversal.transport z,
    show 3^(l+1)*(3*u)=3*(3*(3^l*u)) by ring,
    ← PowerRayTernary.oddStep z (by omega : 3*(3^l*u)%2=1)] at y
  exact y

/-- Positive trit powers are removed without any bound on either clock. -/
structure Pass (t v l u h z : ℕ) : Prop where
  odd : u%2=1
  index : t=4^l*u
  height : 0<h
  down : 3*(3^l*u)+1=2^h*z
  exit : 3^h*z=4*v+1

theorem Pass.positive (w : Pass t v l u h z) : v%3=2 ∧ 0<v := by
  have e:=w.exit
  have b:=w.height
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero b.ne'
  rw [pow_succ',mul_assoc] at e
  omega

theorem hinge (g : b+1=2^h*z) (y : 3^h*z=4*v+1) :
    shortcutStep^[h+2] b=v ∧
    shortcutStep^[h+2] (2*b+1)=6*v+1 := by
  have o : 0<z := by
    by_contra! r
    rw [show z=0 by omega,mul_zero] at g
    omega
  have p:=TriplingSparseWitness.tower h z o
  have e:=TriplingSparseWitness.tower (h+1) z o
  rw [← g,y,Nat.add_sub_cancel,Nat.add_sub_cancel] at p
  rw [pow_succ' 2,mul_assoc,← g,pow_succ' 3,mul_assoc,y,
    show 2*(b+1)-1=2*b+1 by omega,
    show 3*(4*v+1)-1=12*v+2 by omega] at e
  constructor
  · rw [show h+2=2+h by omega,Function.iterate_add_apply,p,
      Function.iterate_succ_apply,Function.iterate_one]
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega
  rw [Function.iterate_succ_apply',e,
    shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
  omega

theorem Pass.clocks (w : Pass t v l u h z) :
    shortcutStep^[h+2] (3*(3^l*u))=v ∧
    shortcutStep^[h+2+2*l] (6*t+1)=6*v+1 := by
  obtain ⟨a,b⟩:=hinge w.down w.exit
  refine ⟨a,?_⟩
  rw [Function.iterate_add_apply,w.index,fold,show 6*(3^l*u)+1=2*(3*(3^l*u))+1 by omega]
  exact b

theorem Pass.push (w : Pass t v l u h z) (a : Inv P)
    (m : Missing P (3^l*u)) : Loss P v := by
  have b:=m.last
  rw [iterate a (h+2),w.clocks.1] at b
  have c:=m.middle
  rw [iterate a (h+2),show shortcutStep^[h+2] (6*(3^l*u)+1)=6*v+1 by
    have e:=w.clocks.2
    rwa [Function.iterate_add_apply,w.index,fold] at e] at c
  exact ⟨w.positive.2,b,c⟩

#print axioms compare_clocks
#print axioms clocks
#print axioms residue
#print axioms labels
#print axioms start
#print axioms norm
#print axioms Loss.input
#print axioms fold
#print axioms Loss.one
#print axioms Loss.two
#print axioms Pass.positive
#print axioms hinge
#print axioms Pass.clocks
#print axioms Pass.push
end CollatzConjecture.PowerPairedPropagation
