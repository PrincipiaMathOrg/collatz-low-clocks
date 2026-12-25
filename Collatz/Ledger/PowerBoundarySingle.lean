import Collatz.Ledger.PowerNinePrimitive
import Collatz.Ledger.PowerBoundarySummable

/-!
# A single tripling comparison at the same index

The two unused signs can be interchanged by moving between
1+18a and 7+128a. At a=48u this exactly reproduces the adjacent
comparison around the 1,2 cycle. It also identifies a single pair
in the negative-offset tower, without any synchronization hypothesis.
-/
namespace CollatzConjecture.PowerBoundarySingle
open PowerPairTransfer (Inv orbit)
open PowerNinePrimitive (Residual)
open PowerBoundaryLinks (Loss)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open Row314CommonRank (Below)
open PowerHeightNineReverse (unit)
open PowerBoundaryQuartet (halves)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 46000000
set_option maxRecDepth 60000

def y (a : ℕ) := 1+18*a
def z (a : ℕ) := 7+128*a
def w (a : ℕ) := 1+16*a
def slot (t : ℕ) := 87+128*t

variable {P : ℕ → Prop}

theorem flip (inv : Inv P) (a : ℕ) :
    (P (y a) ↔ P (3*z a)) ∧ (P (3*y a) ↔ P (z a)) := by
  have l:=orbit inv (f:=⟨0,64⟩) (k:=6) (by decide) ⟨21,6⟩ a
  have r:=orbit inv (f:=⟨0,64⟩) (k:=6) (by decide) ⟨7,2⟩ a
  have p:=orbit inv (f:=⟨0,2⟩) (k:=1) (by decide) ⟨3,27⟩ a
  change P (21+6*(0+64*a)) ↔ P (1+18*a) at l
  change P (7+2*(0+64*a)) ↔ P (10+162*a) at r
  change P (3+27*(0+2*a)) ↔ P (5+81*a) at p
  rw [show 21+6*(0+64*a)=3*z a by unfold z;omega] at l
  rw [show 7+2*(0+64*a)=z a by unfold z;omega,show 10+162*a=2*(5+81*a) by omega,
    halves inv] at r
  rw [show 3+27*(0+2*a)=3*y a by unfold y;omega] at p
  exact ⟨l.symm,p.trans r.symm⟩

theorem negative (inv : Inv P) (a : ℕ) :
    (P (z a) ↔ P (27*w a-1)) ∧ (P (3*z a) ↔ P (9*w a-1)) := by
  have l:=orbit inv (f:=⟨0,8⟩) (k:=3) (by decide) ⟨7,16⟩ a
  have r:=orbit inv (f:=⟨0,8⟩) (k:=3) (by decide) ⟨21,48⟩ a
  change P (7+16*(0+8*a)) ↔ P (26+432*a) at l
  change P (21+48*(0+8*a)) ↔ P (8+144*a) at r
  rw [show 7+16*(0+8*a)=z a by unfold z;omega,show 26+432*a=27*w a-1 by unfold w;omega] at l
  rw [show 21+48*(0+8*a)=3*z a by unfold z;omega,show 8+144*a=9*w a-1 by unfold w;omega] at r
  exact ⟨l,r⟩

theorem cycle (inv : Inv P) (u : ℕ) :
    (P (3*y (48*u)) ↔ P (1+729*u)) ∧ (P (y (48*u)) ↔ P (2+729*u)) := by
  have l:=orbit inv (f:=⟨0,32⟩) (k:=5) (by decide) ⟨3,81⟩ u
  have r:=orbit inv (f:=⟨0,32⟩) (k:=5) (by decide) ⟨1,27⟩ u
  change P (3+81*(0+32*u)) ↔ P (1+729*u) at l
  change P (1+27*(0+32*u)) ↔ P (2+729*u) at r
  rw [show 3+81*(0+32*u)=3*y (48*u) by unfold y;omega] at l
  rw [show 1+27*(0+32*u)=y (48*u) by unfold y;omega] at r
  exact ⟨l,r⟩

theorem tower (inv : Inv P) (u : ℕ) :
    (P (1+729*u) ↔ P (27*(1+768*u)-1)) ∧
    (P (2+729*u) ↔ P (9*(1+768*u)-1)) := by
  obtain ⟨p,q⟩:=cycle inv u
  obtain ⟨l,r⟩:=flip inv (48*u)
  obtain ⟨a,b⟩:=negative inv (48*u)
  rw [show 1+768*u=w (48*u) by unfold w;omega]
  exact ⟨p.symm.trans (r.trans a),q.symm.trans (l.trans b)⟩

theorem same_loss (inv : Inv P) (u : ℕ) :
    Loss 729 P u ↔ 0<u ∧ ¬(P (3*(1+864*u)) → P (1+864*u)) := by
  obtain ⟨p,q⟩:=cycle inv u
  rw [show 1+864*u=y (48*u) by unfold y;omega,Loss,←p,←q]

theorem at_nine (inv : Inv P) (t : ℕ) :
    (P (unit t) ↔ P (27*(1+768*slot t)-1)) ∧
    (P (9*unit t) ↔ P (9*(1+768*slot t)-1)) := by
  obtain ⟨l,r⟩:=PowerNineTwo.translate inv t
  obtain ⟨p,q⟩:=tower inv (slot t)
  rw [show PowerNineTwo.left t+1=2+729*slot t by unfold PowerNineTwo.left slot;omega] at r
  exact ⟨l.symm.trans p,r.symm.trans q⟩

def Return (P : ℕ → Prop) (t : ℕ) :=
  P (27*(1+768*slot t)-1) → P (9*(1+768*slot t)-1)

theorem identity (inv : Inv P) (t : ℕ) :
    PowerNineFlow.Up P t ↔ Return P t :=
  imp_congr (at_nine inv t).1 (at_nine inv t).2

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → Below rank ReachesOne (buyer n) →
      ∀ t, Residual n t → Return ReachesOne t := by
  rw [PowerNinePrimitive.open_steps_iff]
  unfold PowerNinePrimitive.At
  simp_rw [identity invariant]

#print axioms flip
#print axioms negative
#print axioms cycle
#print axioms tower
#print axioms same_loss
#print axioms at_nine
#print axioms identity
#print axioms open_steps_iff
end CollatzConjecture.PowerBoundarySingle
