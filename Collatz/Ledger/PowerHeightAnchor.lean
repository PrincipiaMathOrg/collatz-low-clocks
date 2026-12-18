import Collatz.Ledger.PowerOneHeight
import Collatz.Ledger.PowerCycleLifts

/-!
# Natural descent on the single height-one family

The orbit pair at q = 2 enters 1 and 2 after 26 shortcuts.
The two slopes, including the 729 in the input, are 3^15 and
3^16. This gives all doubling comparisons in that coordinate
at the explicit price 2 + 2^26 times the index.
-/
namespace CollatzConjecture.PowerHeightAnchor
open Function
open Row314CriticalTransfer (Inv)
open PowerCycleBudget (toEven toOdd)
open PowerCycleLifts (Ready)
open PowerOneHeight (After)
open PowerPairTransfer (orbit atEnd)
open Row314PositiveFloor (line)
open ThreeHeightSixGateCertificates (value)
set_option maxHeartbeats 85000000
set_option maxRecDepth 86000
set_option exponentiation.threshold 8192

abbrev M : ℕ := 2^26
abbrev C : ℕ := 3^15

def Low (P : ℕ → Prop) (N : ℕ) := ∀ q, 0<q → q<N → After P q
def F (P : ℕ → Prop) (u : ℕ) := P (1+C*u)
def G (P : ℕ → Prop) (u : ℕ) := P (2+C*u)

variable {P : ℕ → Prop} {N n u w k a c x y z : ℕ}

theorem phase1 (inv : Inv P) (u : ℕ) : F P (2*u) ↔ G P (3*u) := by
  have h:=toEven inv (C*u)
  rw [Nat.mul_left_comm 2,Nat.mul_left_comm 3] at h
  exact h

theorem phase2 (inv : Inv P) (u : ℕ) : G P (2*u) ↔ F P u := by
  have h:=toOdd inv (C*u)
  rw [Nat.mul_left_comm 2] at h
  exact h

theorem seed (inv : Inv P) (u : ℕ) : After P (2+M*u) ↔ (F P u ↔ F P (2*u)) := by
  have l:=orbit inv (f:=⟨2,M⟩) (k:=26) (by decide) PowerOneHeight.second.left u
  have r:=orbit inv (f:=⟨2,M⟩) (k:=26) (by decide) PowerOneHeight.second.right u
  rw [show atEnd PowerOneHeight.second.left ⟨2,M⟩ 26=⟨1,C⟩ by decide +kernel] at l
  rw [show atEnd PowerOneHeight.second.right ⟨2,M⟩ 26=⟨2,C*3⟩ by decide +kernel] at r
  change P (5744+6561*(2+M*u)) ↔ P (2+C*3*u) at r
  rw [Nat.mul_assoc] at r
  exact iff_congr l (r.trans (phase1 inv u).symm)

theorem twice (inv : Inv P) (low : Low P N) (fit : 2+M*u<N) :
    F P (2*u) ↔ F P u := ((seed inv u).mp (low _ (by omega) fit)).symm

theorem second_phase (inv : Inv P) (low : Low P N) (fit : 2+M*u<N) :
    G P (3*u) ↔ F P u := (phase1 inv u).symm.trans (twice inv low fit)

theorem first_phase (inv : Inv P) (low : Low P N) (fit : 2+2*M*u<N) :
    F P (3*u) ↔ F P u := by
  have a:=(phase2 inv (3*u)).symm
  rw [Nat.mul_left_comm 2] at a
  have f : 2+M*(2*u)<N := by unfold M at *;omega
  exact a.trans ((second_phase inv low f).trans (twice inv low (by unfold M at *;omega)))

theorem down (inv : Inv P) (low : Low P N) (fit : 2+M*(3^a*w)<N) :
    F P (3^a*w) ↔ F P w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc] at fit ⊢
    unfold M at *
    exact (first_phase inv low (by unfold M;omega)).trans (ih (by omega))

def Address (N w x : ℕ) :=
  ∃ k a z : ℕ, (z=1 ∨ z=2) ∧
    shortcutStep^[k] x=z+3^16*(3^a*w) ∧ 2+M*(3-z)*(3^a*w)<N

theorem arrive (inv : Inv P) (low : Low P N) (hit : Address N w x) : P x ↔ F P w := by
  obtain ⟨j,r,s,phase,h,fit⟩:=hit
  have v:=line inv j x
  rw [h,show (3:ℕ)^16=C*3 by decide,Nat.mul_assoc] at v
  rcases phase with rfl|rfl
  · have b : 2+2*M*(3^r*w)<N := by unfold M at *;omega
    exact v.trans ((first_phase inv low b).trans (down inv low (by unfold M at *;omega)))
  have b : 2+M*(3^r*w)<N := by unfold M at *;omega
  exact v.trans ((second_phase inv low b).trans (down inv low b))

def Contact (N : ℕ) :=
  ∃ w, 0<w ∧ Address N w (638+729*N) ∧ Address N w (5744+6561*N)

theorem paid (inv : Inv P) (low : Low P N) (hit : Contact N) : After P N := by
  obtain ⟨v,_,l,r⟩:=hit
  exact (arrive inv low l).trans (arrive inv low r).symm

#print axioms phase1
#print axioms phase2
#print axioms seed
#print axioms twice
#print axioms second_phase
#print axioms first_phase
#print axioms down
#print axioms arrive
#print axioms paid
end CollatzConjecture.PowerHeightAnchor
