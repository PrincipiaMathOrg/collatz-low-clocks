import Collatz.Ledger.PowerHeightNine
import Collatz.Ledger.PowerHeightNineReverse

/-!
# Either implication alone suffices on one fixed odd progression

First run the ranked reduction to the actual required indices.
Each needed implication is at one of these indices or a positive
address selected by that index's reverse walk.
-/
namespace CollatzConjecture.PowerHeightNineDirected
open PowerHeightNineReverse (Up Down Source unit)
open PowerHeightNine (Call Close Required)
open PowerHeightNineTable (Nine)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (rank Demand)
open Row314CommonRank (Below)
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 140000000
set_option maxRecDepth 119000
set_option exponentiation.threshold 12000

variable {n j t : ℕ} {P : ℕ → Prop}

def Reach (n t : ℕ) :=
  Call n t ∨ ∃ j, Call n (j+1) ∧ ¬Close (buyer n) (j+1) ∧ Source j t

def Needed (t : ℕ) :=
  ∃ n, Demand (buyer n) ∧ Reach n t ∧ ¬Close (buyer n) t

def At (R : (ℕ → Prop) → ℕ → Prop) (P : ℕ → Prop) :=
  ∀ n, Demand (buyer n) → Below rank P (buyer n) →
    ∀ t, Reach n t → ¬Close (buyer n) t → R P t

theorem bounds (h : Reach n t) :
    0<t ∧ unit t%1458=991 ∧ unit t<2^126*buyer n := by
  rcases h with h|⟨j,h,_,s⟩
  · have a:=PowerHeightNine.bounds h
    change 0<t ∧ 991<unit t ∧ unit t%1458=991 ∧ unit t<2^73*buyer n at a
    omega
  have b : unit (j+1)<2^73*buyer n := (PowerHeightNine.bounds h).2.2.2
  have v:=s.2
  unfold unit at *
  omega

theorem full {R : (ℕ → Prop) → ℕ → Prop}
    (f : ∀ q, Nine P q → R P q) (inv : Inv P)
    (a : Demand (buyer n)) (low : Below rank P (buyer n))
    (ok : ∀ t, Reach n t → ¬Close (buyer n) t → R P t)
    (h : Reach n t) : R P t := by
  by_cases g : Close (buyer n) t
  · exact f _ (PowerHeightNine.paid inv a low g)
  exact ok _ h g

theorem forward (inv : Inv P) (ok : At Up P) : PowerHeightNine.At P := by
  intro n a low t call far
  refine ⟨ok n a low t (.inl call) far,?_⟩
  cases t with
  | zero => exact (Nat.lt_irrefl 0 (PowerHeightNine.bounds call).1).elim
  | succ j =>
    apply PowerHeightNineReverse.down inv
    intro u h
    exact full (R:=Up) (fun _ e => e.mp) inv a low (ok n a low)
      (.inr ⟨j,call,far,h⟩)

theorem backward (inv : Inv P) (ok : At Down P) : PowerHeightNine.At P := by
  intro n a low t call far
  refine ⟨?_,ok n a low t (.inl call) far⟩
  cases t with
  | zero => exact (Nat.lt_irrefl 0 (PowerHeightNine.bounds call).1).elim
  | succ j =>
    apply PowerHeightNineReverse.up inv
    intro u h
    exact full (R:=Down) (fun _ e => e.mpr) inv a low (ok n a low)
      (.inr ⟨j,call,far,h⟩)

theorem up_required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Needed t → Up ReachesOne t := by
  constructor
  · exact fun ok t _ => (PowerHeightNine.all_of_open ok t).mp
  intro h
  exact PowerHeightNine.open_steps_iff.mpr (forward invariant
    (fun n a _ t r f => h t ⟨n,a,r,f⟩))

theorem down_required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Needed t → Down ReachesOne t := by
  constructor
  · exact fun ok t _ => (PowerHeightNine.all_of_open ok t).mpr
  intro h
  exact PowerHeightNine.open_steps_iff.mpr (backward invariant
    (fun n a _ t r f => h t ⟨n,a,r,f⟩))

theorem forward_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0<t → ReachesOne (991+1458*t) → ReachesOne (9*(991+1458*t)) := by
  constructor
  · exact fun ok t _ => (PowerHeightNine.all_of_open ok t).mp
  intro h
  apply up_required_iff.mpr
  rintro t ⟨n,_,a,_⟩
  exact h t (bounds a).1

theorem backward_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0<t → ReachesOne (9*(991+1458*t)) → ReachesOne (991+1458*t) := by
  constructor
  · exact fun ok t _ => (PowerHeightNine.all_of_open ok t).mpr
  intro h
  apply down_required_iff.mpr
  rintro t ⟨n,_,a,_⟩
  exact h t (bounds a).1

#print axioms bounds
#print axioms full
#print axioms forward
#print axioms backward
#print axioms up_required_iff
#print axioms down_required_iff
#print axioms forward_iff
#print axioms backward_iff
end CollatzConjecture.PowerHeightNineDirected
