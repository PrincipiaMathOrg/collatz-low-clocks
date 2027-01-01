import Collatz.Ledger.PowerGroupOffer

/-!
# Eliminating a group of auxiliary comparisons

A proof may use all buyers with index 3^k u + 2^k z, u in a
finite initial segment and z arbitrary. It suffices to construct
such proofs with bounded gaps in k. They may have unrelated shapes,
lengths and auxiliary indices. The same free interval works for
all ordinary invariant labels and all actual callers.
-/
namespace CollatzConjecture.PowerFreeBatch
open PowerFreeShift (Often)
open PowerGroupOffer (Group Assume simultaneous)
open PowerNormalizedDoors (Kind)
open PowerDoorFocus (rank Demand)
open PowerDoorDrop (Unpaid)
open PowerPositiveContact (Test)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv Active)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 2500000
set_option maxRecDepth 50000

variable {P : ℕ → Prop} {M W H k d : ℕ}

def Borrow (P : ℕ → Prop) (M k : ℕ) :=
  ∀ u, 0<u → u≤M → ∀ z, ∀ D : Kind, Q P (D.buyer (3^k*u+2^k*z))

def Interval (M W k : ℕ) :=
  ∀ i, i≤W → ∀ P : ℕ → Prop, Inv P → Borrow P M (k+i)

theorem on_progressions (M W p r : ℕ) (pos : 0<p) :
    ∃ h s : ℕ, 0<h ∧ ∀ t, Interval M W (r+p*(s+h*t)) := by
  obtain ⟨h,s,J,b,f⟩:=simultaneous M W p r pos
  refine ⟨h,s+h*J,b,fun t i l P inv u a c z D => ?_⟩
  rw [show s+h*J+h*t=s+h*(J+t) by ring]
  have t1 : J≤h*(J+t) := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ b)
  have t2 : s+h*(J+t)≤p*(s+h*(J+t)):=Nat.le_mul_of_pos_left _ pos
  have e : J≤r+p*(s+h*(J+t))+i := by omega
  exact (f (J+t) _ e).grants inv i l u a c z D

theorem interval (M W H : ℕ) : ∃ k, H≤k ∧ Interval M W k := by
  obtain ⟨h,s,_,f⟩:=on_progressions M W 1 H (by decide)
  exact ⟨_,Nat.le_add_right _ _,f 0⟩

/-- The shift can be chosen inside each sufficiently late interval.
Its witnesses need not be uniform across shifts. -/
def Frequent (F : ℕ → Prop) := ∃ H W : ℕ, ∀ k, H≤k → ∃ i, i≤W ∧ F (k+i)

theorem discharge {A : Prop} (inv : Inv P)
    (f : Frequent (fun k => Borrow P M k → A)) : A := by
  obtain ⟨H,W,g⟩:=f
  obtain ⟨k,b,t⟩:=interval M W H
  obtain ⟨i,l,c⟩:=g k b
  exact c (t i l _ inv)

/-- The lower ranks and the separating predicate are held fixed.
No assertion on the number of active edges is used here. -/
theorem barrier (a : Active rank d) :
    ∃ P : ℕ → Prop, Inv P ∧ Below rank P d ∧ ¬ Q P d ∧
      ∀ M W p r : ℕ, 0<p → ∃ h s : ℕ, 0<h ∧
        ∀ t i, i≤W → Borrow P M (r+p*(s+h*t)+i) := by
  obtain ⟨_,P,inv,low,bad⟩:=a
  refine ⟨P,inv,low,bad,fun M W p r l => ?_⟩
  obtain ⟨h,s,b,f⟩:=on_progressions M W p r l
  exact ⟨h,s,b,fun t i c => f t i c _ inv⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Unpaid d → ¬Test d → Below rank ReachesOne d →
      ∃ M, Frequent (fun k => Borrow ReachesOne M k → Q ReachesOne d) := by
  rw [PowerPositiveContact.open_steps_iff]
  constructor
  · intro f d a b c l
    exact ⟨1,0,0,fun _ _ => ⟨0,le_rfl,fun _ => f d a b c l⟩⟩
  intro f d a b c l
  obtain ⟨M,t⟩:=f d a b c l
  exact discharge invariant t

#print axioms on_progressions
#print axioms interval
#print axioms discharge
#print axioms barrier
#print axioms open_steps_iff
end CollatzConjecture.PowerFreeBatch
