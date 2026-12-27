import Collatz.Ledger.PowerShortData
import Collatz.Ledger.PowerTriplingWindow
import Collatz.Ledger.PowerTriplingMinimum

/-!
# A single missing middle with both neighbours paid

Every first ordinary failure gives a short return at a bounded
odd index. The index can change in the longer case. Both neighbouring
labels are now true at the same witness.
-/
namespace CollatzConjecture.PowerShortWitness
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerTriplingReturn (Forward Reverse even_rungs top)
open PowerTriplingMinimum (Good)
open PowerShortTree (basic_license)
open PowerRayUniversal (two)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 6100000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m x u v : ℕ}

structure Missing (P : ℕ → Prop) (v : ℕ) : Prop where
  odd : v%2=1
  start : P v
  middle : ¬P (6*v+1)
  last : P (3*v)

structure Position (m v : ℕ) : Prop where
  lower : m ≤ 6*v+1
  upper : v ≤ 144*m

theorem from_unit (h : First P m) (r : x%12=7) (n : x<2*m+1) (z : ¬P x) :
    ∃ v, Position m v ∧ Missing P v := by
  have j : m ≤ x := le_of_not_gt (fun f => z (h.earlier _ (by omega) f))
  obtain ⟨v,rfl⟩:∃ v, x=6*v+1 := ⟨x/6,by omega⟩
  exact ⟨v,⟨by omega,by omega⟩,by omega,h.earlier _ (by omega) (by omega),z,
    h.earlier _ (by omega) (by omega)⟩

theorem from_tree (i : Inv P) (h : First P m) (e : m%24=15) :
    ∃ v, Position m v ∧ Missing P v := by
  obtain ⟨j,rfl⟩:∃ j, m=24*j+15 := ⟨m/24,by omega⟩
  by_contra g
  apply PowerShortData.solved P i j h
  apply basic_license
  intro v o a b c
  by_contra z
  have l : 24*j+15 ≤ 6*v+1 := le_of_not_gt (fun f => z (h.earlier _ (by omega) f))
  exact g ⟨v,⟨l,a⟩,o,b,z,c⟩

theorem witness (i : Inv P) (h : First P m) :
    ∃ v, Position m v ∧ Missing P v := by
  have s:=PowerSixShort.shape i h
  by_cases x : m%12=7
  · exact from_unit h x (by omega) h.missing
  by_cases y : m%24=15
  · exact from_tree i h y
  have b:=(PowerTriplingBand.at_first i h).bits
  have z:=(PowerTriplingBand.second i h (by omega)).2.2.1
  unfold PowerTriplingBand.next at z
  exact from_unit h (by omega) (by omega) z

theorem Missing.rungs (i : Inv P) (g : Missing P v) :
    P (1+3*v) ∧ ¬P (1+6*v) ∧ P (1+12*v) := by
  obtain ⟨a,b,_⟩:=even_rungs i g.odd
  refine ⟨a.mpr g.start,?_,b.mpr g.last⟩
  rw [Nat.add_comm]
  exact g.middle

theorem Missing.directions (i : Inv P) (g : Missing P v) :
    Forward P (1+4*v) ∧ Reverse P (1+8*v) := by
  obtain ⟨a,b,c⟩:=g.rungs i
  refine ⟨⟨(two i _).mpr a,fun e => b ((top i _).mp e)⟩,?_⟩
  rw [show 1+8*v=1+4*(2*v) by omega]
  unfold Reverse
  rw [two i,top i,show 3*(2*v)=6*v by omega,show 6*(2*v)=12*v by omega]
  exact ⟨b,c⟩

theorem Missing.after (g : Missing P v) (l : PowerSixOrder.Below P u) : u ≤ v :=
  le_of_not_gt (fun k => g.middle ((l v g.odd k).mp g.start))

theorem at_buyer (i : Inv P) (a : P 1) (l : PowerSixOrder.Below P u)
    (o : u%2=1) (z : ¬P (6*u+1)) :
    Missing P u ∨ (u%8=5 ∧ First P (3*u) ∧
      ∃ v, u<v ∧ v ≤ 432*u ∧ Missing P v) := by
  by_cases b : P (3*u)
  · exact .inl ⟨o,PowerSixTriple.source i a l (by omega),z,b⟩
  obtain ⟨e,h,_⟩:=PowerTriplingReturn.actual i a l o b
  obtain ⟨v,p,g⟩:=witness i h
  have s:=g.after l
  have d : u≠v := by rintro rfl;exact b g.last
  have t:=p.upper
  exact .inr ⟨e,h,v,by omega,by omega,g⟩

def Complete (P : ℕ → Prop) :=
  ∀ v, v%2=1 → P v → P (3*v) → P (6*v+1)

theorem complete (i : Inv P) (a : P 1) (c : Complete P) : ∀ x, 0<x → P x := by
  intro x p
  by_contra g
  obtain ⟨_,_,h⟩:=PowerSixBand.first a p g
  obtain ⟨v,_,q⟩:=witness i h
  exact q.middle (c v q.odd q.start q.last)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Complete ReachesOne := by
  constructor
  · exact fun ok _ _ _ _ => collatz_of_open_steps ok.1 ok.2 _ (by omega)
  intro c
  by_contra g
  obtain ⟨m,h⟩:=PowerSixBand.force g
  exact h.missing (complete invariant ⟨0,rfl⟩ c m (by have := h.high;omega))

#print axioms from_unit
#print axioms from_tree
#print axioms witness
#print axioms Missing.rungs
#print axioms Missing.directions
#print axioms Missing.after
#print axioms at_buyer
#print axioms complete
#print axioms open_steps_iff
end CollatzConjecture.PowerShortWitness
