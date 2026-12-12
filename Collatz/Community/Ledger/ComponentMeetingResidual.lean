import Collatz.Community.Ledger.ComponentPacketStrictShare
import Collatz.Community.Ledger.DirectedClock24

/-! The component packet and the physical clock-24 test at one cutoff.
Every new loss comes from a parent still present at the previous stage. -/
namespace CollatzConjecture.ComponentMeetingResidual

open Finset TriplingOneFamilySparseRequests TriplingUnpaidSparseResidual
open AffinePhysicalShare (upTo)
open SymmetricShare (sparseUpTo)

def Remaining (B : ℕ) : Prop := ComponentPacketSourceRule.Support B ∧ ¬ DirectedClock24.Hit B

theorem old_step_iff_meet : OneFamilyChainEndToEnd.StepOnS ↔
    ∀ B, 0 < B → Remaining B → Meet B := by
  rw [ComponentPacketSourceRule.old_step_iff_meet]
  constructor
  · exact fun h B pos live => h B pos live.1
  · intro h B pos live
    by_cases hit : DirectedClock24.Hit B
    · exact DirectedClock24.meet_of_hit hit
    · exact h B pos ⟨live,hit⟩

private theorem directed_paper {B : ℕ} (h : DirectedPrefixSourceRule.Support B) :
    TriplingMersenneSupport.S B := by
  obtain ⟨r,mem,live⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨r,DirectedPrefixSourceRule.remaining_mem_paper mem,live⟩

private theorem row1398_kept : DirectedClock24.row1398 ∈ ComponentPacketSourceRule.remaining :=
  List.mem_filter.mpr ⟨DirectedClock24.row1398_directed,by decide +kernel⟩

private theorem row_zero_kept : DirectedSurvivorShare.rowZero ∈ ComponentPacketSourceRule.remaining :=
  List.mem_filter.mpr ⟨DirectedSurvivorShare.rowZero_mem,by decide +kernel⟩

def RemovedByClock (B : ℕ) : Prop := ComponentPacketSourceRule.Support B ∧ DirectedClock24.Hit B

theorem clock_family {u : ℕ} (live : FullHorizonOccupancy.Live (DirectedClock24.source1398 u)) :
    RemovedByClock (DirectedClock24.parent1398 u) :=
  ⟨DirectedClock24.row1398_active row1398_kept live,DirectedClock24.row1398_hit u⟩

theorem remaining_family {u : ℕ} (live : FullHorizonOccupancy.Live (DirectedClock24.sourceZero u)) :
    Remaining (DirectedClock24.parentZero u) :=
  ⟨DirectedClock24.rowZero_active row_zero_kept live,DirectedClock24.rowZero_misses u⟩

theorem clock_share (X : ℕ) (large : 2^51 ≤ X) :
    (sparseUpTo X).card ≤ 18822*24*2^56*(upTo RemovedByClock X).card :=
  AffinePhysicalShare.row1398_share RemovedByClock (fun _ h => clock_family h) X large

theorem remaining_share (X : ℕ) (large : 51208120046 ≤ X) :
    (sparseUpTo X).card ≤ 18822*24*2^39*(upTo Remaining X).card :=
  AffinePhysicalShare.sparse_share DirectedClock24.survivor_bounds Remaining
    (fun _ live => remaining_family live) ((by decide : 2^34 ≤ 51208120046).trans large) large

private noncomputable def missing (parents : Finset ℕ) (target : ℕ → Prop) : Finset ℕ := by
  classical
  exact parents.filter (fun B => ¬target B)

/-- Count disjoint physical losses along nested supports. -/
private theorem accumulate (parents extra : Finset ℕ) (old new : ℕ → Prop)
    {a b c : ℕ} (sub : ∀ B, new B → old B)
    (adds : ∀ B ∈ extra, B ∈ parents ∧ old B ∧ ¬new B)
    (earlier : a*parents.card ≤ c*(missing parents old).card)
    (later : b*parents.card ≤ c*extra.card) :
    (a+b)*parents.card ≤ c*(missing parents new).card := by
  classical
  have disjoint : Disjoint (missing parents old) extra := by
    apply Finset.disjoint_left.mpr
    exact fun B ho he => (mem_filter.mp ho).2 (adds B he).2.1
  have counts : (missing parents old).card+extra.card ≤ (missing parents new).card := by
    rw [←card_union_of_disjoint disjoint]
    apply card_le_card
    intro B mem
    rcases mem_union.mp mem with past | added
    · obtain ⟨inside,gone⟩ := mem_filter.mp past
      exact mem_filter.mpr ⟨inside,fun h => gone (sub B h)⟩
    · obtain ⟨inside,_,gone⟩ := adds B added
      exact mem_filter.mpr ⟨inside,gone⟩
  calc
    _ = a*parents.card+b*parents.card := Nat.add_mul ..
    _ ≤ c*(missing parents old).card+c*extra.card := Nat.add_le_add earlier later
    _ = _ := (Nat.mul_add ..).symm
    _ ≤ _ := Nat.mul_le_mul_left c counts

private theorem counted {p : ℕ → Prop} {B X : ℕ} (h : B ∈ upTo p X) :
    B ∈ Icc 1 X ∧ p B := by
  classical
  simpa only [AffinePhysicalShare.upTo,Finset.mem_filter] using h

private theorem component_count (X : ℕ) (large : 2^60 ≤ X) :
    278593*(sparseUpTo X).card ≤ 18822*24*2^65*(missing (sparseUpTo X) ComponentPacketSourceRule.Support).card := by
  classical
  apply accumulate (sparseUpTo X) (ComponentPacketStrictShare.familyLosses X)
    DirectedPrefixSourceRule.Support ComponentPacketSourceRule.Support (a:=278529) (b:=64)
    (fun _ h => ComponentPacketSourceRule.support_sub h)
  · intro B h
    obtain ⟨bound,_,prior,gone⟩ := counted h
    exact ⟨mem_filter.mpr ⟨bound,directed_paper prior⟩,prior,gone⟩
  · exact DirectedPrefixStrictShare.total_positive_share X large
  · have h := ComponentPacketStrictShare.original_share X ((by decide : (2:ℕ)^54 ≤ 2^60).trans large)
    calc
      _ ≤ 64*(18822*24*2^59*(ComponentPacketStrictShare.familyLosses X).card) :=
        Nat.mul_le_mul_left 64 h
      _ = _ := by ring

noncomputable def totalRemoved (X : ℕ) : Finset ℕ := missing (sparseUpTo X) Remaining

theorem total_share (X : ℕ) (large : 2^60 ≤ X) :
    279105*(sparseUpTo X).card ≤ 18822*24*2^65*(totalRemoved X).card := by
  classical
  apply accumulate (sparseUpTo X) (upTo RemovedByClock X)
    ComponentPacketSourceRule.Support Remaining (a:=278593) (b:=512) (fun _ h => h.1)
  · intro B h
    obtain ⟨bound,prior,hit⟩ := counted h
    have original := directed_paper (ComponentPacketSourceRule.support_sub prior)
    exact ⟨mem_filter.mpr ⟨bound,original⟩,prior,fun h => h.2 hit⟩
  · exact component_count X large
  · have h := clock_share X ((by decide : (2:ℕ)^51 ≤ 2^60).trans large)
    calc
      _ ≤ 512*(18822*24*2^56*(upTo RemovedByClock X).card) := Nat.mul_le_mul_left 512 h
      _ = _ := by ring

#print axioms old_step_iff_meet
#print axioms remaining_share
#print axioms total_share
end CollatzConjecture.ComponentMeetingResidual
