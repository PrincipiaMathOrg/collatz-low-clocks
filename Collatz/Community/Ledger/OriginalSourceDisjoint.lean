import Collatz.Community.Ledger.OriginalSourceAnchor
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.OriginalEvenIntervalPrice
namespace CollatzConjecture.OriginalSourceDisjoint
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (rank)
open Row314CommonRank (Below)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314SmallerTransfers (Meets)
open OriginalEvenIntervalPrice (actualRate rate multiplier)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

noncomputable abbrev Mark (b : ℕ) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra b
noncomputable abbrev stock := Row314TariffBottom.weight Row314FootRank.high fee scale
private theorem retained {c : ℕ} (no : ¬Mark c) : old c=multiplier*stock c := by
  classical
  exact Row314CostlyTerminalLift.at_retained no
theorem price (k : ℕ) : old (10+288*k)=actualRate*(10+288*k) := by
  have no : ¬Mark (10+288*k) := by intro m;have one:=m.1.1;omega
  rw [retained no]
  unfold stock
  rw [OriginalEvenIntervalPrice.price]
  change multiplier*(rate (2^640) (2^78)*(10+288*k))=(multiplier*rate (2^640) (2^78))*(10+288*k)
  ring
open OriginalSourceAnchor (donor)
open Row314ExternalBudget (previous)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source Live)
set_option exponentiation.threshold 8192

theorem anchor_floor (t : ℕ) : donor t ≤ previous (donor t) := by
  apply Row314PrepaidRank.physical
  rw [OriginalSourceAnchor.row,price]
  exact Nat.le_mul_of_pos_left _ (by decide +kernel)

theorem purchase_of_meeting {b : ℕ} (one : b%576=82) (contact : Meets b (9*b-1)) :
    Row314ExternalBudget.Purchased b := by
  let t:=previous b
  let d:=donor t
  have shape : d=154954+1179648*t := rfl
  have ext : Row314ExternalBudget.External d := by unfold Row314ExternalBudget.External;omega
  have denied : ¬previous d<previous b := by
    have large : t<d := by omega
    exact (large.trans_le (anchor_floor t)).not_gt
  have supported : Row314CertifiedBudgetRank.Supports previous d (previous b) := by
    intro P inv _
    exact meet_labels inv ⟨17,17,OriginalSourceAnchor.contacts t⟩
  have bought : Row314ExternalBudget.rank d<Row314ExternalBudget.rank b :=
    (Row314CertifiedBudgetRank.purchase_iff (fun e => e one) ext denied).mpr supported
  exact ⟨d,by omega,by omega,ext,denied,bought,fun P inv _=>meet_labels inv contact⟩

theorem separate {h : ℕ} (src : Source h) : ¬Meets (parent h) (9*parent h-1) :=
  fun contact=>src.external (purchase_of_meeting (Row314CostedPointed.only_height_one src.callback).1 contact)

theorem counterexample {h : ℕ} (src : Source h) : ¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1) := by
  classical
  by_contra! both
  obtain ⟨i,hi⟩:=(reachesOne_iff_shortcut _).mp both.1
  obtain ⟨j,hj⟩:=(reachesOne_iff_shortcut _).mp both.2
  exact separate src ⟨i,j,hi.trans hj.symm⟩

theorem empty_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ h, ¬Source h := by
  constructor
  · rintro ⟨cycles,bounds⟩ h s
    have low : 0 < parent h := by unfold parent;omega
    have high : 0 < 9*parent h-1 := by omega
    rcases counterexample s with l|r
    · exact l (collatz_of_open_steps cycles bounds _ low)
    · exact r (collatz_of_open_steps cycles bounds _ high)
  · intro empty
    apply Row314ResidualBuyerRank.open_steps_iff.mpr
    intro h source
    exact (empty h source).elim

theorem live_empty_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ b, ¬Live b := by
  rw [empty_iff]
  constructor
  · rintro empty b ⟨h,_,s⟩;exact empty h s
  · intro empty h s;exact empty _ ⟨h,rfl,s⟩
#print axioms purchase_of_meeting
#print axioms separate
#print axioms counterexample
#print axioms empty_iff
#print axioms live_empty_iff
end CollatzConjecture.OriginalSourceDisjoint
