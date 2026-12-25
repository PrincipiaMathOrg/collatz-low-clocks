import Collatz.Community.Ledger.Row314Depth15PositivePairs
import Collatz.Community.Ledger.Row314Depth15CancelledResidual
import Collatz.Community.Ledger.Row314Depth15ReverseSquare

namespace CollatzConjecture.Row314Depth15PositivePairResidual

open ThreeLowPairRank (Q)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314PrepaidFrontier (old)
open Row314Depth15ExpandingReturns (index)
open Row314Depth15CancelledResidual (Survives AfterCancellation)
open Row314Depth15PositivePairs (Transfer bank Valid)

abbrev liftIndex (v : ℕ) := 440167633289216+641959232274432*v

private theorem physical_at (v : ℕ) : parent (liftIndex v)=Row314Depth15PositivePairs.lower v := by
  unfold liftIndex parent Row314Depth15PositivePairs.lower
  ring

private theorem same_physical (v : ℕ) :
    Row314Depth15ReverseSquareContacts.physical v=Row314Depth15PositivePairs.lower v := rfl

/-- The actual depth-15 Shield tariff purchases the final helper and
contradicts the original Source field, for either straight or crossed lanes. -/
theorem no_source {r : Transfer} (mem : r∈bank) {w : ℕ} (positive : 0<w) :
    ¬Source (index (r.buyer+2^r.depth*w)) := by
  let v := r.buyer+2^r.depth*w
  let u := r.helper+2^r.helperDepth*w
  have cert := Row314Depth15PositivePairs.bank_valid mem
  have less : Row314Depth15ReverseSquareContacts.physical u <
      Row314Depth15ReverseSquareContacts.physical v := by
    rw [same_physical,same_physical]
    exact Row314Depth15PositivePairs.helper_smaller cert positive
  have fee := Row314Depth15ReverseSquare.price_mono less
  obtain ⟨positiveHelper,unit⟩ := Row314Depth15ReverseSquare.unit_and_pos u
  obtain ⟨first,second⟩ := Row314Depth15PositivePairs.contacts cert w
  intro source
  have address : parent (index v)=Row314Depth15ReverseSquareContacts.physical v := by
    rw [same_physical]
    exact physical_at v
  apply source.crossed
  have order : old (Row314Depth15ReverseSquareContacts.physical u)<old (parent (index v)) := by
    rw [address]
    exact fee
  cases lane : r.crossed
  · refine .inl (.inr (.inr (.inl ⟨Row314Depth15ReverseSquareContacts.physical u,
      positiveHelper,unit,order,⟨r.buyerLo,r.helperLo,?_⟩,⟨r.buyerHi,r.helperHi,?_⟩⟩)))
    · rw [address,same_physical,same_physical]
      simpa [Row314Depth15PositivePairs.arm,lane,v,u] using first
    · rw [address,same_physical,same_physical]
      simpa [Row314Depth15PositivePairs.arm,Row314Depth15PositivePairs.upper,lane,v,u] using second
  · refine .inr ⟨Row314Depth15ReverseSquareContacts.physical u,positiveHelper,unit,order,
      ⟨r.buyerLo,r.helperLo,?_⟩,⟨r.buyerHi,r.helperHi,?_⟩⟩
    · rw [address,same_physical,same_physical]
      simpa [Row314Depth15PositivePairs.arm,Row314Depth15PositivePairs.upper,lane,v,u] using first
    · rw [address,same_physical,same_physical]
      simpa [Row314Depth15PositivePairs.arm,Row314Depth15PositivePairs.upper,lane,v,u] using second

/-- The punctured part uses the explicit paid helper. At displacement
zero the original seed exclusion is already available separately. -/
def PositiveCovered (v : ℕ) : Prop :=
  ∃ r∈bank, ∃ w, 0<w ∧ v=r.buyer+2^r.depth*w

def AfterPositive (P : ℕ → Prop) : Prop :=
  ∀ v, Survives v → ¬PositiveCovered v → Source (index v) →
    ¬Purchased (parent (index v)) → Below rank P (parent (index v)) → Q P (parent (index v))

theorem afterCancellation_iff_afterPositive {P : ℕ → Prop} :
    AfterCancellation P ↔ AfterPositive P := by
  constructor
  · intro old v survives _ source unpaid below
    exact old v survives source unpaid below
  · intro next v survives source unpaid below
    have out : ¬PositiveCovered v := by
      rintro ⟨r,mem,w,positive,rfl⟩
      exact no_source mem positive source
    exact next v survives out source unpaid below

private def MissDirect (d s : ℕ) (r : ℕ × ℕ) : Prop :=
  2^r.1∣2^d ∧ s%2^r.1≠r.2

private instance (d s : ℕ) (r : ℕ × ℕ) : Decidable (MissDirect d s r) := by
  unfold MissDirect
  infer_instance

private def MissReturn (d s : ℕ) (r : ℕ × ℕ) : Prop :=
  65536∣2^d ∧ 65536∣r.2 ∧ r.1≤r.2 ∧ (s+r.1)%65536≠0

private instance (d s : ℕ) (r : ℕ × ℕ) : Decidable (MissReturn d s r) := by
  unfold MissReturn
  infer_instance

private theorem old_uncovered {d s : ℕ}
    (direct : Row314Depth15DirectCover.rays.all (fun r => decide (MissDirect d s r))=true)
    (reverse : Row314Depth15Residual.expCuts.all (fun r => decide (MissReturn d s r))=true)
    (w : ℕ) : Row314Depth15Residual.Uncovered (s+2^d*w) := by
  constructor
  · intro r has
    obtain ⟨dvd,apart⟩ := of_decide_eq_true (List.all_eq_true.mp direct r has)
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd w),Nat.add_zero,Nat.mod_mod]
    exact apart
  · intro r has t equal
    obtain ⟨divStep,divRay,size,apart⟩ := of_decide_eq_true (List.all_eq_true.mp reverse r has)
    have bounded : r.1≤r.2*(t+1) := size.trans (Nat.le_mul_of_pos_right _ (by omega))
    have address : s+r.1+2^d*w=r.2*(t+1) := by
      calc
        s+r.1+2^d*w = (s+2^d*w)+r.1 := by ring
        _ = (r.2*(t+1)-r.1)+r.1 := by rw [equal]
        _ = _ := Nat.sub_add_cancel bounded
    have mod := congrArg (fun x : ℕ => x%65536) address
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left divRay _),Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left divStep _),Nat.add_zero,Nat.mod_mod] at mod
    exact apart mod

private def MissPrevious (d s : ℕ) (r : Row314Depth15CancelledBank.Bridge) : Prop :=
  65536∣2^d ∧ 65536∣2^r.depth ∧ s%65536≠r.residue%65536

private instance (d s : ℕ) (r : Row314Depth15CancelledBank.Bridge) :
    Decidable (MissPrevious d s r) := by unfold MissPrevious; infer_instance

private def Separated (r : Transfer) : Prop :=
  Row314Depth15DirectCover.rays.all (fun x => decide (MissDirect r.depth r.buyer x))=true ∧
  Row314Depth15Residual.expCuts.all (fun x => decide (MissReturn r.depth r.buyer x))=true ∧
  Row314Depth15CancelledBank.bank.all (fun x => decide (MissPrevious r.depth r.buyer x))=true

private instance (r : Transfer) : Decidable (Separated r) := by unfold Separated; infer_instance

private theorem checked_separation {r : Transfer} (mem : r∈bank) : Separated r := by
  have all : bank.all (fun x => decide (Separated x))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r mem)

/-- All new cylinders were still live in the prior explicit arithmetic
filter, including the direct bank, return classes and late cancellation bank. -/
theorem survives_before_positive {r : Transfer} (mem : r∈bank) (w : ℕ) :
    Survives (r.buyer+2^r.depth*w) := by
  obtain ⟨direct,returns,prior⟩ : Separated r := checked_separation mem
  refine ⟨old_uncovered direct returns w,?_⟩
  intro x hx hit
  obtain ⟨ownDiv,oldDiv,apart⟩ := of_decide_eq_true (List.all_eq_true.mp prior x hx)
  have low := congrArg (fun n : ℕ => n%65536) hit
  rw [Nat.mod_mod_of_dvd _ oldDiv,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left ownDiv _),Nat.add_zero,Nat.mod_mod] at low
  exact apart low

#print axioms no_source
#print axioms afterCancellation_iff_afterPositive
#print axioms survives_before_positive
end CollatzConjecture.Row314Depth15PositivePairResidual
