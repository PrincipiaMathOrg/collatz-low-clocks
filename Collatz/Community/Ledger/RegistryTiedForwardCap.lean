import Collatz.Community.Ledger.RegistryTiedCensusCertificate
import Collatz.Community.Ledger.RegistryTiedCensusCore
import Collatz.Community.Ledger.RegistryOriginalComparison
import Collatz.Community.Ledger.OriginalForwardPaymentCap
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! Charge the original paired forward test only to uncertified live request
rows. The final denominator is the set of distinct physical parents. -/
namespace CollatzConjecture.RegistryTiedForwardCap

open Function Finset Classical
open FullHorizonOccupancy TriplingMersenneSupport TriplingOneFamilySparseRequests
open RegistryRowZeroWordCount RegistryParentCover RegistryPhysicalTotals
open RegistryHistogramFold RegistryTiedCensusCore RegistrySignatureAPI
open RegistryTiedForwardKernel (NoForward)
open ResistantTwoBlockNative (forwardCheck)

attribute [local irreducible] paperRequests

private theorem no_flag {B X : ℕ} (miss : NoForward B X) : forwardCheck B X=false := by
  cases flag : forwardCheck B X with
  | false => rfl
  | true =>
    simp only [forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq] at flag
    obtain ⟨i,hi,_,price⟩ := flag
    exact False.elim ((not_le_of_gt (miss i (by omega))) price)

def paid (B : ℕ) : Prop := forwardCheck B B=true ∧ forwardCheck B (9*B-1)=true

def uncertainRows : List RequestRay := paperRequests.tail.filter (fun r => !(RegistryTiedForwardKernel.check r))

private theorem eligible_zero {L B : ℕ} (mem : B ∈ rowZeroBand L) : B ∈ actual L ∧ ¬ paid B := by
  obtain ⟨band,large,phase,npos,alive⟩ := mem_filter.mp mem
  have drop := (live_iff_drops npos).mp ⟨npos,alive⟩
  rw [← RegistryCensusBelowTwenty.size_eq_log2_succ npos] at drop
  have sp := TiedInheritedLiveness.sparse_of_live_zero phase large drop
  have noUpper := OriginalRowZeroInheritedCallback.forward_miss large phase drop
  exact ⟨mem_filter.mpr ⟨band,sp⟩,fun yes => Bool.noConfusion (yes.2.symm.trans noUpper)⟩

private theorem witness_union {L B : ℕ} {rs : List RequestRay} (hit : B ∈ unionRows L rs) :
    ∃ r ∈ rs, ∃ t ∈ params r L, parent r t=B := by
  induction rs with
  | nil => simp [unionRows] at hit
  | cons r rs ih =>
    rw [unionRows] at hit
    rcases mem_union.mp hit with here | there
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp here
      exact ⟨r,by simp,t,ht,rfl⟩
    · obtain ⟨rr,hrr,t,ht,eq⟩ := ih there
      exact ⟨rr,List.mem_cons_of_mem _ hrr,t,ht,eq⟩

private theorem eligible_cover (L : ℕ) : (actual L).filter paid ⊆ unionRows L uncertainRows := by
  intro B h
  obtain ⟨reg,yes⟩ := mem_filter.mp h
  rcases mem_union.mp (original_subset L reg) with zero | tail
  · exact False.elim ((eligible_zero zero).2 yes)
  · obtain ⟨r,row,t,ht,rfl⟩ := witness_union tail
    have live := (mem_filter.mp ht).2.2
    have allowed : RegistryTiedForwardKernel.check r=false := by
      cases test : RegistryTiedForwardKernel.check r with
      | false => rfl
      | true =>
        rcases RegistryTiedForwardKernel.sound test live with low | up
        · exact False.elim (Bool.noConfusion (yes.1.symm.trans (no_flag low)))
        · exact False.elim (Bool.noConfusion (yes.2.symm.trans (no_flag up)))
    refine in_union ?_ ht
    unfold uncertainRows
    exact List.mem_filter.mpr ⟨row,by simp [allowed]⟩

private theorem sum_mask (L : ℕ) (rs : List RequestRay) :
    ((rs.filter fun r => !(RegistryTiedForwardKernel.check r)).map fun r => (params r L).card).sum =
      (rs.map fun r => if RegistryTiedForwardKernel.check r then 0 else (params r L).card).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases h : RegistryTiedForwardKernel.check r <;> simp [h,ih]

private theorem charge_factored (r : RequestRay) (Z : ℕ) :
    charge (fun e => e.micro*Z) r=(charge (fun e => e.micro) r)*Z := by
  unfold charge
  cases tag r <;> simp

/-- The verified remaining charge bounds both original forward flags. -/
theorem cap_of_census {L : ℕ} (large : 48 ≤ L)
    (total : (paperRequests.tail.map untiedCharge).sum=79444490) :
    80444490*((actual L).filter paid).card ≤ 79444490*(actual L).card := by
  let Z := (rowZeroBand L).card
  let raw := fun r => if RegistryTiedForwardKernel.check r then 0 else (params r L).card
  have parents : ((actual L).filter paid).card ≤ (paperRequests.tail.map raw).sum := by
    have upper := (card_le_card (eligible_cover L)).trans (union_bound L uncertainRows)
    exact upper.trans_eq (sum_mask L paperRequests.tail)
  have priced : 1000000*((actual L).filter paid).card ≤ 79444490*Z := calc
    _ ≤ 1000000*(paperRequests.tail.map raw).sum := Nat.mul_le_mul_left _ parents
    _ = (paperRequests.tail.map fun r => 1000000*raw r).sum :=
      (scale_sum paperRequests.tail raw 1000000).symm
    _ ≤ (paperRequests.tail.map fun r => Z*untiedCharge r).sum := by
      apply sum_le
      intro r row
      cases safe : RegistryTiedForwardKernel.check r with
      | true => simp [raw,untiedCharge,safe]
      | false =>
        have bound := charge_large large RegistryCanonicalHistogram.registry_perm
          (fun _ h => RegistryCanonicalHistogram.row_valid h)
          (fun _ h => RegistryPriceCertificate.approved h) row
        have direct : 1000000*(params r L).card ≤ Z*charge (fun e => e.micro) r := by
          rw [Nat.mul_comm Z (charge (fun e => e.micro) r)]
          simpa only [charge_factored,Z] using bound
        simpa [raw,untiedCharge,safe] using direct
    _ = Z*(paperRequests.tail.map untiedCharge).sum := scale_sum _ _ _
    _ = _ := by rw [total,Nat.mul_comm]
  have complement : rowZeroBand L ⊆ (actual L).filter (fun B => ¬ paid B) := by
    intro B mem
    exact mem_filter.mpr (eligible_zero mem)
  have size := card_le_card complement
  have partition := Finset.card_filter_add_card_filter_not (s:=actual L) paid
  omega

#print axioms cap_of_census

/-- The decoded canonical table certifies 10,518 accepted tied rows. -/
theorem certified_rows :
    (paperRequests.tail.map (fun r => (item r).1)).sum=10518 :=
  (score RegistryTiedCensusCertificate.totals).1

/-- The original paired forward test pays at most 79,444,490 / 80,444,490
of the distinct sparse parents in each binary band of index at least 48. -/
theorem whole_registry_cap {L : ℕ} (large : 48 ≤ L) :
    80444490*((actual L).filter paid).card ≤ 79444490*(actual L).card :=
  cap_of_census large (score RegistryTiedCensusCertificate.totals).2

#print axioms certified_rows
#print axioms whole_registry_cap
end CollatzConjecture.RegistryTiedForwardCap
