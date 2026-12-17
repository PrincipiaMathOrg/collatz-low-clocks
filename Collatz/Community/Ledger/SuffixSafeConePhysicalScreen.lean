import Collatz.Community.Ledger.SuffixSafeConePriceScreen
import Collatz.Community.Ledger.SuffixSafeConePhysicalIndexB
import Collatz.Community.Ledger.SuffixSafeConePhysicalCheck

/-! The gate relaxation used by the three exact 10897 charts. Nonzero
rows use a checked finite residue cycle. Row zero keeps its original test. -/
namespace CollatzConjecture.SuffixSafeWallet.ConePhysicalScreen
open TriplingOneFamilySparseRequests TriplingMersenneSupport RegistryHistogramComposition
open ConePhysicalCheck ConePhysicalBoards ConePriceScreen
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def row (r : RequestRay) := decide (r.parentStride%144=0) &&
  (groupCheck 65536 binary denied65536 r || groupCheck 62208 mixed denied62208 r ||
   groupCheck 59049 ternary denied59049 r)

def eligible (B : ℕ) :=
  passes 65536 binary denied65536 (B/144) || passes 62208 mixed denied62208 (B/144) ||
    passes 59049 ternary denied59049 (B/144) || liveRay Nat.size firstRay B

theorem eligible_of_row {r : RequestRay} (h : row r=true) (t : ℕ) (phase : parent r t%144=10)
    (live : liveRay Nat.size r (parent r t)=true) : eligible (parent r t)=true := by
  have both:=Bool.and_eq_true_iff.mp h
  have stride : r.parentStride%144=0 := of_decide_eq_true both.1
  unfold eligible
  rcases Bool.or_eq_true_iff.mp both.2 with l|r
  · rcases Bool.or_eq_true_iff.mp l with b|m
    · simp [group_sound stride b t phase live]
    · simp [group_sound stride m t phase live]
  · simp [group_sound stride r t phase live]

def chunk (i : ℕ) := (rowsAt i).all row
private theorem registry : paperRequests=firstRay :: paperRequests.tail := rfl
attribute [local irreducible] paperRequests

theorem original_of_chunks (checked : ∀ i, i<295 → chunk i=true) {B : ℕ}
    (sparseB : S B) : eligible B=true := by
  obtain ⟨r,mem,t,st,eq,phase,no⟩:=sparse_iff.mp sparseB
  rw [←eq] at phase ⊢
  have live:=liveRay_of_survives st phase no
  rw [registry] at mem
  rcases List.mem_cons.mp mem with h|tail
  · subst r
    simp [eligible,live]
  · apply eligible_of_row _ t phase live
    rw [physical_tail] at tail
    rcases List.mem_cons.mp tail with h|rest
    · subst r
      decide +kernel
    · obtain ⟨i,ih,rm⟩:=List.mem_flatMap.mp rest
      exact List.all_eq_true.mp (checked i (List.mem_range.mp ih)) r rm

end CollatzConjecture.SuffixSafeWallet.ConePhysicalScreen
