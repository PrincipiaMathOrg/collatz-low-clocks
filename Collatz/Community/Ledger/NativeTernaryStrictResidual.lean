import Collatz.Community.Ledger.NativeTernaryReceipt
import Collatz.Community.Ledger.NativeTernaryPositiveShare
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.TriplingForwardBandResidual


/-! Native sparse membership of the three physical parents of the two-gate
receipt at index 1301019308. Only two compressed table chunks are decoded. -/
namespace CollatzConjecture.NativeAnchorSparse
open TriplingMersenneSupport TriplingOneFamilySparseRequests

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def anchorRay : RequestRay := ⟨5474815,2985984,2162890,1179648⟩
private def firstGateRay : RequestRay := ⟨868399,497664,183178,104976⟩

private theorem anchor_mem : anchorRay ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨chunks[262]'(by decide +kernel), List.getElem_mem _, by decide +kernel⟩

private theorem first_gate_mem : firstGateRay ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨chunks[225]'(by decide +kernel), List.getElem_mem _, by decide +kernel⟩

/-- Request row 16794, parameter 158814 and source 474221537791. -/
theorem parent_sparse : S 187346780362 := by
  unfold S
  change sparse Nat.size paperRequests (parent anchorRay 158814) = true
  apply sparse_of_request anchor_mem (by decide) (by decide)
  change drops 474221537791 (Nat.size 474221537791) 474221537791 = false
  decide +kernel

/-- Request row 14450, parameter 1485540 and source 739300646959. -/
theorem first_gate_sparse : S 155946230218 := by
  unfold S
  change sparse Nat.size paperRequests (parent firstGateRay 1485540) = true
  apply sparse_of_request first_gate_mem (by decide) (by decide)
  change drops 739300646959 (Nat.size 739300646959) 739300646959 = false
  decide +kernel

/-- Request row 0, parameter 812219948 and source 467838690663. -/
theorem second_gate_sparse : S 116959672666 := by
  apply sparse_of_row_zero _ (by decide) (by decide)
  decide +kernel

theorem all_sparse : S 187346780362 ∧ S 155946230218 ∧ S 116959672666 :=
  ⟨parent_sparse, first_gate_sparse, second_gate_sparse⟩

#print axioms all_sparse
end CollatzConjecture.NativeAnchorSparse


namespace CollatzConjecture.NativeAnchorR4

open Function TriplingShortAncestorResidual

private abbrev B : ℕ := 187346780362

private theorem no_lower_ancestor : search B 38 B = false := by
  rw [← TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem old_rejects : TriplingFullHorizonResidual.test4 1301019308 = false := by
  have hf : ResistantTwoBlockNative.forwardCheck B B=false := by decide +kernel
  have hb : TriplingExactWordDecision.bank B B=false := by decide +kernel
  have hclock : TriplingSymmetricResidual.clock B=38 := by decide +kernel
  have hfull : B.log2+1=38 := by decide +kernel
  change (((( (ResistantTwoBlockNative.forwardCheck B B || TriplingExactWordDecision.bank B B) &&
      (ResistantTwoBlockNative.forwardCheck B (9*B-1) || TriplingExactWordDecision.bank B (6*B-1))) ||
      (ResistantTwoBlockNative.forwardCheck B B && shortAncestor B (9*B-1))) ||
      (search B (TriplingSymmetricResidual.clock B) B &&
        search B (TriplingSymmetricResidual.clock B) (9*B-1))) ||
      (search B (B.log2+1) B && search B (B.log2+1) (9*B-1))) = false
  simp only [hf,hb,hclock,hfull,no_lower_ancestor,Bool.false_and,Bool.false_or]

open TriplingForwardBandResidual

set_option maxRecDepth 4096 in
/-- The separate forward-band recognizer also covers this particular witness. -/
theorem band_also_accepts : bandPair 187346780362 = true := by
  change (forwardBand B (B^2) B && forwardBand B (B^2) (9*B-1)) = true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (forwardBand_iff ..).mpr
    obtain ⟨j,_,hj⟩ := (bandSearch_iff B (B^2) shortcutStep 107 B).mp (by decide +kernel)
    exact ⟨j,hj⟩
  · apply (forwardBand_iff ..).mpr
    obtain ⟨j,_,hj⟩ := (bandSearch_iff B (B^2) shortcutStep 216 (9*B-1)).mp (by decide +kernel)
    exact ⟨j,hj⟩

#print axioms band_also_accepts

#print axioms old_rejects
end CollatzConjecture.NativeAnchorR4


namespace CollatzConjecture.NativeTernaryStrictResidual

open OneFamilyTernaryGateReturn NativeTernaryReceipt OneFamilyChainEndToEnd

/-- A positive test directly from the supplied index and the real prices of the two gates. -/
def extra (k : ℕ) : Bool := decide (
    k % 4052555153018976267 = 1682958084786444978 ∨
    (k % 19683 = 12374 ∧
      V (10+144*(10300+16384*(k/19683))) < V (10+144*k) ∧
      V (10+144*(7725+12288*(k/19683))) < V (10+144*k)))

def accepts (k : ℕ) : Bool := TriplingFullHorizonResidual.test4 k || extra k
def Remaining (B : ℕ) : Prop := accepts (B/144) = false

theorem new_receipt {k : ℕ} (h : extra k = true) : Receipted (10+144*k) := by
  unfold extra at h
  rcases of_decide_eq_true h with h49 | ⟨h11, hl, hu⟩
  · have e : k = 1682958084786444978 + 4052555153018976267 * (k/4052555153018976267) := by omega
    simpa only [← e] using cert49_receipted (k/4052555153018976267)
  · refine ⟨k,9,cert11,rfl,?_,?_⟩
    · change run (k%19683,19683) cert11 (gateLo (k%19683,19683)) = some (gateHi (k%19683,19683))
      rw [h11]
      exact cert11_ok
    · intro m hm
      delta cert11 at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact True.intro
      · exact True.intro
      · exact hl
      · exact True.intro
      · exact True.intro
      · exact hu
      · exact True.intro
      · exact True.intro

theorem off_remaining : OneFamilyResidual.StepOn (fun B => ¬ Remaining B) := by
  intro P hp B pos hS outside below
  by_cases old : TriplingFullHorizonResidual.Residual4 B
  · have h4 : TriplingFullHorizonResidual.test4 (B/144) = false := old
    have h : extra (B/144) = true := by
      cases he : extra (B/144) with
      | true => rfl
      | false =>
        exfalso
        apply outside
        simp only [Remaining, accepts, h4, he, Bool.false_or]
    have hB : B = 10+144*(B/144) := TriplingSparsePivotWallet.sparse_index hS
    have hr := new_receipt h
    rw [← hB] at hr
    exact NativeTernaryReceipt.off_residual P hp B pos hS (fun hn => hn hr) below
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pos hS old below

theorem global_iff :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn Remaining :=
  OneFamilyResidual.collatz_iff_stepOn_residual off_remaining

theorem sub_residual {B : ℕ} (h : Remaining B) : TriplingFullHorizonResidual.Residual4 B := by
  change (TriplingFullHorizonResidual.test4 (B/144) || extra (B/144)) = false at h
  exact (Bool.or_eq_false_iff.mp h).1

/-- All actual sparse parents counted in the positive-share result pass this test. -/
theorem class_accepted {c : ℕ} (hc : c % 583567942034732582448 = 242345964209248076842) :
    accepts (c/144) = true := by
  obtain ⟨t,rfl⟩ := (NativeTernaryPositiveShare.class_iff c).mp hc
  apply Bool.or_eq_true_iff.mpr
  right
  unfold extra
  apply decide_eq_true
  left
  omega

/-- The combined executable inherits the gate-free count at the same physical cutoff. -/
theorem combined_sparse_share (X : ℕ) (hX : 2^186 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^191 *
      ((SymmetricShare.sparseUpTo X).filter (fun c => accepts (c/144) = true)).card := by
  apply (NativeTernaryPositiveShare.cert49_sparse_share X hX).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro c hc
  obtain ⟨hI,hS,hm⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hI,hS⟩,class_accepted hm⟩

/-- This earlier residual contains an actual sparse parent cleared by the two-gate test. -/
theorem strict_witness :
    TriplingMersenneSupport.S 187346780362 ∧
    TriplingFullHorizonResidual.Residual4 187346780362 ∧ ¬ Remaining 187346780362 := by
  obtain ⟨hB,h1,h2⟩ := NativeAnchorSparse.all_sparse
  have eB : V 187346780362 = 187346780362 := TriplingOneFamilySparseRequests.rank_at_sparse hB
  have e1 : V 155946230218 = 155946230218 := TriplingOneFamilySparseRequests.rank_at_sparse h1
  have e2 : V 116959672666 = 116959672666 := TriplingOneFamilySparseRequests.rank_at_sparse h2
  refine ⟨hB,NativeAnchorR4.old_rejects,?_⟩
  have paid : extra 1301019308 = true := by
    unfold extra
    apply decide_eq_true
    right
    refine ⟨by decide,?_,?_⟩
    · change V 155946230218 < V 187346780362
      rw [e1,eB]
      decide
    · change V 116959672666 < V 187346780362
      rw [e2,eB]
      decide
  change ¬ (TriplingFullHorizonResidual.test4 1301019308 || extra 1301019308) = false
  rw [paid, Bool.or_true]
  decide

#print axioms combined_sparse_share
#print axioms global_iff
#print axioms class_accepted
#print axioms strict_witness
end CollatzConjecture.NativeTernaryStrictResidual
