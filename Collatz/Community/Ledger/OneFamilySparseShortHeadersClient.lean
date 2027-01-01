import Collatz.Community.Ledger.OneFamilySparseShortHeaders
import Collatz.Community.Ledger.OneFamilySparseAffordableWindow

namespace CollatzConjecture.OneFamilySparseShortHeadersClient

open OneFamilySparseShortHeaders (buyer44 buyer46)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

theorem reduced_step : OneFamilyResidual.StepOn Residual4 ↔ OneFamilyResidual.StepOn (fun c =>
    Residual4 c ∧ (∀ t, c≠buyer44 t) ∧ (∀ t, c≠buyer46 t)) :=
  OneFamilySparseShortHeaders.residual_iff

private def req0 : TriplingOneFamilySparseRequests.RequestRay := ⟨615,576,154,144⟩

private theorem req0_mem : req0 ∈ paperRequests :=
  List.mem_of_getElem? (show paperRequests[0]? = some req0 from rfl)

theorem support44 : S (buyer44 612) := by
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests
    (TriplingOneFamilySparseRequests.parent req0 603432717753294090669900) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request req0_mem (by decide) (by decide)
  decide +kernel

theorem support46 : S (buyer46 265) := by
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests
    (TriplingOneFamilySparseRequests.parent req0 2355704882701710181829229) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request req0_mem (by decide) (by decide)
  decide +kernel

private theorem inconsistent {f : Bool} (yes : f=true) (no : f=false) : False := by
  simp_all

private theorem obstruction {B H : ℕ} (addr : 10+144*(B/144)=B) (full : B.log2+1=H)
    (short : TriplingSymmetricResidual.clock B=H)
    (no : TriplingShortAncestorResidual.search B H (9*B-1)=false)
    (fwd : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false)
    (bank : TriplingExactWordDecision.bank B (6*B-1)=false) : Residual4 B := by
  change TriplingFullHorizonResidual.test4 (B/144)=false
  have other : TriplingShortAncestorResidual.shortAncestor B (9*B-1)=false := by
    rw [←TriplingShortAncestorResidual.reverse_search_eq,full,no]
  unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  simp only [addr,full,short,no,fwd,bank,other,Bool.or_false,Bool.and_false]

private abbrev C44 : ℕ := 86894311356474349056465754
private abbrev C46 : ℕ := 339221503109046266183409130

private theorem no44 : TriplingShortAncestorResidual.search C44 87 (9*C44-1)=false := by
  cases h : TriplingShortAncestorResidual.search C44 87 (9*C44-1) with
  | false => rfl
  | true =>
    obtain ⟨y,j,_,pay,jH,reach⟩ := (TriplingShortAncestorResidual.search_iff ..).mp h
    have lt : C44/196609 < 9*C44-1 := by decide
    have test := OneFamilySparseAffordableWindow.scan_of_hit lt ⟨j,jH,y,
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using pay),reach⟩
    exact (inconsistent test (by decide +kernel)).elim

private theorem no46 : TriplingShortAncestorResidual.search C46 89 (9*C46-1)=false := by
  cases h : TriplingShortAncestorResidual.search C46 89 (9*C46-1) with
  | false => rfl
  | true =>
    obtain ⟨y,j,_,pay,jH,reach⟩ := (TriplingShortAncestorResidual.search_iff ..).mp h
    have lt : C46/196609 < 9*C46-1 := by decide
    have test := OneFamilySparseAffordableWindow.scan_of_hit lt ⟨j,jH,y,
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using pay),reach⟩
    exact (inconsistent test (by decide +kernel)).elim

theorem residual44 : Residual4 (buyer44 612) := by
  change Residual4 C44
  exact obstruction (by decide) (by decide) (by decide) no44 (by decide +kernel) (by decide +kernel)

theorem residual46 : Residual4 (buyer46 265) := by
  change Residual4 C46
  exact obstruction (by decide) (by decide) (by decide) no46 (by decide +kernel) (by decide +kernel)

theorem original_samples :
    (S (buyer44 612) ∧ Residual4 (buyer44 612)) ∧ (S (buyer46 265) ∧ Residual4 (buyer46 265)) :=
  ⟨⟨support44,residual44⟩,support46,residual46⟩

#print axioms OneFamilySparseShortHeaders.parent_contact
#print axioms reduced_step
#print axioms original_samples
end CollatzConjecture.OneFamilySparseShortHeadersClient
