import Collatz.Community.Ledger.OneFamilySparseReleasedSuffix
import Collatz.Community.Ledger.OneFamilySparseAffordableWindow

namespace CollatzConjecture.OneFamilySparseReleasedSuffixClient
open OneFamilySparseReleasedSuffix (buyer)
open OneFamilyResidual (StepOn)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

theorem reduced_step :
    StepOn Residual4 ↔ StepOn (fun c => Residual4 c ∧ ∀ t, c ≠ buyer t) :=
  OneFamilySparseReleasedSuffix.residual_iff

private def req0 : TriplingOneFamilySparseRequests.RequestRay := ⟨615,576,154,144⟩
theorem sample_support : S (buyer 765) := by
  have mem : req0 ∈ paperRequests :=
    List.mem_of_getElem? (show paperRequests[0]? = some req0 from rfl)
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests
    (TriplingOneFamilySparseRequests.parent req0 83765465371364725999956) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request mem (by decide) (by decide)
  decide +kernel

private abbrev B : ℕ := 12062227013476520543993818
private theorem inconsistent {f : Bool} (yes : f=true) (no : f=false) : False := by
  simp_all

private theorem no_ancestor : TriplingShortAncestorResidual.search B 84 (9*B-1)=false := by
  cases h : TriplingShortAncestorResidual.search B 84 (9*B-1) with
  | false => rfl
  | true =>
    obtain ⟨y,j,_,pay,jH,reach⟩ := (TriplingShortAncestorResidual.search_iff ..).mp h
    have lt : B/196609 < 9*B-1 := by decide
    have test := OneFamilySparseAffordableWindow.scan_of_hit lt ⟨j,jH,y,
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using pay),reach⟩
    exact (inconsistent test (by decide +kernel)).elim

theorem sample_residual : Residual4 (buyer 765) := by
  change TriplingFullHorizonResidual.test4 (B/144)=false
  have addr : 10+144*(B/144)=B := by decide
  have full : B.log2+1=84 := by decide
  have short : TriplingSymmetricResidual.clock B=84 := by decide
  have fwd : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false := by decide +kernel
  have bank : TriplingExactWordDecision.bank B (6*B-1)=false := by decide +kernel
  have other : TriplingShortAncestorResidual.shortAncestor B (9*B-1)=false := by
    rw [←TriplingShortAncestorResidual.reverse_search_eq,full,no_ancestor]
  unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  simp only [addr,full,short,no_ancestor,fwd,bank,other,Bool.or_false,Bool.and_false]

theorem concrete (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (buyer 765)) :
    S (buyer 765) ∧ Residual4 (buyer 765) ∧ (P (buyer 765) ↔ P (9*buyer 765-1)) := by
  obtain ⟨lo,hi⟩ := OneFamilySparseReleasedSuffix.self_wallet inv 765 below
  exact ⟨sample_support,sample_residual,lo.trans hi.symm⟩

#print axioms OneFamilySparseReleasedSuffix.of_sources
#print axioms reduced_step
#print axioms sample_support
#print axioms sample_residual
end CollatzConjecture.OneFamilySparseReleasedSuffixClient
