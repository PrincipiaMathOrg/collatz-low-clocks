import Collatz.Community.Ledger.OneFamilySparseAffordableWindow
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySparseCharge85Guard

open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

abbrev B : ℕ := 24742644441643970121270106

private def req0 : TriplingOneFamilySparseRequests.RequestRay := ⟨615,576,154,144⟩

theorem retained : S B := by
  have mem : req0 ∈ paperRequests :=
    List.mem_of_getElem? (show paperRequests[0]? = some req0 from rfl)
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests
    (TriplingOneFamilySparseRequests.parent req0 171823919733638681397708) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request mem (by decide) (by decide)
  decide +kernel

private def factor {test : ℕ → Bool}
    (_ : (∃ j≤85, ∃ y≤B/196609, shortcutStep^[j] y=9*B-1) →
      (List.range 86).any test=true) := test

private abbrev eligible := factor (OneFamilySparseAffordableWindow.scan_of_hit
    (A:=B/196609) (U:=9*B-1) (H:=85) (by decide))

private theorem reject : (List.range 86).any eligible=false := by decide +kernel

private theorem reverse : TriplingShortAncestorResidual.search B 85 (9*B-1)=false := by
  cases h : TriplingShortAncestorResidual.search B 85 (9*B-1) with
  | false => rfl
  | true =>
    obtain ⟨y,j,_,fee,tm,reach⟩ := (TriplingShortAncestorResidual.search_iff _ _ _).mp h
    have yh : y≤B/196609 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm] using fee)
    have hh : (List.range 86).any eligible=true := OneFamilySparseAffordableWindow.scan_of_hit
      (A:=B/196609) (U:=9*B-1) (H:=85) (by decide) ⟨j,tm,y,yh,reach⟩
    exact Bool.noConfusion (hh.symm.trans reject)

private theorem fmiss : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false := by decide +kernel
private theorem bmiss : TriplingExactWordDecision.bank B (6*B-1)=false := by decide +kernel

theorem fourth : Residual4 B := by
  have addr : 10+144*(B/144)=B := by decide
  have full : B.log2+1=85 := by decide
  have short : TriplingSymmetricResidual.clock B=85 := by decide
  have other : TriplingShortAncestorResidual.shortAncestor B (9*B-1)=false := by
    rw [←TriplingShortAncestorResidual.reverse_search_eq,full,reverse]
  unfold Residual4 TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  simp only [addr,full,short,reverse,fmiss,bmiss,other,Bool.or_false,Bool.and_false]

#print axioms retained
#print axioms fourth
end CollatzConjecture.OneFamilySparseCharge85Guard
