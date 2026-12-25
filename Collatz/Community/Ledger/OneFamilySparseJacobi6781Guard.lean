import Collatz.Community.Ledger.OneFamilySparsePairTwoPoint
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySparseJacobi6781Guard
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
open TriplingMersenneSupport (S paperRequests chunks initialRequests)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (Q)
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

abbrev B : ℕ := 29295946

private def upperEnvelope : ℕ → ℕ
  | 0 => B/196609
  | j+1 => (3*upperEnvelope j+1)/2

private theorem bounded {y : ℕ} (hy : y ≤ B/196609) (j : ℕ) :
    shortcutStep^[j] y ≤ upperEnvelope j := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [upperEnvelope,shortcutStep]
    split <;> omega

private theorem reverseMiss : TriplingShortAncestorResidual.search B 25 (9*B-1)=false := by
  cases h : TriplingShortAncestorResidual.search B 25 (9*B-1) with
  | false => rfl
  | true =>
    obtain ⟨y,j,_,fee,tm,reach⟩ := (TriplingShortAncestorResidual.search_iff ..).mp h
    have small : y ≤ B/196609 := by change 196609*y ≤ 29295946 at fee; change y ≤ 149; omega
    have all : ∀ i : Fin 26, upperEnvelope i.val < 9*B-1 := by decide +kernel
    have top := bounded small j
    rw [reach] at top
    exact False.elim ((Nat.not_lt_of_ge top) (all ⟨j,by omega⟩))

theorem fourth : Residual4 B := by
  have addr : 10+144*(B/144)=B := by decide
  have full : B.log2+1=25 := by decide
  have short : TriplingSymmetricResidual.clock B=25 := by decide
  have other : TriplingShortAncestorResidual.shortAncestor B (9*B-1)=false := by
    rw [←TriplingShortAncestorResidual.reverse_search_eq,full,reverseMiss]
  have fmiss : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false := by decide +kernel
  have bmiss : TriplingExactWordDecision.bank B (6*B-1)=false := by decide +kernel
  unfold Residual4 TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  simp only [addr,full,short,reverseMiss,fmiss,bmiss,other,Bool.or_false,Bool.and_false]

#print axioms fourth
end CollatzConjecture.OneFamilySparseJacobi6781Guard
