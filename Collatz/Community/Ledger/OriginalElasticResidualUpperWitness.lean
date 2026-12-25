import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingFullHorizonPaperPruning
import Collatz.Community.Ledger.TriplingSparseRowZero

/-! Exact full-horizon residual verification for the branch-two inherited
source example. The reverse test uses the original inclusive clock and
wallet, with a speed bound to discard branches that cannot afford a source. -/

namespace CollatzConjecture.OriginalElasticResidualUpperWitness

open Function
open TriplingShortAncestorResidual (search search_iff reverse_search_eq)
open TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open private lookup_from_reader from Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem shortcut_growth (x : ℕ) :
    2 * (shortcutStep x + 1) ≤ 3 * (x + 1) := by
  unfold shortcutStep
  split <;> omega

private theorem iterate_growth (j x : ℕ) :
    2^j * (shortcutStep^[j] x + 1) ≤ 3^j * (x + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [iterate_succ_apply', pow_succ, pow_succ]
      calc
        _ = 2^j * (2 * (shortcutStep (shortcutStep^[j] x) + 1)) := by ring
        _ ≤ 2^j * (3 * (shortcutStep^[j] x + 1)) :=
          Nat.mul_le_mul_left _ (shortcut_growth _)
        _ = 3 * (2^j * (shortcutStep^[j] x + 1)) := by ring
        _ ≤ 3 * (3^j * (x + 1)) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

private theorem search_unaffordable {B f x : ℕ}
    (large : 3^f * (B / 196609 + 1) < 2^f * (x + 1)) :
    search B f x = false := by
  cases answer : search B f x
  · rfl
  · obtain ⟨y, j, _, wallet, clock, hit⟩ := (search_iff ..).mp answer
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le clock
    have yBound : y + 1 ≤ B / 196609 + 1 := by omega
    have advanceBound := iterate_growth j y
    rw [hit] at advanceBound
    have extension : 2^r ≤ 3^r := Nat.pow_le_pow_left (by decide) _
    have impossible : 2^f * (x + 1) ≤ 3^f * (B / 196609 + 1) := by
      rw [hr, pow_add, pow_add]
      calc
        _ = 2^r * (2^j * (x + 1)) := by ring
        _ ≤ 2^r * (3^j * (y + 1)) := Nat.mul_le_mul_left _ advanceBound
        _ ≤ 3^r * (3^j * (y + 1)) := Nat.mul_le_mul_right _ extension
        _ ≤ 3^r * (3^j * (B / 196609 + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ yBound)
        _ = _ := by ring
    exact (not_lt_of_ge impossible large).elim

private def prunedSearch (B : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0 < x ∧ 196609 * x ≤ B)
  | f+1, x =>
      if 3^(f+1) * (B / 196609 + 1) < 2^(f+1) * (x + 1) then false
      else decide (0 < x ∧ 196609 * x ≤ B) || prunedSearch B f (2*x) ||
        (decide (x%3 = 2) && prunedSearch B f ((2*x-1)/3))

private theorem prunedSearch_eq (B f x : ℕ) : prunedSearch B f x = search B f x := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
      rw [prunedSearch]
      split
      · exact (search_unaffordable ‹_›).symm
      · rw [search, ih, ih]
        rfl

abbrev parentValue : ℕ := 955937091630250
abbrev helperValue : ℕ := 220782858577786

theorem upper_full_horizon_fails :
    search parentValue (parentValue.log2+1) (9*parentValue-1) = false := by
  rw [← prunedSearch_eq]
  decide +kernel

theorem parent_residual : TriplingFullHorizonResidual.Residual4 parentValue := by
  have forwardLower : ResistantTwoBlockNative.forwardCheck parentValue parentValue = false := by
    decide +kernel
  have forwardUpper : ResistantTwoBlockNative.forwardCheck parentValue (9*parentValue-1) = false := by
    decide +kernel
  have upperBank : TriplingExactWordDecision.bank parentValue (6*parentValue-1) = false := by
    decide +kernel
  have upperClock : TriplingSymmetricResidual.clock parentValue = parentValue.log2+1 := by
    decide +kernel
  have parentForm : 10+144*(parentValue/144) = parentValue := by decide
  unfold TriplingFullHorizonResidual.Residual4 TriplingFullHorizonResidual.test4
    TriplingSymmetricResidual.test TriplingShortAncestorResidual.extended
    TriplingExactWordDecision.improved TriplingSymmetricResidual.pairSearch
    TriplingFullHorizonResidual.fullPair
  simp only [parentForm, upperClock, forwardLower, forwardUpper, upperBank,
    ← reverse_search_eq, upper_full_horizon_fails, Bool.or_false, Bool.and_false, Bool.false_or]

theorem clock_matches :
    shortcutStep^[28] helperValue = 9*parentValue-1 ∧
      shortcutStep^[38] (9*helperValue-1) = shortcutStep^[10] parentValue := by
  decide +kernel

def helperRow : RequestRay := ⟨232687, 165888, 1861498, 1327104⟩

set_option maxRecDepth 120000 in
theorem helper_row : TriplingMersenneSupport.paperRequests[275]? = some helperRow := by
  unfold TriplingMersenneSupport.paperRequests
  rw [show 275 = 2+273 by decide, lookup_from_reader]
  · rfl
  · intro k n bits
    induction k generalizing n bits with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

theorem helper_sparse : S helperValue := by
  rw [show helperValue = parent helperRow 166364397 by decide]
  apply sparse_of_request (List.mem_of_getElem? helper_row)
  · decide
  · decide
  · decide +kernel

theorem parent_sparse : S parentValue := by
  apply TriplingMersenneSupport.sparse_of_row_zero <;> decide +kernel

theorem original_purchase {P : ℕ → Prop} (invariant : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : TriplingAgreementBelowWith V P parentValue) : Q P parentValue := by
  have cheaper : V helperValue < V parentValue := by
    change rank Nat.size TriplingMersenneSupport.paperRequests 196609 helperValue <
      rank Nat.size TriplingMersenneSupport.paperRequests 196609 parentValue
    rw [rank_at_sparse helper_sparse, rank_at_sparse parent_sparse]
    decide
  have gate := earlier helperValue (by decide) (by decide) cheaper
  have lower := TriplingR3NativeAdapter.labels invariant 28 helperValue
  have upper := TriplingR3NativeAdapter.labels invariant 38 (9*helperValue-1)
  rw [clock_matches.1] at lower
  rw [clock_matches.2] at upper
  exact ((TriplingR3NativeAdapter.labels invariant 10 parentValue).trans upper.symm).trans
    (gate.symm.trans lower)

#print axioms upper_full_horizon_fails
#print axioms parent_residual
#print axioms clock_matches
#print axioms helper_row
#print axioms helper_sparse
#print axioms parent_sparse
#print axioms original_purchase

end CollatzConjecture.OriginalElasticResidualUpperWitness
