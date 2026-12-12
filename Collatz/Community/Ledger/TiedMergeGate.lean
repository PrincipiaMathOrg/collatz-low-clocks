import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Merge gates: the tied upper arm of a sparse parent is paid through a smaller sparse parent

At a parent `B` of `S` with request 0 live (the source `4 B - 1` survives its `Nat.size` window) the
forward orbit of `9 B - 1` stays at or above `4 B - 1` through the whole forward window, so the upper
forward test of `TriplingFullHorizonResidual.Residual4` fails. This file pays such parents by a
different exit: if the forward orbit of `9 B - 1` meets the forward orbit of `9 c - 1` for a smaller
member `c` of `S`, the sparse Below at `B` gives `P (9 B - 1) ↔ P c` (`upper_to_lower`), and the
comparison at `B` follows from the two LOWER arms (`q_of_gate`). `mergeGate_stepOn` is Step on that
class and `collatz_iff_stepOn_residual5` removes it from `Residual4`.

Nothing here proves the class non-empty or gives its share of `S`; computed data are in the findings
note of worker wtie (10 Dec 2026). No clock is bounded in `MergeGate`. -/

namespace CollatzConjecture.TiedMergeGate

/-- Shortcut invariance along a forward orbit. -/
theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; exact Iff.rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

/-- A merge gate at the parent `B`: a smaller member `c` of `S` whose upper endpoint `9 c - 1` has a
forward orbit meeting the forward orbit of `9 B - 1`, such that the lower arms of `B` and of `c` both
reach a value `x` with `196609 x ≤ B`. No clock is bounded. -/
def MergeGate (B : ℕ) : Prop :=
  ∃ c j j' i a : ℕ, TriplingMersenneSupport.S c ∧ c < B ∧
    shortcutStep^[j] (9 * B - 1) = shortcutStep^[j'] (9 * c - 1) ∧
    0 < shortcutStep^[i] c ∧ 196609 * shortcutStep^[i] c ≤ B ∧
    0 < shortcutStep^[a] B ∧ 196609 * shortcutStep^[a] B ≤ B

/-- The upper arm of a sparse parent is transferred to the LOWER arm of a smaller sparse parent by one
comparison of the sparse Below. Only the merge of the two upper orbits is used; no forward value of
`9 B - 1` has to come down. -/
theorem upper_to_lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B c j j' : ℕ}
    (hB : TriplingMersenneSupport.S B) (hc : TriplingMersenneSupport.S c) (lt : c < B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (merge : shortcutStep^[j] (9 * B - 1) = shortcutStep^[j'] (9 * c - 1)) :
    P (9 * B - 1) ↔ P c := by
  have up : P (9 * B - 1) ↔ P (9 * c - 1) := by
    refine (iter_label hp j (9 * B - 1)).trans ?_
    rw [merge]
    exact (iter_label hp j' (9 * c - 1)).symm
  exact up.trans (OneFamilyStepBridge.q_of_sparse_below hB hc lt below).symm

/-- The comparison at `B` from a merge gate and the two lower arms. -/
theorem q_of_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B c j j' i a : ℕ}
    (hB : TriplingMersenneSupport.S B) (hc : TriplingMersenneSupport.S c) (lt : c < B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (merge : shortcutStep^[j] (9 * B - 1) = shortcutStep^[j'] (9 * c - 1))
    (pc : 0 < shortcutStep^[i] c) (lc : 196609 * shortcutStep^[i] c ≤ B)
    (pb : 0 < shortcutStep^[a] B) (lb : 196609 * shortcutStep^[a] B ≤ B) :
    TriplingOneFamilySparseRequests.Q P B := by
  have lowc : P c ↔ P 1 :=
    (iter_label hp i c).trans (OneFamilyStepBridge.labels_of_sparse_below hp hB below pc lc)
  have lowB : P B ↔ P 1 :=
    (iter_label hp a B).trans (OneFamilyStepBridge.labels_of_sparse_below hp hB below pb lb)
  have up : P (9 * B - 1) ↔ P c := upper_to_lower hp hB hc lt below merge
  exact lowB.trans (lowc.symm.trans up.symm)

/-- Step on the members of `S` that have a merge gate, from the sparse Below alone. -/
theorem mergeGate_stepOn : OneFamilyResidual.StepOn MergeGate := by
  intro P hp B _ hS hG below
  obtain ⟨c, j, j', i, a, hc, lt, merge, pc, lc, pb, lb⟩ := hG
  exact q_of_gate hp hS hc lt below merge pc lc pb lb

/-- What is left of `Residual4` once the parents with a merge gate are removed. -/
def Residual5 (B : ℕ) : Prop := TriplingFullHorizonResidual.Residual4 B ∧ ¬ MergeGate B

theorem off_residual5 : OneFamilyResidual.StepOn (fun c => ¬ Residual5 c) := by
  intro P hp B pB hS hoff below
  by_cases h4 : TriplingFullHorizonResidual.Residual4 B
  · have hG : MergeGate B := by
      by_contra hn
      exact hoff ⟨h4, hn⟩
    exact mergeGate_stepOn P hp B pB hS hG below
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pB hS h4 below

/-- The conjecture is equivalent to Step on `Residual4` minus the parents with a merge gate. -/
theorem collatz_iff_stepOn_residual5 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual5 :=
  OneFamilyResidual.collatz_iff_stepOn_residual off_residual5

#print axioms upper_to_lower
#print axioms q_of_gate
#print axioms mergeGate_stepOn
#print axioms collatz_iff_stepOn_residual5
end CollatzConjecture.TiedMergeGate
