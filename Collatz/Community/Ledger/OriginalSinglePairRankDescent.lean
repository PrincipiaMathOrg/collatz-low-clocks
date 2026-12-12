import Collatz.Community.Ledger.OriginalSinglePairReduction
import Collatz.Community.Ledger.SparsePrefixOrbitAgreement
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-!
# One-child ordinary reductions at the original sparse rank

Only the final child's rank matters when a chain of ordinary returns is used
against the original callback. At a first failed parent, every smaller
admitted child representing its two ordinary components must be nonsparse
and cost strictly more than the original parent. The two explicit returns
therefore stop after at most four steps at such a failure.
-/
namespace CollatzConjecture.OriginalSinglePairRankDescent

open OriginalSinglePairReduction (Coupled upper)
open OriginalParentReturnChains (Run branch gain Stopped)
open OriginalParentReturnWords (Meet)
open OneFamilyChainEndToEnd (V S_mod_nine)
open TriplingMersenneSupport (S)
open SparsePrefixOrbitAgreement (Callback FirstFailure)

def Paid (B C : ℕ) := 0<C ∧ C%9=1 ∧ V C<V B

def Simple (B : ℕ) : Prop :=
  Meet B (upper B) ∨ ∃ C, Paid B C ∧ Coupled B C

def Unresolved (B : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 B ∧ ¬Simple B

/-- A single child's agreement is sufficient for every invariant label
precisely in the two cases of the ordinary one-child theorem. -/
theorem callback_of_simple {B : ℕ} (h : Simple B) : Callback B := by
  intro P hp below
  rcases h with m|⟨C,⟨pos,phase,cheap⟩,link⟩
  · exact TriplingUnpaidSparseResidual.meet_sound hp m
  · exact (link.agreement hp).mpr (below C pos phase cheap)

theorem unresolved_iff_collatz :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn Unresolved := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp B pos sparse outside below
  by_cases r4 : TriplingFullHorizonResidual.Residual4 B
  · have h : Simple B := by by_contra no;exact outside ⟨r4,no⟩
    exact callback_of_simple h P hp below
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pos sparse r4 below

theorem first_unresolved {B : ℕ} (h : FirstFailure TriplingUnpaidSparseResidual.Meet B) :
    Unresolved B := by
  have failed := ((SparsePrefixOrbitAgreement.first_failure_iff B).mpr h).2.2.2
  refine ⟨?_,fun s => failed (callback_of_simple s)⟩
  by_contra missed
  exact failed (fun P hp below => TriplingFullHorizonResidual.outside_r4_step P hp B h.1 h.2.1 missed below)

theorem price {B C : ℕ} (sB : S B) (smaller : C<B) (paid : S C ∨ 9*196609*C≤B) :
    V C<V B := by
  have rb : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse sB
  rw [rb]
  by_cases sC : S C
  · simpa only [show V C=C from TriplingOneFamilySparseRequests.rank_at_sparse sC] using smaller
  · have rc : V C=9*196609*C := by
      unfold V TriplingOneFamilySparseRequests.rank
      exact ite_eq_right sC
    rw [rc]
    have cap := paid.resolve_left sC
    have phase := S_mod_nine sB
    omega

theorem callback_of_run {w ws B C} (h : Run (w::ws) B C) (sB : S B)
    (paid : S C ∨ 9*196609*C≤B) : Callback B := by
  obtain ⟨pos,phase,lt⟩ := h.terminal
  exact callback_of_simple (.inr ⟨C,⟨pos,phase,price sB lt paid⟩,OriginalSinglePairReduction.run_coupled h⟩)

/-- This obstruction applies to every possible single-child proof using
ordinary label invariance, including four unrelated orbit-meeting clocks. -/
theorem first_child_obstruction {B C : ℕ} (h : FirstFailure TriplingUnpaidSparseResidual.Meet B)
    (pos : 0<C) (phase : C%9=1) (lt : C<B) (link : Coupled B C) :
    ¬Meet C (upper C) ∧ ¬S C ∧ B<9*196609*C := by
  have no := (first_unresolved h).2
  have tooCostly : ¬(S C ∨ 9*196609*C≤B) :=
    fun p => no (.inr ⟨C,⟨pos,phase,price h.2.1 lt p⟩,link⟩)
  exact ⟨fun m => h.2.2.2 (link.meeting.mpr m),
    fun s => tooCostly (.inl s),by by_contra! cheap;exact tooCostly (.inr cheap)⟩

theorem first_run_short {B C : ℕ} {bs : List Bool}
    (h : FirstFailure TriplingUnpaidSparseResidual.Meet B) (run : Run (bs.map branch) B C) :
    bs.length≤4 := by
  by_contra! long
  have contract := run.contraction
  have enough := (Nat.mul_le_mul_right C (OriginalParentReturnChains.sufficient_gain bs long).le).trans contract
  cases bs with
  | nil => simp at long
  | cons b bs =>
    exact ((SparsePrefixOrbitAgreement.first_failure_iff B).mpr h).2.2.2
      (callback_of_run run h.2.1 (.inr enough))

/-- At a hypothetical first failure, the unique maximal sequence of the two
certified ordinary returns leaves another failed pair within four returns.
The terminal pair either is the starting pair or violates the sparse tariff. -/
theorem stopped_failure {B : ℕ} (h : FirstFailure TriplingUnpaidSparseResidual.Meet B) :
    ∃ (bs : List Bool) (C : ℕ), Run (bs.map branch) B C ∧ bs.length≤4 ∧ Stopped C ∧
      ¬Meet C (upper C) ∧ (C=B ∨ (C<B ∧ ¬S C ∧ B<9*196609*C)) := by
  obtain ⟨bs,C,run,stop⟩ := OriginalParentReturnChains.normal_form B
  refine ⟨bs,C,run,first_run_short h run,stop,fun m => h.2.2.2 (run.meeting.mpr m),?_⟩
  cases bs with
  | nil => cases run;exact Or.inl rfl
  | cons b bs =>
    have ends := run.terminal
    have block := first_child_obstruction h ends.1 ends.2.1 ends.2.2 (OriginalSinglePairReduction.run_coupled run)
    exact Or.inr ⟨ends.2.2,block.2⟩

#print axioms unresolved_iff_collatz
#print axioms first_child_obstruction
#print axioms stopped_failure
end CollatzConjecture.OriginalSinglePairRankDescent
