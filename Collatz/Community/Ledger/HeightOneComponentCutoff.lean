import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.Row314SharperInterval
import Collatz.Community.Ledger.OriginalSparseComponentSeparation

namespace CollatzConjecture.HeightOneComponentCutoff

open Function
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Every positive ordinary component contains a member of the given initial interval. -/
def Representatives (M : ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → ∃ y : ℕ, 0 < y ∧ y ≤ M ∧
    ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => exact Iff.rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (ih (shortcutStep x))

theorem label {M : ℕ} (rep : Representatives M) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (small : ∀ y, 0 < y → y ≤ M → (P y ↔ P 1)) {x : ℕ} (xp : 0 < x) :
    P x ↔ P 1 := by
  obtain ⟨y,yp,ym,i,j,meet⟩ := rep x xp
  have left := along inv i x
  rw [meet] at left
  exact (left.trans (along inv j y).symm).trans (small y yp ym)

/-- Keep only earlier sparse edges, in numerical order, at the original predicate quantifier. -/
theorem sparse_graph {b : ℕ} (hit : TriplingMersenneSupport.S b) :
    OriginalSparseFirstFailure.Callback b ↔
    Relation.EqvGen (TriplingReceiverUnionGraph.Edge id b TriplingMersenneSupport.S) b (9*b-1) := by
  rw [← TriplingReceiverUnionGraph.uniform_iff_connected]
  constructor
  · intro cb P inv prior
    apply cb P inv
    apply OriginalSparseComponentSeparation.below_of_earlier_labels inv hit
    intro c cp sc lt
    exact prior c sc cp (OneFamilyChainEndToEnd.S_mod_nine sc) lt
  · intro useGraph P inv below
    apply useGraph P inv
    intro c sc cp residue lt
    have rankB : OneFamilyChainEndToEnd.V b = b := TriplingOneFamilySparseRequests.rank_at_sparse hit
    have rankC : OneFamilyChainEndToEnd.V c = c := TriplingOneFamilySparseRequests.rank_at_sparse sc
    apply below c cp residue
    rw [rankC,rankB]
    exact lt

theorem sparse_cutoff {M : ℕ} (rep : Representatives M) :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ b < 196609*M) := by
  constructor
  · intro all P inv b bp hit guard below
    exact all P inv b bp hit guard.1 below
  · intro finite P inv b bp hit guard below
    by_cases h : b < 196609*M
    · exact finite P inv b bp hit ⟨guard,h⟩ below
    have rankEq : OneFamilyChainEndToEnd.V b = b :=
      TriplingOneFamilySparseRequests.rank_at_sparse hit
    have small (y : ℕ) (yp : 0 < y) (ym : y ≤ M) : P y ↔ P 1 := by
      apply TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
        OneFamilyPaperRequestBounds.paper_ray_bounds inv below yp
      change 196609*y ≤ OneFamilyChainEndToEnd.V b
      exact (Nat.mul_le_mul_left 196609 ym).trans ((Nat.le_of_not_gt h).trans_eq rankEq.symm)
    exact (label rep inv small bp).trans (label rep inv small (x:=9*b-1) (by omega)).symm

open Row314CrossedFloorBatchCriterion in
theorem guarded_cutoff {M : ℕ} (rep : Representatives M) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ h : ℕ, Row314CommonRank.Guard h → Callback h →
      ¬ Row314PaidCrossed.PaidCrossed weight h → ¬ Row314BatchSeedCriterion.Covered h →
      weight (Row314CommonRank.parent h) < Row314SharperInterval.A*(196609*M) →
      Row314CommonRank.Below weight P (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q P (Row314CommonRank.parent h) := by
  constructor
  · intro all h guard cb cross covered _ below
    exact all h guard cb cross covered below
  · intro finite h guard cb cross covered below
    by_cases low : weight (Row314CommonRank.parent h) < Row314SharperInterval.A*(196609*M)
    · exact finite h guard cb cross covered low below
    have small := Row314SharperInterval.interval Row314SharperInterval.old inv (Nat.le_of_not_gt low) below
    have bp : 0 < Row314CommonRank.parent h := Nat.add_pos_left (by decide) _
    exact (label rep inv small bp).trans
      (label rep inv small (x:=9*Row314CommonRank.parent h-1) (by omega)).symm

/-- A finite list of initial Sparse comparisons determines constancy of each invariant label. -/
def DeterminedThrough (N : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ b, 0 < b → TriplingMersenneSupport.S b → b ≤ N → ThreeLowPairRank.Q P b) →
    ∀ x, 0 < x → (P x ↔ P 1)

theorem determined_of_representatives {M : ℕ} (rep : Representatives M) :
    DeterminedThrough (196609*M-1) := by
  intro P inv prior x xp
  apply label rep inv _ xp
  intro y yp ym
  apply OriginalSparseFirstFailure.paid_of_earlier (B:=196609*M) inv _ yp
    (Nat.mul_le_mul_left 196609 ym)
  intro c cp sc lt
  exact prior c cp sc (by omega)

theorem representatives_of_determined {N : ℕ} (det : DeterminedThrough N) :
    Representatives (max 1 (4*N-1)) := by
  classical
  intro x xp
  by_contra miss
  let P := OneFamilyComponentMinimum.Joined x
  have inv : ∀ y, P y ↔ P (shortcutStep y) := OneFamilyComponentMinimum.joined_step x
  have excludes (y : ℕ) (yp : 0 < y) (ym : y ≤ max 1 (4*N-1)) : ¬P y :=
    fun hit => miss ⟨y,yp,ym,hit⟩
  have prior (b : ℕ) (bp : 0 < b) (_ : TriplingMersenneSupport.S b) (bn : b ≤ N) :
      ThreeLowPairRank.Q P b := by
    have lo := excludes b bp (by omega)
    have hi := excludes (4*b-1) (by omega) (by omega)
    have upper := OneFamilyComponentMinimum.label_iterate inv 2 (4*b-1)
    rw [StepFailsAtComponentMin.two_steps b bp] at upper
    exact ⟨fun h => (lo h).elim, fun h => (hi (upper.mpr h)).elim⟩
  have atOne := (det P inv prior x xp).mp (show P x from ⟨0,0,rfl⟩)
  exact excludes 1 (by decide) (Nat.le_max_left ..) atOne

theorem finite_determination_iff :
    (∃ N, DeterminedThrough N) ↔ ∃ M, Representatives M :=
  ⟨fun ⟨_,h⟩ => ⟨_,representatives_of_determined h⟩,
   fun ⟨_,h⟩ => ⟨_,determined_of_representatives h⟩⟩

#print axioms finite_determination_iff
#print axioms sparse_graph
#print axioms sparse_cutoff
#print axioms guarded_cutoff

end CollatzConjecture.HeightOneComponentCutoff
