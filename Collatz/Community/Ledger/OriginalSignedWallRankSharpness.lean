import Collatz.Community.Ledger.OriginalSignedWallIterationRankCallback
import Collatz.Community.Ledger.OriginalSignedWallStationaryDomain

/-! # A genuine rank reversal on the two sides of the full-tariff boundary

An interior endpoint after at least two stationary edges loses the sparse
tariff. Thus the numerical boundary is also sharp for the actual original
rank on cofinally many genuine inputs.
-/
namespace CollatzConjecture.OriginalSignedWallIterationTariff

open OriginalSignedWallIteration (Run Edge ExactChain)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)

private theorem cut {i j x z : ℕ} (run : Run (i+j) x z) :
    ∃ y, Run i x y ∧ Run j y z := by
  induction i generalizing x with
  | zero => exact ⟨x,.zero x,by simpa only [Nat.zero_add] using run⟩
  | succ i ih =>
    have nonempty : Run ((i+j)+1) x z := by simpa only [Nat.succ_add] using run
    cases nonempty with
    | succ first rest =>
      obtain ⟨y,head,tail⟩:=ih rest
      exact ⟨y,.succ first head,tail⟩

/-- Any stationary interior node after two or more stationary steps is
outside the whole original sparse table. -/
theorem interior_nonsparse {i x y z : ℕ} (head : Run (i+2) x y) (leave : Edge y z) : ¬S y := by
  obtain ⟨_,_,two⟩:=cut (i:=i) (j:=2) head
  cases two with
  | succ first rest =>
    cases rest with
    | succ enter finish =>
      cases finish
      exact OriginalSignedWallStationaryDomain.middle
        (dvd_trans (pow_dvd_pow 2 (by decide : 14≤16)) first.bounds.2.2.2.2.1) enter leave

/-- The actual rank at every such interior node has the sharp threshold
at the original sparse starting parent. -/
theorem interior_rank {i x y z : ℕ} (head : Run (i+2) x y) (leave : Edge y z) (start : S x) :
    (V y<V x ↔ 531 ≤ i+2) ∧ (i+2≤530 → V x<V y) := by
  have stopped:=interior_nonsparse head leave
  have rule:=sparse_price_iff head (by omega) start
  refine ⟨by simpa only [stopped,false_or] using rule,?_⟩
  intro early
  have small : y<x := head.strict
  have last : V y=tariff*y := by
    unfold V TriplingOneFamilySparseRequests.rank
    exact ite_eq_right stopped
  rw [last,show V x=x from TriplingOneFamilySparseRequests.rank_at_sparse start]
  exact early_full_cost head early (by omega)

/-- The endpoint after 530 repetitions is already paid against the first
source B while its actual rank still exceeds that of C. The next edge
drops strictly below C, even if its target takes the full price. -/
structure Boundary (b c y z : ℕ) : Prop where
  initialRun : Run 530 c y
  successor : Edge y z
  admitted : y%9=1
  nonsparse : ¬S y
  ranks : V z<V c ∧ V c<V y ∧ V y<V b

theorem boundary {d w b c z : ℕ} (path : ExactChain d 531 w b c z) :
    ∃ y, Boundary b c y z := by
  obtain ⟨y,initialRun,tail⟩:=cut (i:=530) (j:=1) path.run
  have edge : Edge y z := by
    cases tail with
    | succ step rest => cases rest;exact step
  have stopped:=interior_nonsparse (i:=528) initialRun edge
  have expensive:=(interior_rank (i:=528) initialRun edge path.first.child_sparse).2 le_rfl
  have toParent : tariff*y<b := (first_threshold path.first.same_pair.equation initialRun
    path.first.same_pair.positive).mpr le_rfl
  have last : V y=tariff*y := by
    unfold V TriplingOneFamilySparseRequests.rank
    exact ite_eq_right stopped
  have parent : V b=b := TriplingOneFamilySparseRequests.rank_at_sparse path.first.parent_sparse
  exact ⟨y,initialRun,edge,edge.bounds.2.2.1,stopped,paid path.run le_rfl,expensive,
    by simpa only [last,parent] using toParent⟩

/-- Every sufficiently deep binary grade has arbitrarily large genuine
parents witnessing strict failure at 530 and strict success at 531. -/
theorem cofinal_boundary (d N : ℕ) (deep : 244≤d) :
    ∃ w>N, Odd w ∧ ∃ b c y z, ExactChain d 531 w b c z ∧ Boundary b c y z := by
  obtain ⟨w,large,odd,b,c,z,path⟩:=OriginalSignedWallIteration.cofinal_exact d 531 N deep
  obtain ⟨y,sharp⟩:=boundary path
  exact ⟨w,large,odd,b,c,y,z,path,sharp⟩

#print axioms interior_rank
#print axioms cofinal_boundary
end CollatzConjecture.OriginalSignedWallIterationTariff
