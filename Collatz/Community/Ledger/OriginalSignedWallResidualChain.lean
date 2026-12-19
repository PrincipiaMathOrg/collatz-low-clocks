import Collatz.Community.Ledger.OriginalSignedWallNestedChild
import Collatz.Community.Ledger.OriginalSparseMeetingResidualWitness
import Collatz.Community.Ledger.OriginalSignedWallResidualChecks

/-! # A genuine two-step chain wholly inside the historical fourth residual

This particular input has original binary grade 18. All ordinary paths,
all three inclusive source windows, and all three historical tests are
verified at the indicated natural numbers.
-/
namespace CollatzConjecture.OriginalSignedWallResidualChain

open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (RequestRay parent source drops sparse_of_request rank_at_sparse)
open OneFamilyChainEndToEnd (V)
open OriginalSignedWallJointRank (Step)
open OriginalSignedWallNestedChild (Next)
open private from_chunk from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private residual_of_upper first_succ from Collatz.Community.Ledger.OriginalSparseMeetingResidualWitness
open private row_mem from Collatz.Community.Ledger.OriginalSignedWallChildSurvival
open private step from Collatz.Community.Ledger.OriginalSignedWallJointRank

abbrev B : ℕ := 663456022802914125539376776347642
abbrev C : ℕ := 645716468503018571336972385648634
abbrev D : ℕ := 628451236201783092622474348920826

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

private theorem at_row {b : ℕ} {r : RequestRay} {t : ℕ} (mem : r∈paperRequests)
    (eqn : parent r t=b) (profile : b%144=10) (stride : 0<r.parentStride)
    (live : drops (source r t) (source r t).size (source r t)=false) : S b := by
  rw [←eqn] at profile ⊢
  exact sparse_of_request mem stride profile live

private theorem sparse : S B ∧ S C ∧ S D := by
  let row : RequestRay:=⟨3362815,2985984,26902522,23887872⟩
  have dm : row∈paperRequests := from_chunk 270 27 (by decide +kernel) (by decide +kernel)
  exact ⟨at_row (t:=27773759956638838551185168) (List.mem_of_getElem? SparseReturnClockBarrier.row_at)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel),
    at_row (t:=24027682090095986647281743) row_mem (by decide +kernel) (by decide) (by decide) (by decide +kernel),
    at_row (t:=26308380930782913296859357) dm (by decide +kernel) (by decide) (by decide) (by decide +kernel)⟩

private theorem first : Step B C := by
  apply step sparse.1 sparse.2.1
  refine ⟨by decide,by decide,by decide,by decide,?_,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  intro impossible
  cases impossible

private theorem second : Next C D := by
  have eqn : 3^24*D+3397252502854=2^38*(C+6) := by decide +kernel
  obtain ⟨pos,smaller,low,up⟩:=OriginalSignedWallNestedChild.edge (by decide +kernel) eqn
  have price : V D<V C := by
    change TriplingOneFamilySparseRequests.rank Nat.size paperRequests 196609 D <
      TriplingOneFamilySparseRequests.rank Nat.size paperRequests 196609 C
    rw [rank_at_sparse sparse.2.2,rank_at_sparse sparse.2.1];exact smaller
  exact ⟨sparse.2.2,by decide,pos,smaller,price,eqn,low,up⟩

private theorem old_B : Residual4 B :=
  residual_of_upper (k:=4607333491686903649579005391303) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) OriginalSignedWallResidualChecks.upperB

private theorem old_C : Residual4 C :=
  residual_of_upper (k:=4484142142382073412062308233671) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) OriginalSignedWallResidualChecks.upperC

private theorem old_D : Residual4 D :=
  residual_of_upper (k:=4364244695845715920989405200839) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) OriginalSignedWallResidualChecks.upperD

private def points : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, i, x => [(i,x)]
  | h+1, i, x => (i,x)::points h (i+1) (shortcutStep x)

private theorem occurs {h i : ℕ} (allowed : i≤h) (j x : ℕ) :
    (j+i,shortcutStep^[i] x)∈points h j x := by
  induction h generalizing i j x with
  | zero =>
    have e : i=0 := by omega
    subst i
    simp [points]
  | succ h ih =>
    cases i with
    | zero => simp [points]
    | succ i =>
      apply List.mem_cons_of_mem
      rw [Function.iterate_succ_apply,show j+(i+1)=j+1+i by omega]
      exact ih (by omega) _ _

private def clear (b h : ℕ) : Bool :=
  (points h 0 b).all fun l => (points h 0 (9*b-1)).all fun u =>
    decide (l.2≠u.2 ∧ l.2+1≠9*u.2 ∧ (u.2+1=9*l.2 → l.1=0 ∧ u.1=0))

private theorem barrier {b h : ℕ} (checked : clear b h=true) : OriginalReturnClockBarrier.Barrier b h := by
  have at_time {i j : ℕ} (hi : i≤h) (hj : j≤h) := by
    have l:=occurs hi 0 b
    have u:=occurs hj 0 (9*b-1)
    simp only [Nat.zero_add] at l u
    exact of_decide_eq_true <| List.all_eq_true.mp (List.all_eq_true.mp checked _ l) _ u
  exact ⟨fun _ hi _ hj => (at_time hi hj).1,fun _ hi _ hj => (at_time hi hj).2.1,
    fun _ hi _ hj => (at_time hi hj).2.2⟩

/-- At each of the same three inputs, the two complete ordinary forward
windows are disjoint and contain no further original pair in either order. -/
theorem windows : OriginalReturnClockBarrier.Barrier B (B.log2+1) ∧
    OriginalReturnClockBarrier.Barrier C (C.log2+1) ∧ OriginalReturnClockBarrier.Barrier D (D.log2+1) :=
  ⟨barrier (by decide +kernel),barrier (by decide +kernel),barrier (by decide +kernel)⟩

/-- The binary grades and the three full historical clocks of this example. -/
theorem coordinates : B+6=2^18*2530883876048714162976748567 ∧
    C+6=2^23*76975401461484261910554455 ∧ D+6=2^16*9589404849270371896705236037 ∧
    B.log2+1=110 ∧ C.log2+1=109 ∧ D.log2+1=109 := by decide +kernel

/-- Every pair first meets at the same integer. The extra clock is exactly
38 at each paid comparison. -/
theorem first_meetings : TowerClockChart.FirstPair B (9*B-1) 344 12692933113478681 ∧
    TowerClockChart.FirstPair C (9*C-1) 382 12692933113478681 ∧
    TowerClockChart.FirstPair D (9*D-1) 420 12692933113478681 :=
  ⟨first_succ (k:=343) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    first_succ (k:=381) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    first_succ (k:=419) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The two ordinary parity words have odd counts differing by two at
each of the three first meetings. -/
theorem meeting_slopes : shortcutSlope 344 B=3^182 ∧ shortcutSlope 344 (9*B-1)=3^180 ∧
    shortcutSlope 382 C=3^206 ∧ shortcutSlope 382 (9*C-1)=3^204 ∧
    shortcutSlope 420 D=3^230 ∧ shortcutSlope 420 (9*D-1)=3^228 := by decide +kernel

/-- Both successive full-price reductions start and end inside the published
sparse fourth residual. In particular all three sparse ranks are original. -/
theorem chain : Step B C ∧ Next C D ∧ Residual4 B ∧ Residual4 C ∧ Residual4 D :=
  ⟨first,second,old_B,old_C,old_D⟩

#print axioms windows
#print axioms first_meetings
#print axioms meeting_slopes
#print axioms chain
end CollatzConjecture.OriginalSignedWallResidualChain
