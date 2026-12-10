import Collatz.Community.Ledger.OriginalSignedWallNestedChild
import Collatz.Community.Ledger.OriginalSparseMeetingResidualWitness

/-! # Paid signed-wall comparisons in the historical fourth residual

The profile-ten comparison and its second affine rule each occur between
two genuine sparse parents that both survive the historical search. The
two explicit pairs below have separately verified full paper-source tests.
-/
namespace CollatzConjecture.OriginalSignedWallResidualExamples

open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (RequestRay source parent drops sparse_of_request rank_at_sparse)
open OriginalSignedWallJointRank (Step)
open OriginalSignedWallNestedChild (Next)
open OneFamilyChainEndToEnd (V)
open private from_chunk from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private residual_of_upper from Collatz.Community.Ledger.OriginalSparseMeetingResidualWitness
open private on_line from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private step from Collatz.Community.Ledger.OriginalSignedWallJointRank

set_option maxRecDepth 100000
set_option maxHeartbeats 7000000

private theorem at_row {b : ℕ} {r : RequestRay} {t : ℕ} (mem : r∈paperRequests)
    (parentEq : parent r t=b) (admitted : b%144=10) (stride : 0<r.parentStride)
    (live : drops (source r t) (source r t).size (source r t)=false) : S b := by
  rw [←parentEq] at admitted ⊢
  exact sparse_of_request mem stride admitted live

/-- The zero-parameter anchor of the actual profile-ten chart. -/
abbrev B : ℕ := 2106686997681999832831492090
abbrev C : ℕ := 2050358187476345269981806586

/-- A second, separate application of the crossed 4/8-clock rule. -/
abbrev A : ℕ := 120103165840440826
abbrev D : ℕ := 116891835234058234

private theorem first_live : S B ∧ S C := by
  constructor
  · exact at_row (t:=88190651627821843352)
      (List.mem_of_getElem? SparseReturnClockBarrier.row_at) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · let row : RequestRay:=⟨142639,82944,1624762,944784⟩
    have mem : row∈paperRequests := from_chunk 2 41 (by decide +kernel) (by decide +kernel)
    exact at_row (t:=2170187246477867184436) mem (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private theorem second_live : S A ∧ S D := by
  constructor
  · let row : RequestRay:=⟨545895,497664,29478394,26873856⟩
    have mem : row∈paperRequests := from_chunk 165 20 (by decide +kernel) (by decide +kernel)
    exact at_row (t:=4469145247) mem (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · let row : RequestRay:=⟨5353471,2985984,42827770,23887872⟩
    have mem : row∈paperRequests := from_chunk 270 31 (by decide +kernel) (by decide +kernel)
    exact at_row (t:=4893354887) mem (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private theorem residual_B : Residual4 B :=
  residual_of_upper (k:=14629770817236109950218695) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem residual_C : Residual4 C :=
  residual_of_upper (k:=14238598524141286597095879) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem residual_A : Residual4 A :=
  residual_of_upper (k:=834049762780839) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem residual_D : Residual4 D :=
  residual_of_upper (k:=811748855792071) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Both endpoints of the original profile-ten signed comparison lie in
`S ∩ Residual4`, and its original sparse price strictly decreases. -/
theorem first_payment : Step B C ∧ Residual4 B ∧ Residual4 C :=
  ⟨step first_live.1 first_live.2 (on_line .profileTen 0),residual_B,residual_C⟩

/-- Both endpoints of the second crossed rule also lie in the exact
historical residual at this input, with its full sparse payment. -/
theorem second_payment : S A ∧ Next A D ∧ Residual4 A ∧ Residual4 D := by
  obtain ⟨sp,sd⟩:=second_live
  have e : 3^24*D+3397252502854=2^38*(A+6) := by decide +kernel
  obtain ⟨pos,lt,lo,hi⟩:=OriginalSignedWallNestedChild.edge (by decide +kernel) e
  have price : V D<V A := by
    change TriplingOneFamilySparseRequests.rank Nat.size paperRequests 196609 D <
      TriplingOneFamilySparseRequests.rank Nat.size paperRequests 196609 A
    rw [rank_at_sparse sd,rank_at_sparse sp];exact lt
  exact ⟨sp,⟨sd,by decide,pos,lt,price,e,lo,hi⟩,residual_A,residual_D⟩

#print axioms first_payment
#print axioms second_payment
end CollatzConjecture.OriginalSignedWallResidualExamples
