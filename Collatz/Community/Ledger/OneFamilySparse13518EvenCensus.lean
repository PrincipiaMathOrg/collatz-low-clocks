import Collatz.Community.Ledger.OneFamilySparse13518EvenRows
import Collatz.Community.Ledger.OneFamilySparse13518EvenRowsUpper
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
namespace CollatzConjecture.OneFamilySparse13518Even
open TriplingPaperOccupancyCensus TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilySparseDeadCylinder
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000
private theorem join (gg : List (List PackedChunk)) :
    (gg.flatten.flatMap readChunk).all originalCheck = gg.all passGroup := by
  induction gg with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,
      List.all_cons,ih,passGroup,List.all_flatMap]
    rfl

private theorem whole_cons (g : List PackedChunk) (gs : List (List PackedChunk))
    (head : passGroup g = true) (tail : gs.all passGroup = true) :
    (g::gs).all passGroup = true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

private theorem all_groups : verifiedPackedGroups.all passGroup = true := by
  unfold verifiedPackedGroups
  refine whole_cons numericGroup00 _ rows00 ?_
  refine whole_cons numericGroup01 _ rows01 ?_
  refine whole_cons numericGroup02 _ rows02 ?_
  refine whole_cons numericGroup03 _ rows03 ?_
  refine whole_cons numericGroup04 _ rows04 ?_
  refine whole_cons numericGroup05 _ rows05 ?_
  refine whole_cons numericGroup06 _ rows06 ?_
  refine whole_cons numericGroup07 _ rows07 ?_
  refine whole_cons numericGroup08 _ rows08 ?_
  refine whole_cons numericGroup09 _ rows09 ?_
  refine whole_cons numericGroup10 _ rows10 ?_
  refine whole_cons numericGroup11 _ rows11 ?_
  refine whole_cons numericGroup12 _ rows12 ?_
  refine whole_cons numericGroup13 _ rows13 ?_
  refine whole_cons numericGroup14 _ rows14 ?_
  refine whole_cons numericGroup15 _ rows15 ?_
  refine whole_cons numericGroup16 _ rows16 ?_
  refine whole_cons numericGroup17 _ rows17 ?_
  refine whole_cons numericGroup18 _ rows18 ?_
  rfl

private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk)) (heads : xs.all originalCheck = true)
    (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all originalCheck = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem catalogue : paperRequests.all originalCheck = true :=
  (congrArg (fun xs : List RequestRay => xs.all originalCheck) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)

theorem no_source (u : ℕ) : ¬ S (1143897994+1019215872*u) :=
  outside_of_all (B:=1143897994) (D:=1019215872) catalogue u

theorem original_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (1143897994+1019215872*u)) :
    Q P (1143897994+1019215872*u) :=
  payment_of_all (B:=1143897994) (D:=1019215872) catalogue u (by omega) inv below

theorem jacobi_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 1143897994 (2^22*3^5))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b) : Q P b := by
  obtain ⟨u,eq⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 22 5).mp hit
  have rep : b=1143897994+1019215872*u := by omega
  rw [rep] at below ⊢
  exact original_paid inv u below

#print axioms catalogue
#print axioms no_source
#print axioms jacobi_paid
end CollatzConjecture.OneFamilySparse13518Even
