import Collatz.Community.Ledger.OriginalSharpTowerCofactorChoice

/-! # Prescribing a cofactor while retaining both physical addresses

The binary address controls the two tower crests and the ternary address
controls the cheaper source. Both are required at the same residual site.
-/
namespace CollatzConjecture.OriginalSharpTowerPlacedChoice

open Function Filter
open OriginalSharedTowerRequestCrossing (Crossing child ray)
open OriginalSharpTowerRequestDescent (Funded)
open OriginalSharpTowerObservation (Node parent)
open OriginalSharpTowerObservationBlock (Placed origin spec)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalFourthSharedTowerReduction (upperStart)
open WidePaidEnumeration (count)
open WidePaidDiophantine (CZRational23)
open TriplingOneFamilySparseRequests (source)
open private classes from Collatz.Community.Ledger.OriginalSharpTowerCofactorChoice
open private floor short from Collatz.Community.Ledger.OriginalSharpTowerObservation
open private upgrade from Collatz.Community.Ledger.OriginalSharpTowerRequestDescent
set_option Elab.async false

/-- The choice refers to actual residual sites, even after requiring the
specific earlier gate on the published request. -/
theorem cofinal (cz : CZRational23) (L d r : ℕ) (fits : r<2^d) :
    ∃ m>L,∃ B>L,∃ u t w,Placed m B ∧ Node m B u ∧ source ray t=upperStart 50 u ∧ Crossing B (child t) ∧
      Normalized m B w ∧ (3^(laps m)*w)%(2^d)=r := by
  have net:=OriginalSparseBlockResidues.all_residues cz floor short
    (fun m t=>Funded m (parent m t)) upgrade (2*2^d) (by positivity)
  obtain ⟨m,late,all⟩:=((eventually_ge_atTop (max 200 (L+1))).and net).exists
  have big : 200 ≤ m := (le_max_left 200 (L+1)).trans late
  have after : L < m := (le_max_right 200 (L+1)).trans late
  obtain ⟨a,ab,choose⟩:=classes big d r fits
  obtain ⟨t,inside,congruent,full⟩:=all a ab
  obtain ⟨w,shape,requested⟩:=choose t congruent
  obtain ⟨u,i,node,call,route,_⟩:=full.witness
  have high : L<parent m t := calc
    L < m := after
    _ < 2^(1000*m) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 1000*m))
    _ ≤ origin m := (spec big).large
    _ ≤ _ := Nat.le_add_right ..
  exact ⟨m,after,parent m t,high,u,i,w,(spec big).points t inside,node,call,route,shape,requested⟩

#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerPlacedChoice
