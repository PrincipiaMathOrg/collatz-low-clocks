import Collatz.Community.Ledger.OneFamilySparse15280Issuer
import Collatz.Community.Ledger.OneFamilySparse15280Phase

namespace CollatzConjecture.HeightOneSparseIsolatedSource
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilySparse15280 OneFamilySparseDeadCylinder
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem owner_mem : owner ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  let p := numericGroup14[8]'(by decide +kernel)
  apply List.mem_flatMap.mpr
  refine ⟨p,List.mem_flatten.mpr ⟨numericGroup14,?_,?_⟩,?_⟩
  · exact List.getElem_mem (l:=verifiedPackedGroups) (n:=14) (by decide +kernel)
  · exact List.getElem_mem (l:=numericGroup14) (n:=8) (by decide +kernel)
  · change owner ∈ certifiedReader p.count p.start p.bits
    decide +kernel

/-- The actual row-14860 source at this buyer survives its own bit horizon. -/
theorem retained : S (buyer 86448) := by
  change sparse Nat.size paperRequests (parent owner 82058)=true
  exact sparse_of_request owner_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every other buyer on the indicated binary progression loses the sole
eligible original issuer before that issuer's own horizon. -/
theorem isolated (j : ℕ) : ¬S (buyer (86448+549755813888*(j+1))) := by
  intro live
  let v := 1+4*(84+536870912*(j+1))
  have key : 86448+549755813888*(j+1)=176+256*v := by dsimp [v]; omega
  rw [key] at live
  have keep := owner_retained_of_table catalogue v live
  let a := 519400578544092231
  let s := 519400496868360192
  have address : 167326791+241864704*v=a+s*j := by dsimp [a,s,v];ring
  rw [address] at keep
  have check : contracts a s 43 a s=true := by decide +kernel
  have lost := contracts_sound a s 43 a s check j
  have horizon : 43 ≤ Nat.size (a+s*j) :=
    le_trans (show 43 ≤ Nat.size a by decide +kernel) (Nat.size_le_size (Nat.le_add_right a _))
  have gone := drops_mono (a+s*j) _ 43 _ horizon lost
  exact Bool.noConfusion (gone.symm.trans keep)

theorem only_retained (j : ℕ) : S (buyer (86448+549755813888*j)) ↔ j=0 := by
  cases j with
  | zero => exact ⟨fun _ => rfl,fun _ => retained⟩
  | succ j => exact ⟨fun h => False.elim (isolated j h),fun h => False.elim (Nat.succ_ne_zero _ h)⟩

#print axioms only_retained
end CollatzConjecture.HeightOneSparseIsolatedSource
