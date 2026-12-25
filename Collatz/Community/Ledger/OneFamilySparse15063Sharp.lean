import Collatz.Community.Ledger.OneFamilySparse15063Table
namespace CollatzConjecture.OneFamilySparse15063Sharp
open TriplingPaperOccupancyCensus TriplingMersenneSupport TriplingOneFamilySparseRequests
open OneFamilySparseDeadCylinder
open private step_affine from Collatz.Community.Ledger.OneFamilySparseDeadCylinder
private def r : RequestRay := ⟨830463,497664,383109850,229582512⟩
private def p := numericGroup11[11]'(by decide)
private theorem original : r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨p, List.mem_flatten.mpr ⟨numericGroup11, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]?=some numericGroup11 from rfl)
  · exact List.getElem_mem (n:=11) (by decide : 11<numericGroup11.length)
  · exact List.mem_of_getElem? (i:=5) (show (certifiedReader p.count p.start p.bits)[5]?=some r by decide +kernel)

private def stays (a s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,x,z => decide (a≤x ∧ s≤z)
  | h+1,x,z => decide (a≤x ∧ s≤z ∧ z%2=0) &&
      (if x%2=0 then stays a s h (x/2) (z/2) else stays a s h ((3*x+1)/2) (3*(z/2)))
private theorem stays_sound (a s : ℕ) : ∀ h x z, stays a s h x z =true →
    ∀ k, drops (a+s*k) h (x+z*k)=false := by
  intro h
  induction h with
  | zero =>
    intro x z ok k
    obtain ⟨le,ls⟩ := of_decide_eq_true ok
    have rel := Nat.add_le_add le (Nat.mul_le_mul_right k ls)
    simp [drops, Nat.not_lt.mpr rel]
  | succ h ih =>
    intro x z ok k
    simp only [stays,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨le,ls,ev⟩,more⟩ := ok
    have rel := Nat.add_le_add le (Nat.mul_le_mul_right k ls)
    simp only [drops, Nat.not_lt.mpr rel, and_false, decide_false, Bool.false_or]
    rw [step_affine x z k ev]
    split at more <;> rename_i eqn <;> simp only [eqn,ite_true,ite_false] at * <;> exact ih _ _ more k

/-- Every source in this complete progression survives the first thirty physical ticks. -/
theorem truncated (k : ℕ) : sparse (fun _ => 30) paperRequests
    (1141976458+1207959552*(1503788+1594323*k)) = true := by
  let u := 7912257+8388608*k
  have B : parent r u = 1141976458+1207959552*(1503788+1594323*k) := by
    dsimp [parent,r,u]; omega
  rw [←B]
  apply sparse_of_request (r:=r) (t:=u) original (by decide)
  · dsimp [parent,r,u]; omega
  · have N : source r u = 3937646298111+4174708211712*k := by dsimp [source,r,u]; omega
    rw [N]
    exact stays_sound 3937646298111 4174708211712 30 _ _ (by decide +kernel) k
#print axioms truncated
end CollatzConjecture.OneFamilySparse15063Sharp
