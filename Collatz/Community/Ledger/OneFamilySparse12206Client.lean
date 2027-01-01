import Collatz.Community.Ledger.OneFamilySparse12206Sibling
import Collatz.Community.Ledger.OneFamilySparse12206Direct5884
import Collatz.Community.Ledger.OneFamilySparse12206Census
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse12206Client
open OneFamilySparse12206Sibling OneFamilySparse12206Census
open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus OneFamilyChainEndToEnd
private def slot (j : ℕ) := 41907+131072*j
private def first : RequestRay := ⟨705279,497664,48201418,34012224⟩
private def last : RequestRay := ⟨705279,497664,427973770,301989888⟩
private def packed := numericGroup11[14]'(by decide)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem member (r : RequestRay) (ix : ℕ)
    (w : (certifiedReader packed.count packed.start packed.bits)[ix]? = some r) : r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨packed,List.mem_flatten.mpr ⟨numericGroup11,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]?=some numericGroup11 from rfl)
  · exact List.getElem_mem (n:=14) (by decide : 14<numericGroup11.length)
  · exact List.mem_of_getElem? w

theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (hs : S (buyer j)) (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  obtain ⟨r,mem,v,_,filed,_,live⟩ := sparse_iff.mp hs
  have ok := List.all_eq_true.mp catalogue r mem
  simp only [checkRow,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dd
  · have same : v=slot j := by dsimp [parent,survivor,buyer] at filed; unfold slot; omega
    subst v
    have a : parent first (slot j)=left j := by dsimp [parent,first,slot,left]; omega
    have b : parent last (slot j)=right j := by dsimp [parent,last,slot,right]; omega
    apply paid_at_prices inv j _ _ below
    · rw [←a]
      apply sparse_of_request (member first 43 (by decide +kernel)) (by decide : 0<first.parentStride)
      · dsimp [parent,first,slot]; omega
      · exact live
    · rw [←b]
      apply sparse_of_request (member last 45 (by decide +kernel)) (by decide : 0<last.parentStride)
      · dsimp [parent,last,slot]; omega
      · exact live
  · have eq : parent r v=64070585939098+200385994162176*j := filed
    have drop := OneFamilySparseDeadCylinder.sound dd eq
    exact False.elim (Bool.noConfusion (drop.symm.trans live))

theorem literal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 64070585939098 (2^38*3^6))
    (hs : S b) (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 38 6).mp hit
  exact original inv j hs below


/-- Both physical charge cylinders may be removed from the original residual step. -/
theorem remaining_iff : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧
      ¬ HeightOneSparseJacobiOriginal.Accepts b 64070585939098 (2^38*3^6) ∧
      ¬ HeightOneSparseJacobiOriginal.Accepts b 8997765903514 (2^91*3^6)) := by
  constructor
  · intro all P inv b pos sp rest below
    exact all P inv b pos sp rest.1 below
  · intro outside P inv b pos sp resid below
    by_cases a : HeightOneSparseJacobiOriginal.Accepts b 64070585939098 (2^38*3^6)
    · exact literal inv a sp below
    by_cases d : HeightOneSparseJacobiOriginal.Accepts b 8997765903514 (2^91*3^6)
    · exact OneFamilySparse12206Direct5884.literal inv d
    exact outside P inv b pos sp ⟨resid,a,d⟩ below

#print axioms remaining_iff
#print axioms original
#print axioms literal
end CollatzConjecture.OneFamilySparse12206Client
