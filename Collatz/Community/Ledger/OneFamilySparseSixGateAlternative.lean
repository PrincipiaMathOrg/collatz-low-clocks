import Collatz.Community.Ledger.OneFamilySparseSixGatePrice
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseSixGateAlternative
open TriplingPaperOccupancyCensus TriplingMersenneSupport TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd OneFamilySparseSixGate
open private port member from Collatz.Community.Ledger.OneFamilySparseSixGatePrice
set_option maxHeartbeats 2500000
def buyer (w : ℕ) := 232695454306186+253613523861504*w
def issuer (w : ℕ) := 215702039323+235092492288*w
def frontier (w : ℕ) := 28792746584+31381059609*w
def donor (w : ℕ) := 77565151435402+84537841287168*w
private def row : RequestRay := ⟨173714203,107495424,62466579082,38654705664⟩
private def chunk := numericGroup18[2]'(by decide)
private theorem row_mem : row ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨chunk,List.mem_flatten.mpr ⟨numericGroup18,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=18) (show verifiedPackedGroups[18]?=some numericGroup18 from rfl)
  · exact List.getElem_mem (n:=2) (by decide : 2<numericGroup18.length)
  · exact List.mem_of_getElem? (i:=55) (show (certifiedReader chunk.count chunk.start chunk.bits)[55]?=some row by decide +kernel)

theorem donor_live (w : ℕ) (hs : S (buyer w)) : S (donor w) := by
  have hB : buyer w = buy (939+1024*w) := by unfold buyer buy; omega
  rw [hB] at hs
  obtain ⟨r,mem,t,_,eqn,_,live⟩ := sparse_iff.mp hs
  have ok := List.all_eq_true.mp catalogue r mem
  simp only [checkRow,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (rfl|rfl)|dead
  · have ht : t=30064+32768*w := by dsimp [mainRow,buy,parent] at eqn; omega
    subst t
    have mm := member (r:=r4) 6 (by decide +kernel)
    have sd : source r4 (30064+32768*w)=source mainRow (30064+32768*w) := rfl
    rw [←sd] at live
    have eqp : donor w = parent r4 (30064+32768*w) := by dsimp [donor,parent,r4]; omega
    rw [eqp]
    exact sparse_of_request mm (by decide) (by dsimp [parent,r4]; omega) live
  · have ht : t=2005+2187*w := by dsimp [alternative,buy,parent] at eqn; omega
    subst t
    have sd : source row (2005+2187*w)=source alternative (2005+2187*w) := rfl
    rw [←sd] at live
    have eqp : donor w=parent row (2005+2187*w) := by dsimp [donor,parent,row]; omega
    rw [eqp]
    exact sparse_of_request row_mem (by decide) (by dsimp [parent,row]; omega) live
  · exact False.elim (by have bad := OneFamilySparseDeadCylinder.sound (j:=939+1024*w) dead eqn; simp_all)

theorem earlier_price (w : ℕ) : V (donor w) < V (buyer w) := by
  have lt : donor w < buyer w := by unfold donor buyer; omega
  by_cases hs : S (buyer w)
  · have ds := donor_live w hs
    change sparse Nat.size paperRequests (buyer w)=true at hs
    change sparse Nat.size paperRequests (donor w)=true at ds
    simp [V,rank,hs,ds,lt]
  · change ¬ sparse Nat.size paperRequests (buyer w)=true at hs
    have bb : V (buyer w)=9*196609*buyer w := by simp [V,rank,Bool.eq_false_iff.mpr hs]
    have ub : V (donor w)≤9*196609*donor w := by unfold V rank; split <;> omega
    rw [bb]
    exact ub.trans_lt (by omega)

theorem from_anchors {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (w : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer w)) (ax : P (frontier w) ↔ P 1)
    (ai : P (issuer w) ↔ P 1) : Q P (buyer w) := by
  have q := below (donor w) (by unfold donor; omega) (by unfold donor; omega) (earlier_price w)
  have L := port inv 232695454306186 253613523861504 32 28792746584 31381059609 w (by decide +kernel) (by decide +kernel)
  have U := port inv 2094259088755673 2282521714753536 32 259134719239 282429536481 w (by decide +kernel) (by decide +kernel)
  have Dl := port inv 77565151435402 84537841287168 32 777404157719 847288609443 w (by decide +kernel) (by decide +kernel)
  have Du := port inv 698086362918617 760840571584512 32 259134719239 282429536481 w (by decide +kernel) (by decide +kernel)
  have A := port inv 215702039323 235092492288 14 777404157719 847288609443 w (by decide +kernel) (by decide +kernel)
  have uq : P (9*donor w-1) ↔ P (259134719239+282429536481*w) := by
    convert Du using 2 <;> unfold donor <;> omega
  have uh : P (9*buyer w-1) ↔ P (259134719239+282429536481*w) := by
    convert U using 2 <;> unfold buyer <;> omega
  unfold Q at q ⊢
  exact L.trans (ax.trans (ai.symm.trans (A.trans (Dl.symm.trans (q.trans (uq.trans uh.symm))))))

theorem interval {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {w n : ℕ}
    (below : TriplingAgreementBelowWith V P (buyer w)) (pos : 0<n) (cash : 196609*n≤buyer w) : P n ↔ P 1 := by
  have floor : buyer w ≤ V (buyer w) := by unfold V rank; split <;> omega
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (cash.trans floor)
#print axioms donor_live
#print axioms earlier_price
#print axioms from_anchors
#print axioms interval
end CollatzConjecture.OneFamilySparseSixGateAlternative
