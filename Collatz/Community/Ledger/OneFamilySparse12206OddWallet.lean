import Collatz.Community.Ledger.OneFamilySparse12206RawTable
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.OneFamilySparse12206OddPaths

namespace CollatzConjecture.OneFamilySparse12206OddWallet
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open OneFamilySparse12206RawCensus OneFamilySparse12206OddPaths

private def rF : RequestRay := ⟨705279,497664,106993450,75497472⟩
private def rD : RequestRay := ⟨705279,497664,48201418,34012224⟩
private def rE : RequestRay := ⟨705279,497664,427973770,301989888⟩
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


theorem retained_of_table (table : paperRequests.all checkRow = true) (t : ℕ)
    (clear : t%1024 ≠ 764) (sp : S (B t)) :
    drops (705279+497664*t) (Nat.size (705279+497664*t)) (705279+497664*t)=false := by
  obtain ⟨r,mem,j,_,filed,_,live⟩ := sparse_iff.mp sp
  have ok := List.all_eq_true.mp table r mem
  simp only [checkRow,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (rfl|rfl)|cut
  · have q : j=t := by dsimp [parent,survivor,B] at filed;omega
    subst j;exact live
  · dsimp [parent,alternate,B] at filed;omega
  · exact False.elim (Bool.noConfusion ((OneFamilySparseDeadCylinder.sound cut filed).symm.trans live))

theorem comparisons_of_table {P : ℕ → Prop} (table : paperRequests.all checkRow=true) (t : ℕ)
    (clear : t%1024 ≠ 764) (below : TriplingAgreementBelowWith V P (B t)) :
    Q P (F t) ∧ Q P (D t) ∧ Q P (E t) := by
  have sourceLive := retained_of_table table t clear
  have atF : Q P (F t) := OneFamilySparseSourcePrice.comparison (by unfold F;omega)
    (by unfold F;omega) (by unfold F B;omega) (by
      intro bs
      apply sparse_of_request (r:=rF) (t:=t) (member _ 42 (by decide +kernel)) (by decide)
      · dsimp [parent,rF];omega
      · exact sourceLive bs) below
  have atD : Q P (D t) := OneFamilySparseSourcePrice.comparison (by unfold D;omega)
    (by unfold D;omega) (by unfold D B;omega) (by
      intro bs
      apply sparse_of_request (r:=rD) (t:=t) (member _ 43 (by decide +kernel)) (by decide)
      · dsimp [parent,rD];omega
      · exact sourceLive bs) below
  have atE : Q P (E t) := OneFamilySparseSourcePrice.comparison (by unfold E;omega)
    (by unfold E;omega) (by unfold E B;omega) (by
      intro bs
      apply sparse_of_request (r:=rE) (t:=t) (member _ 45 (by decide +kernel)) (by decide)
      · dsimp [parent,rE];omega
      · exact sourceLive bs) below
  exact ⟨atF,atD,atE⟩
#print axioms retained_of_table
#print axioms comparisons_of_table
end CollatzConjecture.OneFamilySparse12206OddWallet
