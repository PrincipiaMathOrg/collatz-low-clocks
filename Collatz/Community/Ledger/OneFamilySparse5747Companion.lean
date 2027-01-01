import Collatz.Community.Ledger.OneFamilySparse5747SourceHorizon
import Collatz.Community.Ledger.OneFamilySparse15063Direct

namespace CollatzConjecture.OneFamilySparse5747Companion
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd
set_option maxRecDepth 30000
set_option maxHeartbeats 800000

def buyer (w : ℕ) : ℕ := 17779919492458+20061226008576*w
def donor (w : ℕ) : ℕ := 82314442090+92876046336*w
def mark (w : ℕ) : ℕ := 6758435865730+7625597484987*w
def request : RequestRay := ⟨727071,497664,484714,331776⟩
private def packed := numericGroup05[9]'(by decide)
theorem registered : request ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨packed, List.mem_flatten.mpr ⟨numericGroup05, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=5) (show verifiedPackedGroups[5]?=some numericGroup05 from rfl)
  · exact List.getElem_mem (n:=9) (by decide : 9<numericGroup05.length)
  · exact List.mem_of_getElem? (i:=49)
      (show (certifiedReader packed.count packed.start packed.bits)[49]?=some request by decide +kernel)

theorem retained (w H M : ℕ) (hh : 128 ≤ H) (hm : 1 ≤ M) (cap : M ≤ 14348907)
    (given : mark w = 2^H*M) : S (donor w) := by
  let t := 248101+279936*w
  have sr : 14348907*source request t+126481675 = 262144*mark w := by
    dsimp [source,request,t,mark];omega
  have eqn : 14348907*source request t+126481675 = 2^(H+18)*M := by
    rw [sr,given,pow_add]
    ring
  apply sparse_iff.mpr
  exact ⟨request,registered,t,by decide,by dsimp [parent,donor,t,request];omega,
    by unfold donor;omega,OneFamilySparse5747SourceHorizon.survives _ _ _ hh hm cap eqn⟩

theorem earlier (w H M : ℕ) (hh : 128 ≤ H) (hm : 1 ≤ M) (cap : M ≤ 14348907)
    (given : mark w = 2^H*M) {P : ℕ → Prop}
    (below : TriplingAgreementBelowWith V P (buyer w)) : Q P (donor w) := by
  have live := retained w H M hh hm cap given
  change sparse Nat.size paperRequests (donor w) = true at live
  have val : V (donor w) = donor w := by simp [V,rank,live]
  have floor : buyer w ≤ V (buyer w) := by unfold V rank;split <;> omega
  apply below (donor w) (by unfold donor;omega) (by unfold donor;omega)
  rw [val]
  exact lt_of_lt_of_le (by unfold donor buyer;omega) floor

#print axioms registered
#print axioms retained
#print axioms earlier
end CollatzConjecture.OneFamilySparse5747Companion
