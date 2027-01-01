import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer16604
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing16604 : Filing := ⟨5685247,2985984,82797418378,43486543872⟩

private def donor16605 : RequestRay := ⟨5685247,2985984,4599856522,2415919104⟩

private theorem member16605 : donor16605 ∈ paperRequests :=
  member numericGroup16 (numericGroup16[3]'(by decide))
    (List.mem_of_getElem? (i:=16) (show verifiedPackedGroups[16]? = some numericGroup16 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor16605 27 (by decide +kernel)

theorem paths16604 (j : ℕ) : Paths filing16604 j := by
  let B := buyer filing16604 j
  let N := issuer filing16604 j
  have up : 9*B-1=(745176765401+391378894848*j) := by dsimp[B,buyer,filing16604];omega

  have arm0_0 : Evidence B N (82797418378+43486543872*j) (12791807+6718464*j) := contact B N 82797418378 43486543872 19 12791807 6718464 j (by decide +kernel)

  have arm0_1 : Evidence B N (5685247+2985984*j) (12791807+6718464*j) := contact B N 5685247 2985984 2 12791807 6718464 j (by decide +kernel)

  have arm1_0 : Evidence B N (745176765401+391378894848*j) (86344697+45349632*j) := contact B N 745176765401 391378894848 21 86344697 45349632 j (by decide +kernel)

  have arm1_1 : Evidence B N (41398708697+21743271936*j) (86344697+45349632*j) := contact B N 41398708697 21743271936 20 86344697 45349632 j (by decide +kernel)

  have arm1_2 : Evidence B N (4599856522+2415919104*j) (41398708697+21743271936*j) := by
    have step := earlier filing16604 donor16605 j member16605 (by decide +kernel)
    have target : 9*parent donor16605 j-1=(41398708697+21743271936*j) := by dsimp[parent,donor16605];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (4599856522+2415919104*j) (355328+186624*j) := contact B N 4599856522 2415919104 20 355328 186624 j (by decide +kernel)

  have arm1_4 : Evidence B N (355328+186624*j) 1 := interval filing16604 355328 186624 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4)⟩

def receipts16604 : List Receipt := [
  ⟨7132,9,0,20,1556667391,4294967296,(21301723135,58773123072)⟩,
  ⟨1396679,13,0,26,240802349055,274877906944,(4170466832383,4760622968832)⟩,
  ⟨9569097,15,0,29,1466499923967,2199023255552,(28573176221695,42845606719488)⟩,
  ⟨9970703,15,0,29,1528047534079,2199023255552,(29772365311999,42845606719488)⟩,
  ⟨2093439,16,0,31,427770118143,8796093022208,(6250981044223,128536820158464)⟩,
  ⟨16843952,16,0,31,3441864605695,8796093022208,(50295776854015,128536820158464)⟩,
  ⟨18048770,18,1,35,3278271152127,70368744177664,(80840016187391,1735247072139264)⟩,
  ⟨107679238,18,1,35,19558214139903,70368744177664,(482292731228159,1735247072139264)⟩,
  ⟨113548472,18,0,34,20624266756095,70368744177664,(339053926301695,1156831381426176)⟩,
  ⟨142447089,18,0,34,25873238982655,70368744177664,(425344734285823,1156831381426176)⟩,
  ⟨171345706,18,0,34,31122211209215,70368744177664,(511635542269951,1156831381426176)⟩,
  ⟨289874791,18,0,34,52651126423551,70368744177664,(865561493614591,1156831381426176)⟩,
  ⟨350606642,18,0,34,63682097184767,70368744177664,(1046905828990975,1156831381426176)⟩,
  ⟨126530472,20,0,37,20428657524735,562949953421312,(377817970589695,10411482432835584)⟩,
  ⟨664313280,20,0,37,107255020126207,562949953421312,(1983628830752767,10411482432835584)⟩,
  ⟨927335450,20,1,38,149720599101439,562949953421312,(4153513233027071,15617223649253376)⟩,
  ⟨2543618491,20,0,37,410673488068607,562949953421312,(7595204121915391,10411482432835584)⟩,
  ⟨2941086363,20,0,37,474845657694207,562949953421312,(8782036828221439,10411482432835584)⟩,
  ⟨3078466682,20,0,37,497026049507327,562949953421312,(9192252262670335,10411482432835584)⟩]

theorem checked16604 : receipts16604.all (checked filing16604)=true := by decide +kernel

theorem original16604 (k : ℕ) (hit : ∃ c ∈ receipts16604, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing16604 k) (Nat.size (issuer filing16604 k)) (issuer filing16604 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing16604 k)) : Q P (buyer filing16604 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing16604 paths16604 c (List.all_eq_true.mp checked16604 c mem) k readout inv live below
#print axioms original16604

end CollatzConjecture.OneFamilyFundedIssuer16604
