import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer16597
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing16597 : Filing := ⟨4192255,2985984,61054146442,43486543872⟩

private def donor16598 : RequestRay := ⟨4192255,2985984,3391896970,2415919104⟩

private theorem member16598 : donor16598 ∈ paperRequests :=
  member numericGroup16 (numericGroup16[3]'(by decide))
    (List.mem_of_getElem? (i:=16) (show verifiedPackedGroups[16]? = some numericGroup16 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor16598 20 (by decide +kernel)

theorem paths16597 (j : ℕ) : Paths filing16597 j := by
  let B := buyer filing16597 j
  let N := issuer filing16597 j
  have up : 9*B-1=(549487317977+391378894848*j) := by dsimp[B,buyer,filing16597];omega

  have arm0_0 : Evidence B N (61054146442+43486543872*j) (9432575+6718464*j) := contact B N 61054146442 43486543872 19 9432575 6718464 j (by decide +kernel)

  have arm0_1 : Evidence B N (4192255+2985984*j) (9432575+6718464*j) := contact B N 4192255 2985984 2 9432575 6718464 j (by decide +kernel)

  have arm1_0 : Evidence B N (549487317977+391378894848*j) (63669881+45349632*j) := contact B N 549487317977 391378894848 21 63669881 45349632 j (by decide +kernel)

  have arm1_1 : Evidence B N (30527072729+21743271936*j) (63669881+45349632*j) := contact B N 30527072729 21743271936 20 63669881 45349632 j (by decide +kernel)

  have arm1_2 : Evidence B N (3391896970+2415919104*j) (30527072729+21743271936*j) := by
    have step := earlier filing16597 donor16598 j member16598 (by decide +kernel)
    have target : 9*parent donor16598 j-1=(30527072729+21743271936*j) := by dsimp[parent,donor16598];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (3391896970+2415919104*j) (262016+186624*j) := contact B N 3391896970 2415919104 20 262016 186624 j (by decide +kernel)

  have arm1_4 : Evidence B N (262016+186624*j) 1 := interval filing16597 262016 186624 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4)⟩

def receipts16597 : List Receipt := [
  ⟨16974,9,0,20,3704151039,4294967296,(50688284671,58773123072)⟩,
  ⟨599518,13,0,26,103363395583,274877906944,(1790155347967,4760622968832)⟩,
  ⟨2394644,15,0,29,366988296191,2199023255552,(7150372861951,42845606719488)⟩,
  ⟨2796250,15,0,29,428535906303,2199023255552,(8349561952255,42845606719488)⟩,
  ⟨23616800,16,0,31,4825816629247,8796093022208,(70519391123455,128536820158464)⟩,
  ⟨38367313,16,0,31,7839911116799,8796093022208,(114564186933247,128536820158464)⟩,
  ⟨96164547,18,0,34,17466754334719,70368744177664,(287145802901503,1156831381426176)⟩,
  ⟨156896398,18,0,34,28497725095935,70368744177664,(468490138277887,1156831381426176)⟩,
  ⟨211759015,18,1,35,38462643240959,70368744177664,(948463552257023,1735247072139264)⟩,
  ⟨301389483,18,1,35,54742586228735,70368744177664,(1349916267297791,1735247072139264)⟩,
  ⟨307258717,18,0,34,55808638844927,70368744177664,(917469617014783,1156831381426176)⟩,
  ⟨336157334,18,0,34,61057611071487,70368744177664,(1003760424998911,1156831381426176)⟩,
  ⟨365055951,18,0,34,66306583298047,70368744177664,(1090051232983039,1156831381426176)⟩,
  ⟨800226291,20,0,37,129198511357951,562949953421312,(2389462905497599,10411482432835584)⟩,
  ⟨1197694163,20,0,37,193370680983551,562949953421312,(3576295611803647,10411482432835584)⟩,
  ⟨1335074482,20,0,37,215551072796671,562949953421312,(3986511046252543,10411482432835584)⟩,
  ⟨1869922673,20,0,37,301903634235391,562949953421312,(5583559187007487,10411482432835584)⟩,
  ⟨2407705481,20,0,37,388729996836863,562949953421312,(7189370047170559,10411482432835584)⟩,
  ⟨2670727651,20,1,38,431195575812095,562949953421312,(11962125057653759,15617223649253376)⟩]

theorem checked16597 : receipts16597.all (checked filing16597)=true := by decide +kernel

theorem original16597 (k : ℕ) (hit : ∃ c ∈ receipts16597, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing16597 k) (Nat.size (issuer filing16597 k)) (issuer filing16597 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing16597 k)) : Q P (buyer filing16597 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing16597 paths16597 c (List.all_eq_true.mp checked16597 c mem) k readout inv live below
#print axioms original16597

end CollatzConjecture.OneFamilyFundedIssuer16597
