import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer13125
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing13125 : Filing := ⟨774271,497664,7517431162,4831838208⟩

private def donor13124 : RequestRay := ⟨774271,497664,148660138,95551488⟩

private theorem member13124 : donor13124 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[13]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=13) (by decide)) donor13124 2 (by decide +kernel)

private def donor13126 : RequestRay := ⟨774271,497664,88094890,56623104⟩

private theorem member13126 : donor13126 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[13]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=13) (by decide)) donor13126 4 (by decide +kernel)

theorem paths13125 (j : ℕ) : Paths filing13125 j := by
  let B := buyer filing13125 j
  let N := issuer filing13125 j
  have up : 9*B-1=(67656880457+43486543872*j) := by dsimp[B,buyer,filing13125];omega

  have arm0_0 : Evidence B N (7517431162+4831838208*j) (1337941241+859963392*j) := contact B N 7517431162 4831838208 12 1337941241 859963392 j (by decide +kernel)

  have arm0_1 : Evidence B N (148660138+95551488*j) (1337941241+859963392*j) := by
    have step := earlier filing13125 donor13124 j member13124 (by decide +kernel)
    have target : 9*parent donor13124 j-1=(1337941241+859963392*j) := by dsimp[parent,donor13124];omega
    rw [target] at step
    exact step

  have arm0_2 : Evidence B N (148660138+95551488*j) (1742111+1119744*j) := contact B N 148660138 95551488 8 1742111 1119744 j (by decide +kernel)

  have arm0_3 : Evidence B N (774271+497664*j) (1742111+1119744*j) := contact B N 774271 497664 2 1742111 1119744 j (by decide +kernel)

  have arm1_0 : Evidence B N (67656880457+43486543872*j) (7441400+4782969*j) := contact B N 67656880457 43486543872 29 7441400 4782969 j (by decide +kernel)

  have arm1_1 : Evidence B N (792854009+509607936*j) (7441400+4782969*j) := contact B N 792854009 509607936 21 7441400 4782969 j (by decide +kernel)

  have arm1_2 : Evidence B N (88094890+56623104*j) (792854009+509607936*j) := by
    have step := earlier filing13125 donor13126 j member13126 (by decide +kernel)
    have target : 9*parent donor13126 j-1=(792854009+509607936*j) := by dsimp[parent,donor13126];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (88094890+56623104*j) (24196+15552*j) := contact B N 88094890 56623104 15 24196 15552 j (by decide +kernel)

  have arm1_4 : Evidence B N (24196+15552*j) 1 := interval filing13125 24196 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3.flip),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4)⟩

def receipts13125 : List Receipt := [
  ⟨432481,13,9,33,9320562687,34359738368,(2758067543324,10167463313316)⟩,
  ⟨5130743,15,0,27,98288205823,274877906944,(2553386858623,7140934453248)⟩,
  ⟨6737167,15,0,27,129062010879,274877906944,(3352846252159,7140934453248)⟩,
  ⟨15572499,17,9,39,265171501055,2199023255552,(99310383214580,823564528378596)⟩,
  ⟨21889286,17,0,30,372734951423,2199023255552,(10893510402175,64268410079232)⟩,
  ⟨56209584,17,1,31,957147512831,2199023255552,(41960230779071,96402615118848)⟩,
  ⟨76072066,17,0,30,1295369633791,2199023255552,(37858329428095,64268410079232)⟩,
  ⟨4729137,18,0,32,107371560959,8796093022208,(2353522010239,192805230237696)⟩,
  ⟨73369733,18,9,41,1665805058047,8796093022208,(467900221224908,2470693585135788)⟩,
  ⟨235918073,18,0,32,5356343787519,8796093022208,(117407932655743,192805230237696)⟩,
  ⟨270238371,18,1,33,6135560536063,8796093022208,(201731864159423,289207845356544)⟩,
  ⟨351512541,18,0,32,7980829900799,8796093022208,(174935137978495,192805230237696)⟩,
  ⟨241339754,20,1,36,4870612451327,70368744177664,(180159162163391,2602870608208896)⟩,
  ⟨264816690,20,0,35,5344413614079,70368744177664,(131789733986431,1735247072139264)⟩,
  ⟨808468732,20,0,35,16316159229951,70368744177664,(402345783816319,1735247072139264)⟩,
  ⟨1080294753,20,0,35,21802032037887,70368744177664,(537623808731263,1735247072139264)⟩,
  ⟨1576992923,20,1,36,31826175328255,70368744177664,(1177218910209215,2602870608208896)⟩,
  ⟨2368994050,20,2,37,47809992589311,70368744177664,(2652666875265311,3904305912313344)⟩,
  ⟨3479775070,20,0,35,70227284983807,70368744177664,(1731758781210751,1735247072139264)⟩,
  ⟨530773477,22,0,38,9521632116735,562949953421312,(264146852431999,15617223649253376)⟩,
  ⟨802599498,22,0,38,14397963501567,562949953421312,(399424877346943,15617223649253376)⟩,
  ⟨1346251540,22,0,38,24150626271231,562949953421312,(669980927176831,15617223649253376)⟩,
  ⟨16085390271,22,0,38,288558443134975,562949953421312,(8005119664601215,15617223649253376)⟩,
  ⟨17172694355,22,0,38,308063768674303,562949953421312,(8546231764260991,15617223649253376)⟩,
  ⟨3494448155,23,0,40,83583301582847,2251799813685248,(1739061047384191,46851670947760128)⟩]

theorem checked13125 : receipts13125.all (checked filing13125)=true := by decide +kernel

theorem original13125 (k : ℕ) (hit : ∃ c ∈ receipts13125, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing13125 k) (Nat.size (issuer filing13125 k)) (issuer filing13125 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing13125 k)) : Q P (buyer filing13125 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing13125 paths13125 c (List.all_eq_true.mp checked13125 c mem) k readout inv live below
#print axioms original13125

end CollatzConjecture.OneFamilyFundedIssuer13125
