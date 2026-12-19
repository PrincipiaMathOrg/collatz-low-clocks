import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer9252
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing9252 : Filing := ⟨610075,497664,4216834954,3439853568⟩

private def donor9251 : RequestRay := ⟨610075,497664,23137642,18874368⟩

private theorem member9251 : donor9251 ∈ paperRequests :=
  member numericGroup09 (numericGroup09[0]'(by decide))
    (List.mem_of_getElem? (i:=9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor9251 33 (by decide +kernel)

private def donor9253 : RequestRay := ⟨610075,497664,832955050,679477248⟩

private theorem member9253 : donor9253 ∈ paperRequests :=
  member numericGroup09 (numericGroup09[0]'(by decide))
    (List.mem_of_getElem? (i:=9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor9253 35 (by decide +kernel)

theorem paths9252 (j : ℕ) : Paths filing9252 j := by
  let B := buyer filing9252 j
  let N := issuer filing9252 j
  have up : 9*B-1=(37951514585+30958682112*j) := by dsimp[B,buyer,filing9252];omega

  have arm0_0 : Evidence B N (4216834954+3439853568*j) (5211848+4251528*j) := contact B N 4216834954 3439853568 16 5211848 4251528 j (by decide +kernel)

  have arm0_1 : Evidence B N (208238777+169869312*j) (5211848+4251528*j) := contact B N 208238777 169869312 18 5211848 4251528 j (by decide +kernel)

  have arm0_2 : Evidence B N (23137642+18874368*j) (208238777+169869312*j) := by
    have step := earlier filing9252 donor9251 j member9251 (by decide +kernel)
    have target : 9*parent donor9251 j-1=(208238777+169869312*j) := by dsimp[parent,donor9251];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (23137642+18874368*j) (610075+497664*j) := contact B N 23137642 18874368 10 610075 497664 j (by decide +kernel)

  have arm1_0 : Evidence B N (37951514585+30958682112*j) (140719880+114791256*j) := contact B N 37951514585 30958682112 16 140719880 114791256 j (by decide +kernel)

  have arm1_1 : Evidence B N (7496595449+6115295232*j) (140719880+114791256*j) := contact B N 7496595449 6115295232 20 140719880 114791256 j (by decide +kernel)

  have arm1_2 : Evidence B N (832955050+679477248*j) (7496595449+6115295232*j) := by
    have step := earlier filing9252 donor9253 j member9253 (by decide +kernel)
    have target : 9*parent donor9253 j-1=(7496595449+6115295232*j) := by dsimp[parent,donor9253];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (832955050+679477248*j) (10724+8748*j) := contact B N 832955050 679477248 21 10724 8748 j (by decide +kernel)

  have arm1_4 : Evidence B N (10724+8748*j) 1 := interval filing9252 10724 8748 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4)⟩

def receipts9252 : List Receipt := [
  ⟨193743,12,0,22,3131580415,8589934592,(96419526427,264479053824)⟩,
  ⟨4421069,14,0,25,63519883263,68719476736,(2200207492891,2380311484416)⟩,
  ⟨4493675,14,1,26,64563052543,68719476736,(3354511327913,3570467226624)⟩,
  ⟨15593431,16,0,28,199145947135,549755813888,(7760289855259,21422803359744)⟩,
  ⟨13183795,17,0,30,224496189439,2199023255552,(6561100764955,64268410079232)⟩,
  ⟨14095916,17,4,34,240027959295,2199023255552,(11837864053631,108452942008704)⟩,
  ⟨27641611,17,2,32,470686629887,2199023255552,(30951529440254,144603922678272)⟩,
  ⟨61049788,17,0,30,1039567421439,2199023255552,(30382282305307,64268410079232)⟩,
  ⟨88141178,17,0,30,1500884762623,2199023255552,(43864691818267,64268410079232)⟩,
  ⟨108915781,17,1,31,1854638653439,2199023255552,(81305195768489,96402615118848)⟩,
  ⟨173029802,19,0,33,2619008352255,17592186044416,(86110703992603,578415690713088)⟩,
  ⟨201033313,19,4,37,3042874228735,17592186044416,(168829385553407,976076478078336)⟩,
  ⟨421378887,19,0,33,6378062086143,17592186044416,(209705103030043,578415690713088)⟩,
  ⟨444855823,19,0,33,6733412958207,17592186044416,(221388728907547,578415690713088)⟩,
  ⟨716681844,19,0,33,10847817564159,17592186044416,(356666753822491,578415690713088)⟩,
  ⟨744685355,19,2,35,11271683440639,17592186044416,(833856959521790,1301435304104448)⟩,
  ⟨791639227,19,0,33,11982385184767,17592186044416,(393970344875803,578415690713088)⟩,
  ⟨941553993,19,1,34,14251520425983,17592186044416,(702866290473641,867623536069632)⟩,
  ⟨5972598669,21,0,36,80357567234047,140737488355328,(2972347344619291,5205741216417792)⟩,
  ⟨6244424690,21,0,36,84014815772671,140737488355328,(3107625369534235,5205741216417792)⟩,
  ⟨6516250711,21,0,36,87672064311295,140737488355328,(3242903394449179,5205741216417792)⟩,
  ⟨7603554795,21,0,36,102301058465791,140737488355328,(3784015494108955,5205741216417792)⟩,
  ⟨8383817454,21,0,36,112799002918911,140737488355328,(4172324130037531,5205741216417792)⟩,
  ⟨63658061998,23,0,39,761314913812479,1125899906842624,(31680325766782747,46851670947760128)⟩]

theorem checked9252 : receipts9252.all (checked filing9252)=true := by decide +kernel

theorem original9252 (k : ℕ) (hit : ∃ c ∈ receipts9252, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing9252 k) (Nat.size (issuer filing9252 k)) (issuer filing9252 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing9252 k)) : Q P (buyer filing9252 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing9252 paths9252 c (List.all_eq_true.mp checked9252 c mem) k readout inv live below
#print axioms original9252

end CollatzConjecture.OneFamilyFundedIssuer9252
