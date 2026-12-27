import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12260
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12260 : Filing := ⟨643071,497664,8889816970,6879707136⟩

private def donor12259 : RequestRay := ⟨643071,497664,439003306,339738624⟩

private theorem member12259 : donor12259 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[15]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=15) (by decide)) donor12259 33 (by decide +kernel)

private def donor12261 : RequestRay := ⟨643071,497664,3048634,2359296⟩

private theorem member12261 : donor12261 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[15]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=15) (by decide)) donor12261 35 (by decide +kernel)

theorem paths12260 (j : ℕ) : Paths filing12260 j := by
  let B := buyer filing12260 j
  let N := issuer filing12260 j
  have up : 9*B-1=(80008352729+61917364224*j) := by dsimp[B,buyer,filing12260];omega

  have arm0_0 : Evidence B N (8889816970+6879707136*j) (78133157+60466176*j) := contact B N 8889816970 6879707136 10 78133157 60466176 j (by decide +kernel)

  have arm0_1 : Evidence B N (27437705+21233664*j) (78133157+60466176*j) := contact B N 27437705 21233664 8 78133157 60466176 j (by decide +kernel)

  have arm0_2 : Evidence B N (3048634+2359296*j) (27437705+21233664*j) := by
    have step := earlier filing12260 donor12261 j member12261 (by decide +kernel)
    have target : 9*parent donor12261 j-1=(27437705+21233664*j) := by dsimp[parent,donor12261];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (3048634+2359296*j) (40192+31104*j) := contact B N 3048634 2359296 11 40192 31104 j (by decide +kernel)

  have arm0_4 : Evidence B N (40192+31104*j) 1 := interval filing12260 40192 31104 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (80008352729+61917364224*j) (222496373+172186884*j) := contact B N 80008352729 61917364224 18 222496373 172186884 j (by decide +kernel)

  have arm1_1 : Evidence B N (3951029753+3057647616*j) (222496373+172186884*j) := contact B N 3951029753 3057647616 20 222496373 172186884 j (by decide +kernel)

  have arm1_2 : Evidence B N (439003306+339738624*j) (3951029753+3057647616*j) := by
    have step := earlier filing12260 donor12259 j member12259 (by decide +kernel)
    have target : 9*parent donor12259 j-1=(3951029753+3057647616*j) := by dsimp[parent,donor12259];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (439003306+339738624*j) (964607+746496*j) := contact B N 439003306 339738624 12 964607 746496 j (by decide +kernel)

  have arm1_4 : Evidence B N (643071+497664*j) (964607+746496*j) := contact B N 643071 497664 1 964607 746496 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨((((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3).join arm0_4),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip)⟩

def receipts12260 : List Receipt := [
  ⟨4032811,14,1,27,115883147263,137438953472,(3010478244863,3570467226624)⟩,
  ⟨27144444,16,1,30,693331165183,1099511627776,(20263219832831,32134205039616)⟩,
  ⟨33168534,17,2,33,1129600253951,4398046511104,(37140268382207,144603922678272)⟩,
  ⟨127988399,17,1,32,4358821642239,4398046511104,(95542828864511,96402615118848)⟩,
  ⟨316733023,19,1,35,9588249198591,35184372088832,(236439935702015,867623536069632)⟩,
  ⟨415167342,19,1,35,12568086183935,35184372088832,(309920761098239,867623536069632)⟩,
  ⟨553343640,19,4,38,16751005794303,35184372088832,(1394107250118911,2928229434235008)⟩,
  ⟨686993363,19,1,35,20796895395839,35184372088832,(512837798470655,867623536069632)⟩,
  ⟨860385065,19,1,35,26045867622399,35184372088832,(642274010446847,867623536069632)⟩,
  ⟨149210555,21,1,38,4015068807167,281474976710656,(111385083429887,7808611824626688)⟩,
  ⟨1999169596,21,2,39,53795144859647,281474976710656,(2238558161550335,11712917736940032)⟩,
  ⟨2832255361,21,1,38,76212437254143,281474976710656,(2114267298929663,7808611824626688)⟩,
  ⟨3358299701,21,1,38,90367630245887,281474976710656,(2506957294562303,7808611824626688)⟩,
  ⟨3630125722,21,1,38,97682127323135,281474976710656,(2709874331934719,7808611824626688)⟩,
  ⟨6023736805,21,2,39,162091197530111,281474976710656,(6745043146424831,11712917736940032)⟩,
  ⟨7075825485,21,5,42,190401583513599,281474976710656,(26740506824964287,39531097362172608)⟩,
  ⟨7926518952,21,1,38,213292677070847,281474976710656,(5917114692556799,7808611824626688)⟩,
  ⟨9794085695,21,1,38,263546554286079,281474976710656,(7311245795939327,7808611824626688)⟩,
  ⟨41183949155,23,1,41,985074119999487,2251799813685248,(30743653309375487,70277506421640192)⟩,
  ⟨41455775176,23,1,41,991575895179263,2251799813685248,(30946570346747903,70277506421640192)⟩,
  ⟨70416812149,23,1,41,1684291591340031,2251799813685248,(52565868602944511,70277506421640192)⟩,
  ⟨87575973516,23,1,41,2094719588892671,2251799813685248,(65375113926764543,70277506421640192)⟩,
  ⟨88119625558,23,1,41,2107723139252223,2251799813685248,(65780948001509375,70277506421640192)⟩]

theorem checked12260 : receipts12260.all (checked filing12260)=true := by decide +kernel

theorem original12260 (k : ℕ) (hit : ∃ c ∈ receipts12260, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12260 k) (Nat.size (issuer filing12260 k)) (issuer filing12260 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12260 k)) : Q P (buyer filing12260 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12260 paths12260 c (List.all_eq_true.mp checked12260 c mem) k readout inv live below
#print axioms original12260

end CollatzConjecture.OneFamilyFundedIssuer12260
