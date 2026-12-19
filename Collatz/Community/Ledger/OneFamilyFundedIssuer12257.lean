import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12257
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12257 : Filing := ⟨891903,497664,12329670538,6879707136⟩

private def donor12256 : RequestRay := ⟨891903,497664,608872618,339738624⟩

private theorem member12256 : donor12256 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[15]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=15) (by decide)) donor12256 30 (by decide +kernel)

private def donor12258 : RequestRay := ⟨891903,497664,4228282,2359296⟩

private theorem member12258 : donor12258 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[15]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=15) (by decide)) donor12258 32 (by decide +kernel)

theorem paths12257 (j : ℕ) : Paths filing12257 j := by
  let B := buyer filing12257 j
  let N := issuer filing12257 j
  have up : 9*B-1=(110967034841+61917364224*j) := by dsimp[B,buyer,filing12257];omega

  have arm0_0 : Evidence B N (12329670538+6879707136*j) (108366245+60466176*j) := contact B N 12329670538 6879707136 10 108366245 60466176 j (by decide +kernel)

  have arm0_1 : Evidence B N (38054537+21233664*j) (108366245+60466176*j) := contact B N 38054537 21233664 8 108366245 60466176 j (by decide +kernel)

  have arm0_2 : Evidence B N (4228282+2359296*j) (38054537+21233664*j) := by
    have step := earlier filing12257 donor12258 j member12258 (by decide +kernel)
    have target : 9*parent donor12258 j-1=(38054537+21233664*j) := by dsimp[parent,donor12258];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (4228282+2359296*j) (55744+31104*j) := contact B N 4228282 2359296 11 55744 31104 j (by decide +kernel)

  have arm0_4 : Evidence B N (55744+31104*j) 1 := interval filing12257 55744 31104 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (110967034841+61917364224*j) (308589815+172186884*j) := contact B N 110967034841 61917364224 18 308589815 172186884 j (by decide +kernel)

  have arm1_1 : Evidence B N (5479853561+3057647616*j) (308589815+172186884*j) := contact B N 5479853561 3057647616 20 308589815 172186884 j (by decide +kernel)

  have arm1_2 : Evidence B N (608872618+339738624*j) (5479853561+3057647616*j) := by
    have step := earlier filing12257 donor12256 j member12256 (by decide +kernel)
    have target : 9*parent donor12256 j-1=(5479853561+3057647616*j) := by dsimp[parent,donor12256];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (608872618+339738624*j) (1337855+746496*j) := contact B N 608872618 339738624 12 1337855 746496 j (by decide +kernel)

  have arm1_4 : Evidence B N (891903+497664*j) (1337855+746496*j) := contact B N 891903 497664 1 1337855 746496 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨((((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3).join arm0_4),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip)⟩

def receipts12257 : List Receipt := [
  ⟨1641326,14,1,27,47163670527,137438953472,(1225244631551,3570467226624)⟩,
  ⟨5621083,16,1,30,143575351295,1099511627776,(4196117313023,32134205039616)⟩,
  ⟨63418317,17,1,32,2159798386687,4398046511104,(47341521305087,96402615118848)⟩,
  ⟨97738615,17,2,33,3328623509503,4398046511104,(109442229721343,144603922678272)⟩,
  ⟨105862629,19,1,35,3204709351423,35184372088832,(79026030435839,867623536069632)⟩,
  ⟨279254331,19,1,35,8453681577983,35184372088832,(208462242412031,867623536069632)⟩,
  ⟨897863756,19,1,35,27180435243007,35184372088832,(670251703736831,867623536069632)⟩,
  ⟨996298075,19,1,35,30160272228351,35184372088832,(743732529133055,867623536069632)⟩,
  ⟨1134474373,19,4,38,34343191838719,35184372088832,(2858221967236415,2928229434235008)⟩,
  ⟨793560203,21,2,39,21353709174783,281474976710656,(888584277954815,11712917736940032)⟩,
  ⟨1845648883,21,5,42,49664095158271,281474976710656,(6974958143877983,39531097362172608)⟩,
  ⟨2696342350,21,1,38,72555188715519,281474976710656,(2012808780243455,7808611824626688)⟩,
  ⟨4563909093,21,1,38,122809065930751,281474976710656,(3406939883625983,7808611824626688)⟩,
  ⟨5379387156,21,1,38,144752557162495,281474976710656,(4015690995743231,7808611824626688)⟩,
  ⟨7229346197,21,2,39,194532633214975,281474976710656,(8095017030020351,11712917736940032)⟩,
  ⟨8062431962,21,1,38,216949925609471,281474976710656,(6018573211243007,7808611824626688)⟩,
  ⟨8588476302,21,1,38,231105118601215,281474976710656,(6411263206875647,7808611824626688)⟩,
  ⟨8860302323,21,1,38,238419615678463,281474976710656,(6614180244248063,7808611824626688)⟩,
  ⟨23345222735,23,1,41,558391684497407,2251799813685248,(17427115392124415,70277506421640192)⟩,
  ⟨40504384102,23,1,41,968819682050047,2251799813685248,(30236360715944447,70277506421640192)⟩,
  ⟨41048036144,23,1,41,981823232409599,2251799813685248,(30642194790689279,70277506421640192)⟩,
  ⟨88255538568,23,1,41,2110974026842111,2251799813685248,(65882406520195583,70277506421640192)⟩,
  ⟨88527364589,23,1,41,2117475802021887,2251799813685248,(66085323557567999,70277506421640192)⟩]

theorem checked12257 : receipts12257.all (checked filing12257)=true := by decide +kernel

theorem original12257 (k : ℕ) (hit : ∃ c ∈ receipts12257, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12257 k) (Nat.size (issuer filing12257 k)) (issuer filing12257 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12257 k)) : Q P (buyer filing12257 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12257 paths12257 c (List.all_eq_true.mp checked12257 c mem) k readout inv live below
#print axioms original12257

end CollatzConjecture.OneFamilyFundedIssuer12257
