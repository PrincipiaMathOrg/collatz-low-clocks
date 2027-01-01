import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314ExceptionalOwnerSieve
import Collatz.Community.Ledger.Row314ExceptionalMiddleOwner

/-! Certified projection from terminal hits to the physical caller.
Use the original recursive graph, including rebased dependencies. Each
admissible starting parameter either misses the companion-five phase
or puts the physical caller in one of the displayed congruences. -/
namespace CollatzConjecture.ExceptionalForm22Audit
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Edge Claim)
open Row314CheckedSegments (Segment ofList append)
open Row314CompFiveData
open Row314CompFiveGraph
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
set_option maxRecDepth 50000
set_option maxHeartbeats 46000000

def targets : List Ray :=
  [(7037861819407215174034,7083549724304467820544)]

def owners : List Ray :=
  Row314ExceptionalMiddleOwner.phase :: Row314ExceptionalOwnerSieve.phases

private def bad : ℕ → List Ray
  | 4 => [(97852166706631711,144115188075855872)]
  | 36 => [(55151370239711453,144115188075855872)]
  | 37 => [(23125772889521259,144115188075855872)]
  | 66 => [(136994563467975281,144115188075855872)]
  | 87 => [(149406885273494337,576460752303423488)]
  | 138 => [(393786033559214256,1152921504606846976)]
  | 139 => [(75902326527696777,1152921504606846976)]
  | 192 => [(393791133821517208,576460752303423488)]
  | 217 => [(90735367295478335,144115188075855872)]
  | 219 => [(19567373183944571,144115188075855872)]
  | 220 => [(1775374656061130,144115188075855872)]
  | 221 => [(128098564204033561,144115188075855872)]
  | 227 => [(117423365087303496,144115188075855872)]
  | 230 => [(65826569356441517,144115188075855872)]
  | 234 => [(138773763320763625,144115188075855872)]
  | 236 => [(85397767737113302,144115188075855872)]
  | 237 => [(49813770681346420,144115188075855872)]
  | 238 => [(32021772153462979,144115188075855872)]
  | 239 => [(14229773625579538,144115188075855872)]
  | 243 => [(142332163026340313,144115188075855872)]
  | 722 => [(107936849336917137,144115188075855872)]
  | 724 => [(78679746245892637,144115188075855872)]
  | 726 => [(82238145951469325,144115188075855872)]
  | 727 => [(86586451103457008,144115188075855872)]
  | 730 => [(53770948306855820,144115188075855872)]
  | 731 => [(5732552281570529,144115188075855872)]
  | 732 => [(101809344332141110,144115188075855872)]
  | 798 => [(77295924138168369,144115188075855872)]
  | 812 => [(73935213305123719,144115188075855872)]
  | 813 => [(45664854489325093,144115188075855872)]
  | 814 => [(86389612274642128,144115188075855872)]
  | 888 => [(78283518457111402,144115188075855872)]
  | 889 => [(30245122431826111,144115188075855872)]
  | 890 => [(36769705269100532,144115188075855872)]
  | 892 => [(127508897761306081,144115188075855872)]
  | 894 => [(111496099086210984,144115188075855872)]
  | 895 => [(63457703060925693,144115188075855872)]
  | 896 => [(40920321548556176,144115188075855872)]
  | 897 => [(88958717573841466,144115188075855872)]
  | 898 => [(58709769945288141,144115188075855872)]
  | 899 => [(106748165970573431,144115188075855872)]
  | 920 => [(74132052133938599,144115188075855872)]
  | 930 => [(111495249042493825,144115188075855872)]
  | 931 => [(63456853017208534,144115188075855872)]
  | 933 => [(47444054342113437,144115188075855872)]
  | 1040 => [(80063568353616905,144115188075855872)]
  | 1042 => [(112088315660089940,144115188075855872)]
  | 1043 => [(64049919634804649,144115188075855872)]
  | 1044 => [(16011523609519358,144115188075855872)]
  | 1045 => [(112085765528938464,144115188075855872)]
  | 1046 => [(16008973478367882,144115188075855872)]
  | 1104 => [(18679685855914006,72057594037927936)]
  | 1785 => [(17788173331156227,144115188075855872)]
  | 1789 => [(87772584338649237,144115188075855872)]
  | 1790 => [(98447783455379302,144115188075855872)]
  | 1791 => [(141148579922299560,144115188075855872)]
  | 1809 => [(33800972006251323,144115188075855872)]
  | 1827 => [(87772584338649237,144115188075855872)]
  | 1828 => [(50409387430094011,144115188075855872)]
  | 1829 => [(93110183897014269,144115188075855872)]
  | 1965 => [(144705704562300510,288230376151711744)]
  | 1977 => [(51002454047690126,144115188075855872)]
  | 1979 => [(2964058022404835,144115188075855872)]
  | 1981 => [(99040850072975416,144115188075855872)]
  | 1984 => [(142334713157491789,144115188075855872)]
  | 1985 => [(34989655372595029,144115188075855872)]
  | 1986 => [(131066447423165610,144115188075855872)]
  | 1987 => [(149406885273494337,576460752303423488)]
  | 2000 => [(114460582130474399,144115188075855872)]
  | 2032 => [(133438713893550069,144115188075855872)]
  | 2033 => [(123356581394416119,144115188075855872)]
  | 2038 => [(33210455519806685,144115188075855872)]
  | 2042 => [(129287247570377266,144115188075855872)]
  | 2044 => [(81248851545091975,144115188075855872)]
  | 2046 => [(109716049189705481,144115188075855872)]
  | 2082 => [(94293767001055023,144115188075855872)]
  | 2083 => [(67605769209229861,144115188075855872)]
  | 2084 => [(142332163026340313,144115188075855872)]
  | 2091 => [(53372170386923109,144115188075855872)]
  | 2092 => [(21346573036732915,144115188075855872)]
  | 2093 => [(5333774361637818,144115188075855872)]
  | 2095 => [(101410566412208399,144115188075855872)]
  | 2096 => [(69384969062018205,144115188075855872)]
  | 2114 => [(1081743309970707308,1152921504606846976)]
  | 2145 => [(14228498560003800,576460752303423488)]
  | 2167 => [(17788173331156227,144115188075855872)]
  | 2168 => [(37359371711828012,144115188075855872)]
  | 2170 => [(3554574508849474,144115188075855872)]
  | 2173 => [(40917771417404700,144115188075855872)]
  | 2177 => [(42696971270193044,144115188075855872)]
  | 2178 => [(10671373920002850,144115188075855872)]
  | 2180 => [(122760964645668528,144115188075855872)]
  | 3252 => [(23721389638268850,144115188075855872)]
  | 3381 => [(126319364351245217,144115188075855872)]
  | 3382 => [(110306565676150120,144115188075855872)]
  | 3383 => [(99631366559420055,144115188075855872)]
  | 3384 => [(51592970534134764,144115188075855872)]
  | 3391 => [(133436163762398593,144115188075855872)]
  | 3408 => [(137581254757692706,1152921504606846976)]
  | 3474 => [(131656963909610249,144115188075855872)]
  | 3477 => [(8892174067214506,144115188075855872)]
  | 3815 => [(11860057286346556,144115188075855872)]
  | 3823 => [(41909615954933526,144115188075855872)]
  | 3824 => [(137986408005504107,144115188075855872)]
  | 3825 => [(89948011980218816,144115188075855872)]
  | 3866 => [(64047369503653173,144115188075855872)]
  | 4332 => [(46255370975769732,144115188075855872)]
  | 4334 => [(74722568620383238,144115188075855872)]
  | 4687 => [(3876534340718211367,4611686018427387904)]
  | 4815 => [(78280968325959926,144115188075855872)]
  | _ => []

private def projectsWith (os : List Ray) (f : Form) (r : Ray) : Bool :=
  let a := value f (r.1 % r.2)
  let d := f.slope * r.2
  disjoint a d (2098,2304) || os.any (fun p => decide (In p a ∧ p.2 ∣ d))

private def projects (f : Form) (r : Ray) : Bool := projectsWith owners f r

private def ownerCheck (i : ℕ) : Bool :=
  (bad i).all fun r =>
    match header i with
    | none => false
    | some q => projects q.form r

private def edgeCheck (i : ℕ) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => targets.all fun t => pull e.gate.form.constant e.gate.form.slope t (bad i)
  | some _ => Row314GraphModularAvoid.edge header (0,1) bad i n e

private def nodeCheck (i : ℕ) (n : Node) : Bool :=
  n.edges.all (edgeCheck i n) && ownerCheck i

-- The same ordered segment assembly as Row314DirectFullAudit, with a new node check.
private def chunk : ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => nodeCheck start n && chunk (start+1) ns

private def Checks {start count : ℕ} (segment : Segment header start count) : Prop :=
  ∀ k n, segment.get k = some n → nodeCheck (start+k) n = true

private theorem get_checked {start : ℕ} {ns : List Node} (ok : chunk start ns = true)
    {k : ℕ} {n : Node} (hit : ns[k]? = some n) : nodeCheck (start+k) n=true := by
  induction ns generalizing start k with
  | nil => simp at hit
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have eq : a=n := Option.some.inj hit
      simpa only [Nat.add_zero,eq] using head
    | succ k =>
      have next := ih tail (show rest[k]?=some n from hit)
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using next

private theorem ofList_checks {start : ℕ} {ns : List Node}
    {ok : Row314EnvelopeFootprintBatch.check header start ns=true}
    (audit : chunk start ns=true) : Checks (ofList ok) := by
  intro k n hit
  exact get_checked audit (show ns[k]?=some n from hit)

private theorem append_checks {start a b : ℕ}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left) (hi : Checks right) : Checks (append left right) := by
  intro k n hit
  change (if k<a then left.get k else right.get (k-a))=some n at hit
  split at hit
  · exact lo _ _ hit
  · have eq : start+a+(k-a)=start+k := by omega
    exact eq ▸ hi _ _ hit

-- BEGIN checked graph segments
private theorem part0_audit : Checks part0 := by
  change Checks ((append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part1_audit : Checks part1 := by
  change Checks ((append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part2_audit : Checks part2 := by
  change Checks ((append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part3_audit : Checks part3 := by
  change Checks ((append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part4_audit : Checks part4 := by
  change Checks ((append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part5_audit : Checks part5 := by
  change Checks ((append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part6_audit : Checks part6 := by
  change Checks ((append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part7_audit : Checks part7 := by
  change Checks ((append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part8_audit : Checks part8 := by
  change Checks ((append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part9_audit : Checks part9 := by
  change Checks ((append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part10_audit : Checks part10 := by
  change Checks ((append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part11_audit : Checks part11 := by
  change Checks ((append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part12_audit : Checks part12 := by
  change Checks ((append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part13_audit : Checks part13 := by
  change Checks ((append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part14_audit : Checks part14 := by
  change Checks ((append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part15_audit : Checks part15 := by
  change Checks ((append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part16_audit : Checks part16 := by
  change Checks ((append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part17_audit : Checks part17 := by
  change Checks ((append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part18_audit : Checks part18 := by
  change Checks ((append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part19_audit : Checks part19 := by
  change Checks ((append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part20_audit : Checks part20 := by
  change Checks ((append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part21_audit : Checks part21 := by
  change Checks ((append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part22_audit : Checks part22 := by
  change Checks ((append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part23_audit : Checks part23 := by
  change Checks ((append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part24_audit : Checks part24 := by
  change Checks ((append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part25_audit : Checks part25 := by
  change Checks ((append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem audit : ∀ i n, book.get i=some n → nodeCheck i n=true := by
  have assembled : Checks book :=
    (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
  change ∀ i n, book.get i=some n → nodeCheck (0+i) n=true at assembled
  simpa only [Nat.zero_add] using assembled


private theorem backward {i u c : ℕ} (term : Used i u c) {t : Ray}
    (memT : t ∈ targets) : In t c → ∃ r ∈ bad i, In r u := by
  induction term with
  | primitive hit mem bare =>
    intro inside
    have eok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (audit _ _ hit)).1 _ mem
    simp only [edgeCheck,bare] at eok
    exact pull_sound (List.all_eq_true.mp eok t memT) inside
  | via hit mem ref dep member index _ ih =>
    intro target
    obtain ⟨r,hr,pulled⟩ := ih target
    have eok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (audit _ _ hit)).1 _ mem
    simp only [edgeCheck,ref,Row314GraphModularAvoid.edge] at eok
    split at eok
    · rename_i empty
      have z := List.isEmpty_iff.mp (List.all_eq_true.mp empty _ member)
      rw [z] at hr
      contradiction
    · simp only [dep] at eok
      have child := List.all_eq_true.mp eok _ member
      simp only [index,eq_self,true_and,ite_true] at child
      exact pull_sound (List.all_eq_true.mp child _ hr) pulled


private theorem project_of {os : List Ray} {f : Form} {r : Ray} {u : ℕ}
    (ok : projectsWith os f r = true)
    (phase : In r u) (five : In (2098,2304) (value f u)) :
    ∃ p ∈ os, In p (value f u) := by
  let a := value f (r.1 % r.2)
  let d := f.slope * r.2
  have splitValue : value f u = a + d * (u / r.2) := by
    have e : u = r.1 % r.2 + r.2 * (u / r.2) := by
      rw [← (show u % r.2 = r.1 % r.2 from phase), Nat.mod_add_div]
    change f.constant + f.slope * u = f.constant + f.slope * (r.1 % r.2) +
      f.slope * r.2 * (u / r.2)
    rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ← e]
  rw [splitValue] at five ⊢
  rcases Bool.or_eq_true_iff.mp ok with miss|contained
  · exact (disjoint_sound miss _ five).elim
  obtain ⟨p,mem,yes⟩ := List.any_eq_true.mp contained
  obtain ⟨seed,step⟩ : In p a ∧ p.2 ∣ d := of_decide_eq_true yes
  have zero : Nat.ModEq p.2 (d * (u / r.2)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left step _)
  have same : Nat.ModEq p.2 (a + d * (u / r.2)) a := by
    simpa only [Nat.add_zero] using zero.add_left a
  exact ⟨p,mem,same.trans (show Nat.ModEq p.2 a p.1 from seed)⟩

theorem physical_full {i u c : ℕ} {q : Claim} {t : Ray} (memT : t ∈ targets)
    (target : In t c) (term : Used i u c) (hdr : header i = some q)
    (five : In (2098,2304) (value q.form u)) :
    ∃ r ∈ bad i, In r u ∧ ∃ p ∈ owners, In p (value q.form u) := by
  obtain ⟨r,mem,phase⟩ := backward term memT target
  have checked : ownerCheck i = true := by
    cases term with
    | primitive hit _ _ => exact (Bool.and_eq_true_iff.mp (audit _ _ hit)).2
    | via hit _ _ _ _ _ _ => exact (Bool.and_eq_true_iff.mp (audit _ _ hit)).2
  have ok := List.all_eq_true.mp checked r mem
  simp only [hdr] at ok
  exact ⟨r,mem,phase,project_of ok phase five⟩

theorem discounted_owner_full {c : ℕ} {t : Ray} (memT : t ∈ targets) (target : In t c)
    (discount : Row314BatchPointed.Discounted c) :
    ∃ h i z r, Row314BatchPointed.Residual h ∧ h % 8 = 7 ∧
      Row314TwoFamilyIndependentPointed.Keep (parent h) ∧
      (∃ q : Claim, header i = some q ∧ value q.form z = parent h) ∧
      r ∈ bad i ∧ In r z ∧ ∃ p ∈ owners, In p (parent h) := by
  obtain ⟨_,h,_,res,five,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩ := discount
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have phys : value d.form z = parent h := addr.trans (by unfold parent; omega)
  have held : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,held⟩
    · omega
    · exact held
  have idx : In (2098,2304) (value d.form z) := by
    rw [phys]
    change (82 + 288*h) % 2304 = 2098 % 2304
    omega
  obtain ⟨r,mem,phase,proj⟩ := physical_full memT target used hdr idx
  rw [phys] at proj
  exact ⟨h,i,z,r,res,five,held,⟨d,hdr,phys⟩,mem,phase,proj⟩

/-! Classification of bad rays: every bad ray either projects into a sieve
phase, or is one of the two residual rays at nodes 2145 and 2178. -/
private def headerForm (i : ℕ) : Form :=
  match header i with
  | some q => q.form
  | none => ⟨0,1⟩

private def classify (i : ℕ) : Bool :=
  (bad i).all fun r =>
    decide ((i = 2145 ∧ r = (14228498560003800,576460752303423488)) ∨
      (i = 2178 ∧ r = (10671373920002850,144115188075855872))) ||
    projectsWith Row314ExceptionalOwnerSieve.phases (headerForm i) r

private theorem classify_0 : ∀ i, i < 375 → classify i = true := by decide +kernel
private theorem classify_1 : ∀ i, i < 750 → 375 ≤ i → classify i = true := by decide +kernel
private theorem classify_2 : ∀ i, i < 1125 → 750 ≤ i → classify i = true := by decide +kernel
private theorem classify_3 : ∀ i, i < 1500 → 1125 ≤ i → classify i = true := by decide +kernel
private theorem classify_4 : ∀ i, i < 1875 → 1500 ≤ i → classify i = true := by decide +kernel
private theorem classify_5 : ∀ i, i < 2250 → 1875 ≤ i → classify i = true := by decide +kernel
private theorem classify_6 : ∀ i, i < 2625 → 2250 ≤ i → classify i = true := by decide +kernel
private theorem classify_7 : ∀ i, i < 3000 → 2625 ≤ i → classify i = true := by decide +kernel
private theorem classify_8 : ∀ i, i < 3375 → 3000 ≤ i → classify i = true := by decide +kernel
private theorem classify_9 : ∀ i, i < 3750 → 3375 ≤ i → classify i = true := by decide +kernel
private theorem classify_10 : ∀ i, i < 4125 → 3750 ≤ i → classify i = true := by decide +kernel
private theorem classify_11 : ∀ i, i < 4500 → 4125 ≤ i → classify i = true := by decide +kernel
private theorem classify_12 : ∀ i, i < 4865 → 4500 ≤ i → classify i = true := by decide +kernel

private theorem classify_all {i : ℕ} (hi : i < 4865) : classify i = true := by
  rcases lt_or_ge i 375 with h|h
  · exact classify_0 i h
  rcases lt_or_ge i 750 with h2|h2
  · exact classify_1 i h2 h
  rcases lt_or_ge i 1125 with h3|h3
  · exact classify_2 i h3 h2
  rcases lt_or_ge i 1500 with h4|h4
  · exact classify_3 i h4 h3
  rcases lt_or_ge i 1875 with h5|h5
  · exact classify_4 i h5 h4
  rcases lt_or_ge i 2250 with h6|h6
  · exact classify_5 i h6 h5
  rcases lt_or_ge i 2625 with h7|h7
  · exact classify_6 i h7 h6
  rcases lt_or_ge i 3000 with h8|h8
  · exact classify_7 i h8 h7
  rcases lt_or_ge i 3375 with h9|h9
  · exact classify_8 i h9 h8
  rcases lt_or_ge i 3750 with h10|h10
  · exact classify_9 i h10 h9
  rcases lt_or_ge i 4125 with h11|h11
  · exact classify_10 i h11 h10
  rcases lt_or_ge i 4500 with h12|h12
  · exact classify_11 i h12 h11
  exact classify_12 i hi h12

private theorem header2145_form :
    (header 2145).map (fun q : Claim => q.form) = some ⟨988210,1119744⟩ := by
  decide +kernel

private theorem header2178_form :
    (header 2178).map (fun q : Claim => q.form) = some ⟨988210,1492992⟩ := by
  decide +kernel

private theorem residual2145 {q : ℕ}
    (sole : (15932275891572896015410 + 645488468627244630147072 * q) % 626913312768
      = 740957987890 % 626913312768) :
    ∃ t, 15932275891572896015410 + 645488468627244630147072 * q
      = 711989713171742399948235826 + 1411683280887784006131646464 * t := by
  have hmod : Nat.ModEq 626913312768 (645488468627244630147072 * q) (645488468627244630147072 * 1103) := by
    have hB : Nat.ModEq 626913312768
        (15932275891572896015410 + 645488468627244630147072 * q)
        (15932275891572896015410 + 645488468627244630147072 * 1103) := by
      have e : 15932275891572896015410 + 645488468627244630147072 * 1103
          = 711989713171742399948235826 := by norm_num
      rw [e]
      exact sole.trans (by decide)
    exact Nat.ModEq.add_left_cancel' _ hB
  have hsmall : Nat.ModEq 2187 (2251799813685248 * q) (2251799813685248 * 1103) := by
    have e1 : 645488468627244630147072 * q = 286654464 * (2251799813685248 * q) := by ring
    have e2 : 645488468627244630147072 * 1103 = 286654464 * (2251799813685248 * 1103) := by ring
    rw [e1, e2, show 626913312768 = 286654464 * 2187 by norm_num] at hmod
    unfold Nat.ModEq at hmod ⊢
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
    exact Nat.mul_left_cancel (by norm_num) hmod
  have hq : q % 2187 = 1103 := by
    have hinv : Nat.ModEq 2187 (575 * 2251799813685248) 1 := by decide
    have h1 := hsmall.mul_left 575
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h1
    have hqmod : Nat.ModEq 2187 q 1103 := by
      simpa using (hinv.mul_right q).symm.trans (h1.trans (hinv.mul_right 1103))
    exact hqmod
  refine ⟨q / 2187, ?_⟩
  have hdiv : q = 1103 + 2187 * (q / 2187) := by
    have h := Nat.mod_add_div q 2187
    clear sole hmod hsmall
    omega
  conv_lhs => rw [hdiv]
  ring

private theorem residual2178 {q : ℕ}
    (sole : (15932275891572896015410 + 215162822875748210049024 * q) % 626913312768
      = 740957987890 % 626913312768) :
    ∃ t, 15932275891572896015410 + 215162822875748210049024 * q
      = 711989713171742399948235826 + 1411683280887784006131646464 * t := by
  have hmod : Nat.ModEq 626913312768 (215162822875748210049024 * q) (215162822875748210049024 * 3309) := by
    have hB : Nat.ModEq 626913312768
        (15932275891572896015410 + 215162822875748210049024 * q)
        (15932275891572896015410 + 215162822875748210049024 * 3309) := by
      have e : 15932275891572896015410 + 215162822875748210049024 * 3309
          = 711989713171742399948235826 := by norm_num
      rw [e]
      exact sole.trans (by decide)
    exact Nat.ModEq.add_left_cancel' _ hB
  have hsmall : Nat.ModEq 6561 (2251799813685248 * q) (2251799813685248 * 3309) := by
    have e1 : 215162822875748210049024 * q = 95551488 * (2251799813685248 * q) := by ring
    have e2 : 215162822875748210049024 * 3309 = 95551488 * (2251799813685248 * 3309) := by ring
    rw [e1, e2, show 626913312768 = 95551488 * 6561 by norm_num] at hmod
    unfold Nat.ModEq at hmod ⊢
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
    exact Nat.mul_left_cancel (by norm_num) hmod
  have hq : q % 6561 = 3309 := by
    have hinv : Nat.ModEq 6561 (2762 * 2251799813685248) 1 := by decide
    have h1 := hsmall.mul_left 2762
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h1
    have hqmod : Nat.ModEq 6561 q 3309 := by
      simpa using (hinv.mul_right q).symm.trans (h1.trans (hinv.mul_right 3309))
    exact hqmod
  refine ⟨q / 6561, ?_⟩
  have hdiv : q = 3309 + 6561 * (q / 6561) := by
    have h := Nat.mod_add_div q 6561
    clear sole hmod hsmall
    omega
  conv_lhs => rw [hdiv]
  ring

theorem not_discounted_form22 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (7037861819407215174034 + 7083549724304467820544 * w) := by
  intro disc
  obtain ⟨h,i,z,r,res,h8,held,⟨d,hdr,phys⟩,mem,phase,proj⟩ :=
    discounted_owner_full (t := (7037861819407215174034,7083549724304467820544))
      (by decide)
      (by unfold In; exact Nat.add_mul_mod_self_left _ _ _) disc
  -- The bad ray either projects into a sieve phase (contradicting Keep),
  -- or is one of the two residual rays.
  have hi : i < 4865 := by
    by_contra hge
    push Not at hge
    have : bad i = [] := by
      unfold bad
      split <;> simp_all
    rw [this] at mem
    exact List.not_mem_nil mem
  have cls := List.all_eq_true.mp (classify_all hi) r mem
  rcases Bool.or_eq_true_iff.mp cls with residual | sieveProj
  · -- Residual ray: caller lies in the MiddleOwner phase, so Keep forces
    -- the sole Foot gate, which forces the selected owner progression,
    -- where Residual fails by MiddleOwner.no_residual.
    obtain ⟨p,pmem,pin⟩ := proj
    have middle : In Row314ExceptionalMiddleOwner.phase (parent h) := by
      unfold owners at pmem
      rcases List.mem_cons.mp pmem with rfl | pmem
      · exact pin
      · exact (Row314ExceptionalOwnerSieve.not_keep pmem pin held).elim
    have sole := Row314ExceptionalMiddleOwner.unique_gate middle held
    obtain (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) := of_decide_eq_true residual
    · -- node 2145
      have form : d.form = ⟨988210,1119744⟩ := by
        have hmap := header2145_form
        rw [hdr] at hmap
        exact Option.some.inj hmap
      have zmod : z % 576460752303423488 = 14228498560003800 := phase
      obtain ⟨t,ht⟩ := residual2145 (q := z / 576460752303423488) (by
        have hsole : parent h % 626913312768 = 740957987890 % 626913312768 := sole
        rw [← phys, form] at hsole
        change (988210 + 1119744 * z) % 626913312768 = 740957987890 % 626913312768 at hsole
        have hz : z = 14228498560003800 + 576460752303423488 * (z / 576460752303423488) := by
          rw [← zmod, Nat.mod_add_div]
        rw [hz] at hsole
        convert hsole using 2 <;> omega)
      have hEq : h = Row314ExceptionalMiddleOwner.owner t := by
        have hpar : parent h
            = 711989713171742399948235826 + 1411683280887784006131646464 * t := by
          rw [← phys, form]
          change 988210 + 1119744 * z = _
          have hz : z = 14228498560003800 + 576460752303423488 * (z / 576460752303423488) := by
            rw [← zmod, Nat.mod_add_div]
          rw [hz]
          omega
        unfold parent at hpar
        unfold Row314ExceptionalMiddleOwner.owner
        omega
      rw [hEq] at res
      exact Row314ExceptionalMiddleOwner.no_residual t res
    · -- node 2178
      have form : d.form = ⟨988210,1492992⟩ := by
        have hmap := header2178_form
        rw [hdr] at hmap
        exact Option.some.inj hmap
      have zmod : z % 144115188075855872 = 10671373920002850 := phase
      obtain ⟨t,ht⟩ := residual2178 (q := z / 144115188075855872) (by
        have hsole : parent h % 626913312768 = 740957987890 % 626913312768 := sole
        rw [← phys, form] at hsole
        change (988210 + 1492992 * z) % 626913312768 = 740957987890 % 626913312768 at hsole
        have hz : z = 10671373920002850 + 144115188075855872 * (z / 144115188075855872) := by
          rw [← zmod, Nat.mod_add_div]
        rw [hz] at hsole
        convert hsole using 2 <;> omega)
      have hEq : h = Row314ExceptionalMiddleOwner.owner t := by
        have hpar : parent h
            = 711989713171742399948235826 + 1411683280887784006131646464 * t := by
          rw [← phys, form]
          change 988210 + 1492992 * z = _
          have hz : z = 10671373920002850 + 144115188075855872 * (z / 144115188075855872) := by
            rw [← zmod, Nat.mod_add_div]
          rw [hz]
          omega
        unfold parent at hpar
        unfold Row314ExceptionalMiddleOwner.owner
        omega
      rw [hEq] at res
      exact Row314ExceptionalMiddleOwner.no_residual t res
  · -- Sieve-projecting ray: caller lies in a sieve phase, contradicting Keep.
    have formEq : headerForm i = d.form := by
      unfold headerForm
      rw [hdr]
    rw [formEq] at sieveProj
    have five : In (2098,2304) (value d.form z) := by
      rw [phys]
      change (82 + 288*h) % 2304 = 2098 % 2304
      omega
    obtain ⟨p,pmem,pin⟩ := project_of sieveProj phase five
    rw [phys] at pin
    exact Row314ExceptionalOwnerSieve.not_keep pmem pin held

end CollatzConjecture.ExceptionalForm22Audit
