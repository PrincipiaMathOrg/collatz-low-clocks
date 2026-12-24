import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314ExceptionalOwnerSieve

/-! Certified projection from terminal hits to the physical caller.
Use the original recursive graph, including rebased dependencies. Each
admissible starting parameter either misses the companion-five phase
or puts the physical caller in one of the displayed congruences. -/
namespace CollatzConjecture.ExceptionalMenuAudit1317
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Edge Claim)
open Row314CheckedSegments (Segment ofList append)
open Row314CompFiveData
open Row314CompFiveGraph
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

def targets : List Ray :=
  [(3958797273416558492050,3984496719921263149056),
   (3518930909703607540114,3541774862152233910272),
   (3518930909703608469970,3541774862152233910272),
   (7037861819407215073234,7083549724304467820544),
   (7037861819407215079954,7083549724304467820544),
   (7037861819407215164818,7083549724304467820544)]

def owners : List Ray := Row314ExceptionalOwnerSieve.phases

private def bad : ℕ → List Ray
  | 50 => [(201637549720376045,576460752303423488)]
  | 81 => [(104378449631340449,144115188075855872)]
  | 95 => [(9354425783502688,36028797018963968)]
  | 108 => [(10666592424093833,36028797018963968), (128094739007306347,288230376151711744)]
  | 119 => [(467331394403435431,576460752303423488)]
  | 138 => [(9785492934871247,36028797018963968), (47143058303800297,72057594037927936), (533754855574200277,576460752303423488)]
  | 139 => [(215871148542682798,576460752303423488)]
  | 158 => [(182857954840,549755813888)]
  | 190 => [(12899145804983172,18014398509481984)]
  | 233 => [(13342086297548973,72057594037927936)]
  | 331 => [(3447080177379691,4503599627370496)]
  | 412 => [(1706221074452412238,9223372036854775808), (5003735790588157002,18446744073709551616)]
  | 748 => [(8203875699150297,72057594037927936)]
  | 750 => [(56242271724435587,72057594037927936)]
  | 780 => [(147590121479172649,2305843009213693952), (1373744966220863446,4611686018427387904)]
  | 1049 => [(9390008934342526,72057594037927936)]
  | 1060 => [(1903627123938417590,9223372036854775808), (2572799235490876074,18446744073709551616)]
  | 1177 => [(32593416414707170,2305843009213693952)]
  | 1448 => [(21300869759862474,36028797018963968)]
  | 1449 => [(31531268913395453,36028797018963968)]
  | 1457 => [(4579997910169944753,9223372036854775808), (7877512626305689517,18446744073709551616)]
  | 1462 => [(1754403551213556295,9223372036854775808), (9002489814495321755,18446744073709551616)]
  | 1757 => [(25205012481440940,36028797018963968)]
  | 1793 => [(47444691874901306,72057594037927936)]
  | 1795 => [(93308722813263466,144115188075855872)]
  | 1802 => [(87176967589901646,144115188075855872)]
  | 1803 => [(54263682911680888,72057594037927936)]
  | 1850 => [(119798181688839431,144115188075855872)]
  | 1892 => [(1389940116292031,2251799813685248)]
  | 1966 => [(87772584338649237,144115188075855872)]
  | 2114 => [(68790627378846353,576460752303423488)]
  | 2189 => [(46850987724517323,144115188075855872)]
  | 2200 => [(2015043092369347289,9223372036854775808), (5312557808505092053,18446744073709551616)]
  | 2606 => [(45270326787978176,144115188075855872)]
  | 2640 => [(3704898737670417810,18446744073709551616), (8023651395558430430,9223372036854775808)]
  | 2643 => [(5469063073249119300,9223372036854775808), (17989949826239639872,18446744073709551616)]
  | 2734 => [(8440880573191264949,9223372036854775808), (11738395289327009713,18446744073709551616)]
  | 2745 => [(1056420390485053801,4611686018427387904), (7316863766980314087,9223372036854775808)]
  | 2796 => [(8318235659857994181,9223372036854775808), (18210779808265228473,18446744073709551616)]
  | 2839 => [(34397545054180718,36028797018963968)]
  | 2854 => [(1482776071978563472,2305843009213693952), (3955912109080372045,4611686018427387904)]
  | 2864 => [(3334147291250931149,9223372036854775808), (17462138707072470145,18446744073709551616)]
  | 2887 => [(3325643073915992397,9223372036854775808), (4960516200238246793,18446744073709551616)]
  | 2995 => [(153763036648222213,9223372036854775808), (12674649789638742785,18446744073709551616)]
  | 3009 => [(17297670091088700,36028797018963968)]
  | 3207 => [(3960675886998274281,9223372036854775808)]
  | 3232 => [(11860694819134425,72057594037927936)]
  | 3233 => [(25204693715047005,72057594037927936)]
  | 3394 => [(558493931151019379,2305843009213693952)]
  | 3408 => [(7111061616062555,72057594037927936), (277550076772678727,576460752303423488)]
  | 3427 => [(1571568262421530398,2305843009213693952)]
  | 3482 => [(11562886444760629,72057594037927936)]
  | 3882 => [(3835323845995338,4503599627370496)]
  | 3921 => [(5541440808861144653,9223372036854775808), (15433984957268378945,18446744073709551616)]
  | 3993 => [(3857298604659621035,4611686018427387904), (4861056771988308761,9223372036854775808)]
  | 4041 => [(4201140138285377359,9223372036854775808)]
  | 4238 => [(11070364350864851,72057594037927936)]
  | 4351 => [(1770838645933824937,2305843009213693952)]
  | 4406 => [(8301657580769867,144115188075855872)]
  | 4411 => [(3334565275205439,18014398509481984), (88958717573841466,144115188075855872)]
  | 4575 => [(7824813058908837023,9223372036854775808)]
  | 4687 => [(1348429861679641493,4611686018427387904), (1859023370368662147,2305843009213693952)]
  | 4777 => [(1427064334935137,2251799813685248)]
  | 4778 => [(6261785863467409415,9223372036854775808), (11752271963512923171,18446744073709551616)]
  | 4787 => [(3064137678447350,4503599627370496)]
  | 4822 => [(58119253458843502,144115188075855872)]
  | _ => []

private def projects (f : Form) (r : Ray) : Bool :=
  let a := value f (r.1 % r.2)
  let d := f.slope * r.2
  disjoint a d (2098,2304) || owners.any (fun p => decide (In p a ∧ p.2 ∣ d))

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


private theorem project {f : Form} {r : Ray} {u : ℕ} (ok : projects f r = true)
    (phase : In r u) (five : In (2098,2304) (value f u)) :
    ∃ p ∈ owners, In p (value f u) := by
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

theorem physical {i u c : ℕ} {q : Claim} {t : Ray} (memT : t ∈ targets)
    (target : In t c) (term : Used i u c) (hdr : header i = some q)
    (five : In (2098,2304) (value q.form u)) :
    ∃ p ∈ owners, In p (value q.form u) := by
  obtain ⟨r,mem,phase⟩ := backward term memT target
  have checked : ownerCheck i = true := by
    cases term with
    | primitive hit _ _ => exact (Bool.and_eq_true_iff.mp (audit _ _ hit)).2
    | via hit _ _ _ _ _ _ => exact (Bool.and_eq_true_iff.mp (audit _ _ hit)).2
  have ok := List.all_eq_true.mp checked r mem
  simp only [hdr] at ok
  exact project ok phase five

theorem discounted_owner {c : ℕ} {t : Ray} (memT : t ∈ targets) (target : In t c)
    (discount : Row314BatchPointed.Discounted c) :
    ∃ b, Row314TwoFamilyIndependentPointed.Keep b ∧ ∃ p ∈ owners, In p b := by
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
  refine ⟨parent h, held, ?_⟩
  rw [← phys]
  exact physical memT target used hdr idx


theorem not_discounted_of_target {c : ℕ} {t : Ray} (memT : t ∈ targets)
    (target : In t c) : ¬ Row314BatchPointed.Discounted c := by
  intro disc
  obtain ⟨b, keep, p, mem, inside⟩ := discounted_owner memT target disc
  exact Row314ExceptionalOwnerSieve.not_keep mem inside keep

theorem not_discounted_form13 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (3958797273416558492050 + 3984496719921263149056 * w) :=
  not_discounted_of_target (t := (3958797273416558492050,3984496719921263149056)) (by decide) (by unfold In; exact Nat.add_mul_mod_self_left _ _ _)

theorem not_discounted_form17 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (3518930909703607540114 + 3541774862152233910272 * w) :=
  not_discounted_of_target (t := (3518930909703607540114,3541774862152233910272)) (by decide) (by unfold In; exact Nat.add_mul_mod_self_left _ _ _)

theorem not_discounted_form18 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (3518930909703608469970 + 3541774862152233910272 * w) :=
  not_discounted_of_target (t := (3518930909703608469970,3541774862152233910272)) (by decide) (by unfold In; exact Nat.add_mul_mod_self_left _ _ _)

theorem not_discounted_form19 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (7037861819407215073234 + 7083549724304467820544 * w) :=
  not_discounted_of_target (t := (7037861819407215073234,7083549724304467820544)) (by decide) (by unfold In; exact Nat.add_mul_mod_self_left _ _ _)

theorem not_discounted_form20 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (7037861819407215079954 + 7083549724304467820544 * w) :=
  not_discounted_of_target (t := (7037861819407215079954,7083549724304467820544)) (by decide) (by unfold In; exact Nat.add_mul_mod_self_left _ _ _)

theorem not_discounted_form21 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (7037861819407215164818 + 7083549724304467820544 * w) :=
  not_discounted_of_target (t := (7037861819407215164818,7083549724304467820544)) (by decide) (by unfold In; exact Nat.add_mul_mod_self_left _ _ _)

end CollatzConjecture.ExceptionalMenuAudit1317
