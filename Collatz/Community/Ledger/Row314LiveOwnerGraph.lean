import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314GraphModularAvoid

/-!
# Pulling the first straight helper through the entire companion-five graph

This uses the segment assembly of Row314CompFiveCallerAudit, with new
residues for the c₀ terminal from n-3ca310853b. The stronger check avoids
any selector assumptions. Each of the 40 raw header indices has an explicit
parent ray in the original physical coordinates. The dependency multipliers
and shifts are checked by Row314GraphModularAvoid.node at every edge.
-/
namespace CollatzConjecture.Row314LiveOwners

abbrev Ray := ℕ × ℕ
def base : List Ray := [
  (56062430002,391378894848),
  (126644677426,782757789696),
  (387563940658,782757789696),
  (571173792562,782757789696),
  (47380212467506,169075682574336),
  (328888410418,2348273369088),
  (57506060516914,225434243432448),
  (2145659576626,7044820107264),
  (5788865585458,7044820107264),
  (1962049724722,7044820107264),
  (1709085860146,9393093476352),
  (2951882106418,9393093476352),
  (26260669621810,28179280429056),
  (280794125746,9393093476352),
  (248985170367922,760840571584512),
  (58305470770,782757789696),
  (967384525618,2348273369088),
  (6888593076274,7044820107264),
  (58305470770,2348273369088),
  (1623821050162,2348273369088),
  (1261533360178,14089640214528),
  (1073684966194,2348273369088),
  (25752312783154,28179280429056),
  (9208098758962,9393093476352),
  (125164507186,782757789696),
  (84063629749042,253613523861504),
  (50246400685618,169075682574336),
  (27646393360690,28179280429056),
  (5808417035698,9393093476352),
  (5864188411954,6262062317568),
  (1749448843570,2348273369088),
  (49335266098,782757789696),
  (7648214639410,42268920643584),
  (355947819058,2348273369088),
  (1875076636978,7044820107264),
  (516635649586,3131031158784),
  (6702456123442,7044820107264),
  (816611074354,4696546738176),
  (2145659576626,2348273369088),
  (4235451259186,28179280429056)]
def extra : Ray := (84231488831122,300578991243264)
def target : Ray := (25753682,134217728)
def bad : ℕ → List Ray
  | 160 => [(75100,524288)]
  | 216 => [(84826,524288)]
  | 231 => [(259588,524288)]
  | 240 => [(382569,524288)]
  | 412 => [(293843,1048576)]
  | 591 => [(73429,524288)]
  | 646 => [(133740,524288)]
  | 770 => [(159683,524288)]
  | 861 => [(430817,524288)]
  | 870 => [(146019,524288)]
  | 1060 => [(190789,1048576)]
  | 1457 => [(329526,1048576)]
  | 1462 => [(977182,1048576)]
  | 1753 => [(15672,524288)]
  | 1766 => [(171573,524288)]
  | 2179 => [(39052,524288)]
  | 2200 => [(431966,1048576)]
  | 2589 => [(512661,524288)]
  | 2601 => [(13017,524288)]
  | 2602 => [(362542,524288)]
  | 2640 => [(93885,1048576)]
  | 2643 => [(479433,1048576)]
  | 2734 => [(958266,1048576)]
  | 2796 => [(1027924,1048576)]
  | 2831 => [(41917,262144)]
  | 2864 => [(347564,1048576)]
  | 2887 => [(311618,1048576)]
  | 2995 => [(1028746,1048576)]
  | 3198 => [(324204,524288)]
  | 3246 => [(490976,524288)]
  | 3273 => [(390591,524288)]
  | 3476 => [(33044,524288)]
  | 3760 => [(94865,524288)]
  | 3821 => [(79470,524288)]
  | 3842 => [(139546,524288)]
  | 3921 => [(173020,1048576)]
  | 4009 => [(249404,262144)]
  | 4236 => [(91160,524288)]
  | 4555 => [(479051,524288)]
  | 4778 => [(157604,1048576)]
  | _ => []
def On (p : Ray) (c : ℕ) : Prop := c%p.2=p.1%p.2
def Owner (c : ℕ) : Prop := ∃ p ∈ base, On p c
end CollatzConjecture.Row314LiveOwners

namespace CollatzConjecture.Row314LiveOwners

set_option maxRecDepth 25000
set_option maxHeartbeats 1000000

/-- Terminal indices whose local residue list is nonempty. -/
def indices : List ℕ := [
  160,216,231,240,412,591,646,770,
  861,870,1060,1457,1462,1753,1766,2179,
  2200,2589,2601,2602,2640,2643,2734,2796,
  2831,2864,2887,2995,3198,3246,3273,3476,
  3760,3821,3842,3921,4009,4236,4555,4778]

/-- Header constant and stride of each retained terminal. -/
def orig : ℕ → Ray
  | 160 => (580402,746496)
  | 216 => (138034,1492992)
  | 231 => (1133362,1492992)
  | 240 => (1336114,1492992)
  | 412 => (45655858,161243136)
  | 591 => (1681714,4478976)
  | 646 => (308493874,429981696)
  | 770 => (10602802,13436928)
  | 861 => (8575282,13436928)
  | 870 => (2935090,13436928)
  | 1060 => (7156018,8957952)
  | 1457 => (4015666,8957952)
  | 1462 => (21268018,26873856)
  | 1753 => (16078258,17915904)
  | 1766 => (453211570,1451188224)
  | 2179 => (1147186,1492992)
  | 2200 => (1852210,2239488)
  | 2589 => (4130866,13436928)
  | 2601 => (2640178,4478976)
  | 2602 => (4133170,4478976)
  | 2640 => (7374898,13436928)
  | 2643 => (515890,2239488)
  | 2734 => (10289458,26873856)
  | 2796 => (4907314,8957952)
  | 2831 => (1015858,2985984)
  | 2864 => (165767986,241864704)
  | 2887 => (137131570,161243136)
  | 2995 => (21496114,26873856)
  | 3198 => (9295282,17915904)
  | 3246 => (2490418,11943936)
  | 3273 => (1128754,4478976)
  | 3476 => (838450,1492992)
  | 3760 => (49591090,80621568)
  | 3821 => (3596338,4478976)
  | 3842 => (7082290,13436928)
  | 3921 => (697906,2985984)
  | 4009 => (8941618,26873856)
  | 4236 => (4170034,8957952)
  | 4555 => (1644850,4478976)
  | 4778 => (24058162,26873856)
  | _ => (0,0)

theorem bad_support {i : ℕ} {p : Ray} (mem : p ∈ bad i) : i ∈ indices := by
  unfold bad at mem
  split at mem <;> first | contradiction | decide +kernel

private theorem checked : indices.all (fun i => (bad i).all fun p =>
    decide (((orig i).1+(orig i).2*p.1,(orig i).2*p.2) ∈ base))=true := by
  decide +kernel

theorem rebase {A D i u : ℕ} {p : Ray} (mem : p ∈ bad i) (hit : On p u)
    (t : A = (orig i).1 ∧ D = (orig i).2) : Owner (A+D*u) := by
  obtain ⟨rfl,rfl⟩ := t
  have localCheck := List.all_eq_true.mp checked i (bad_support mem)
  have listed := of_decide_eq_true (List.all_eq_true.mp localCheck p mem)
  refine ⟨_,listed,?_⟩
  exact ((show Nat.ModEq p.2 u p.1 from hit).mul_left' (orig i).2).add_left (orig i).1

#print axioms bad_support
#print axioms rebase
end CollatzConjecture.Row314LiveOwners

namespace CollatzConjecture.Row314LiveOwners

open Row314GraphModularAvoid (Checks append_checks ofList_checks node)
open Row314CheckedSegments (append ofList)
open Row314CompFiveGraph
open Row314CompFiveData
open Row314EnvelopeFootprintBatch (Node)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem part0_audit : Checks part0 target bad := by
  change Checks ((append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part1_audit : Checks part1 target bad := by
  change Checks ((append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part2_audit : Checks part2 target bad := by
  change Checks ((append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part3_audit : Checks part3 target bad := by
  change Checks ((append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part4_audit : Checks part4 target bad := by
  change Checks ((append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part5_audit : Checks part5 target bad := by
  change Checks ((append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part6_audit : Checks part6 target bad := by
  change Checks ((append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part7_audit : Checks part7 target bad := by
  change Checks ((append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part8_audit : Checks part8 target bad := by
  change Checks ((append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part9_audit : Checks part9 target bad := by
  change Checks ((append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part10_audit : Checks part10 target bad := by
  change Checks ((append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part11_audit : Checks part11 target bad := by
  change Checks ((append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part12_audit : Checks part12 target bad := by
  change Checks ((append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part13_audit : Checks part13 target bad := by
  change Checks ((append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part14_audit : Checks part14 target bad := by
  change Checks ((append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part15_audit : Checks part15 target bad := by
  change Checks ((append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part16_audit : Checks part16 target bad := by
  change Checks ((append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part17_audit : Checks part17 target bad := by
  change Checks ((append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part18_audit : Checks part18 target bad := by
  change Checks ((append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part19_audit : Checks part19 target bad := by
  change Checks ((append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part20_audit : Checks part20 target bad := by
  change Checks ((append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part21_audit : Checks part21 target bad := by
  change Checks ((append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part22_audit : Checks part22 target bad := by
  change Checks ((append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part23_audit : Checks part23 target bad := by
  change Checks ((append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part24_audit : Checks part24 target bad := by
  change Checks ((append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part25_audit : Checks part25 target bad := by
  change Checks ((append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620))))))) target bad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem audit : ∀ i n, book.get i = some n → node header target bad i n = true := by
  have assembled : Checks book target bad :=
    (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
  change ∀ i n, book.get i = some n → node header target bad (0+i) n = true at assembled
  simpa only [Nat.zero_add] using assembled

#print axioms audit

end CollatzConjecture.Row314LiveOwners

namespace CollatzConjecture.Row314LiveOwners

open Row314EnvelopePaths (Claim)
open Row314CompFiveData (header)
open ThreeHeightSixGateCertificates (value)

private def headerMatches (i : ℕ) : Bool :=
  match header i with
  | none => false
  | some d => decide (d.form.constant = (orig i).1 ∧ d.form.slope = (orig i).2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem retained_headers : indices.all headerMatches = true := by decide +kernel

/-- A used terminal on the target ray forces ownership of the input to
its actual header, at the same parameter used by the certificate. -/
theorem graph_owner {i z c : ℕ} {d : Claim} (hdr : header i = some d)
    (used : Row314CompFiveGraph.Used i z c) (hit : On target c) :
    Owner (value d.form z) := by
  classical
  have pulled : ∃ p ∈ bad i, On p z := by
    by_contra none
    have clear : Row314GraphModularAvoid.Safe bad i z :=
      fun p mem onRay => none ⟨p,mem,onRay⟩
    exact Row314GraphModularAvoid.safe audit used clear hit
  obtain ⟨p,mem,onRay⟩ := pulled
  have checked := List.all_eq_true.mp retained_headers i (bad_support mem)
  rw [headerMatches,hdr] at checked
  exact rebase mem onRay (of_decide_eq_true checked)

#print axioms graph_owner
end CollatzConjecture.Row314LiveOwners
