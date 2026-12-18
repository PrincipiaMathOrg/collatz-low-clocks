import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314BatchPointed

namespace CollatzConjecture.Row314DirectRowsUnmarked

open Row314GraphModularAvoid (Ray In Safe Checks append_checks ofList_checks node)
open Row314CheckedSegments (append ofList)
open Row314CompFiveData
open Row314CompFiveGraph

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def target : Bool → Ray
  | false => (5004055690642,2972033482752)
  | true => (27023769890578,21134460321792)

private def emptyBad (_ : ℕ) : List Ray := []

private theorem part0_audit (f : Bool) : Checks part0 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part1_audit (f : Bool) : Checks part1 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part2_audit (f : Bool) : Checks part2 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part3_audit (f : Bool) : Checks part3 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part4_audit (f : Bool) : Checks part4 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part5_audit (f : Bool) : Checks part5 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part6_audit (f : Bool) : Checks part6 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part7_audit (f : Bool) : Checks part7 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part8_audit (f : Bool) : Checks part8 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part9_audit (f : Bool) : Checks part9 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part10_audit (f : Bool) : Checks part10 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part11_audit (f : Bool) : Checks part11 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part12_audit (f : Bool) : Checks part12 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part13_audit (f : Bool) : Checks part13 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part14_audit (f : Bool) : Checks part14 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part15_audit (f : Bool) : Checks part15 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part16_audit (f : Bool) : Checks part16 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part17_audit (f : Bool) : Checks part17 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part18_audit (f : Bool) : Checks part18 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part19_audit (f : Bool) : Checks part19 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part20_audit (f : Bool) : Checks part20 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part21_audit (f : Bool) : Checks part21 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part22_audit (f : Bool) : Checks part22 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part23_audit (f : Bool) : Checks part23 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part24_audit (f : Bool) : Checks part24 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

private theorem part25_audit (f : Bool) : Checks part25 (target f) emptyBad := by
  change Checks ((append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620))))))) (target f) emptyBad
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals cases f <;> decide +kernel

theorem audit (f : Bool) : ∀ i n, book.get i=some n → node header (target f) emptyBad i n=true := by
  have assembled : Checks book (target f) emptyBad :=
    (append_checks (append_checks (append_checks (append_checks (part0_audit f) (append_checks (part1_audit f) (part2_audit f))) (append_checks (part3_audit f) (append_checks (part4_audit f) (part5_audit f)))) (append_checks (append_checks (part6_audit f) (append_checks (part7_audit f) (part8_audit f))) (append_checks (append_checks (part9_audit f) (part10_audit f)) (append_checks (part11_audit f) (part12_audit f))))) (append_checks (append_checks (append_checks (part13_audit f) (append_checks (part14_audit f) (part15_audit f))) (append_checks (part16_audit f) (append_checks (part17_audit f) (part18_audit f)))) (append_checks (append_checks (part19_audit f) (append_checks (part20_audit f) (part21_audit f))) (append_checks (append_checks (part22_audit f) (part23_audit f)) (append_checks (part24_audit f) (part25_audit f))))))
  change ∀ i n, book.get i=some n → node header (target f) emptyBad (0+i) n=true at assembled
  simpa only [Nat.zero_add] using assembled

theorem unmarked {c} (f : Bool) (phase : In (target f) c) : ¬Row314BatchPointed.Discounted c := by
  rintro ⟨_,_,_,_,_,⟨z,_,used,_⟩,_⟩
  have good : Safe emptyBad z.index z.parameter := by simp [Safe,emptyBad]
  exact (Row314GraphModularAvoid.safe (audit f) used good) phase

theorem row29 (v : ℕ) : ¬Row314BatchPointed.Discounted (5004055690642+2972033482752*v) := by
  apply unmarked false; change _ % 2972033482752 = 5004055690642 % 2972033482752; omega

theorem row40 (v : ℕ) : ¬Row314BatchPointed.Discounted (27023769890578+21134460321792*v) := by
  apply unmarked true; change _ % 21134460321792 = 27023769890578 % 21134460321792; omega

#print axioms row29
#print axioms row40
end CollatzConjecture.Row314DirectRowsUnmarked
