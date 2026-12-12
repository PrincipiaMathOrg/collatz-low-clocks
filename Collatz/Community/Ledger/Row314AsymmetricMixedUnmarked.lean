import Collatz.Community.Ledger.Row314BatchQuarterTransport
import Collatz.Community.Ledger.Row314GraphModularAvoid

namespace CollatzConjecture.Row314AsymmetricMixedUnmarked

open Row314GraphModularAvoid (Ray In disjoint disjoint_sound)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData
open Row314CheckedSegments (ofList append Segment)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Edge)
open Row314BatchPointed (Discounted)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

abbrev mixed : Ray := (82+576*349005,576*1769472)
abbrev common : Ray := (82+576*1349768,576*1594323)
abbrev period : ℕ := 576*156728328192
structure Group where
  outer : Ray
  seeds : List ℕ

-- BEGIN groups
def groups : List Group := [
  ⟨(1695796498,58773123072),[14577430318354,18574002687250,29858442317074,44669269331218,78757680712978,90042120342802]⟩,
  ⟨(2614126546,58773123072),[18398601648082,48490440660946]⟩,
  ⟨(7205776786,58773123072),[65978899858,2534450068882,6295929945490,15111898406290,16992638344594,18638285790610,22634858159506,32038557851026,36387768958354,45203737419154,48730124803474,51433688464786,60249656925586,62130396863890,62718128094610,77176316370322,81525527477650,82818536185234]⟩,
  ⟨(10879096978,58773123072),[6534695757970,7651385096338,21345522772114,21580615264402,26458784479378,37743224109202,41504703985810,51672454277266,55433934153874,66718373783698,71596542998674,81529200797842,85525773166738,86642462505106]⟩,
  ⟨(12715757074,58773123072),[22699141262866,52790980275730]⟩,
  ⟨(23735717650,58773123072),[3315030609682,3785215594258,3843988717330,5195770547986,6606325501714,8722157932306,8957250424594,9427435409170,10367805378322,10837990362898,13188915285778,14599470239506,15128428347154,16480210177810,17890765131538,18831135100690,20241690054418,21652245008146,22122429992722,24473354915602,25883909869330,26354094853906,27764649807634,29175204761362,31526129684242,32936684637970,33406869622546,33935827730194,35052517068562,37168349499154,39049089437458,40459644391186,41400014360338,42810569314066,43163208052498,43280754298642,44221124267794,44691309252370,45220267360018,48452789128978,48922974113554,48981747236626,50333529067282,51744084021010,54095008943890,54447647682322,54565193928466,55505563897618,55975748882194,58150354435858,61617968697106,63028523650834,63968893619986,65144356081426,65379448573714,66790003527442,67260188512018,68905835958034,69611113434898,71021668388626,71491853373202,72902408326930,73255047065362,74312963280658,76663888203538,78074443157266,78544628141842,79073586249490,82306108018450,84186847956754,84539486695186,85597402910482,86537772879634,87948327833362,88242193448722,89358882787090]⟩,
  ⟨(25572377746,58773123072),[3023001654418,10898600146066,16893458699410,22183039775890,22535678514322,23476048483474,33114840667282,37228959282322,37581598020754,43223817835666,53567887496338,60150477280402,67320798295186,67673437033618,71082278171794,73315656848530,77077136725138,82366717801618,82719356540050,90242316293266]⟩,
  ⟨(32919018130,58773123072),[1443473971858,4793541986962,7085693786770,9906803694226,14726199786130,16489393478290,18722772155026,19839461493394,27773833108114,30007211784850,31123901123218,44700492552850,44818038798994,45053131291282,46581232491154,49931300506258,57865672120978,61215740136082,61627151997586,64977220012690,67269371812498,70090481719954,74792331565714,75144970304146,78906450180754,90190889810578]⟩,
  ⟨(36592338322,58773123072),[26660817089938,56752656102802]⟩,
  ⟨(38428998418,58773123072),[920025844498,6562245659410,10323725536018,15965945350930,18787055258386,23488905104146,38534824610578,40415564548882,46057784363794,48878894271250,55461484055314,61103703870226,66745923685138,68626663623442,83672583129874,85553323068178]⟩,
  ⟨(40265658514,58773123072),[99038781586,1039408750738,1744686227602,2920148689042,3096468058258,3155241181330,3860518658194,5035981119634,5741258596498,6681628565650,6857947934866,8562368503954,8797460996242,8915007242386,9855377211538,10208015949970,10678200934546,11383478411410,12500167749778,12676487118994,13146672103570,13851949580434,14204588318866,14439680811154,15144958288018,15321277657234,16320420749458,16908151980178,17730975703186,17966068195474,18671345672338,20023127502994,20081900626066,20375766241426,20552085610642,20787178102930,21139816841362,21492455579794,21962640564370,23020556779666,23608288010386,24137246118034,25489027948690,26194305425554,28192591610002,29250507825298,31131247763602,31836525240466,33247080194194,33952357671058,35069047009426,36773467578514,36949786947730,37008560070802,38066476286098,38889300009106,39947216224402,40299854962834,40534947455122,41240224931986,42592006762642,42650779885714,42768326131858,43356057362578,44061334839442,44531519824018,45236797300882,45413116670098,46177167270034,46999990993042,48057907208338,48763184685202,50173739638930,50232512762002,50879017115794,51231655854226,51584294592658,51819387084946,51995706454162,53700127023250,53935219515538,54229085130898,54640496992402,55345774469266,57637926269074,58284430622866,59342346838162,60282716807314,63103826714770,63280146083986,65160886022290,65219659145362,65924936622226,67100399083666,68158315298962,68746046529682,69098685268114,70626786467986,70861878960274,71332063944850,71567156437138,72742618898578,73330350129298,73447896375442,74035627606162,74153173852306,74388266344594,76269006282898,76504098775186,77914653728914,80206805528722,80324351774866,80559444267154,80735763636370,81911226097810,82087545467026,82146318590098,83204234805394,84027058528402,84732336005266,85437613482130,85672705974418,86377983451282,87729765281938]⟩,
  ⟨(43938978706,58773123072),[31663879191442,42948318821266,61755718204306,73040157834130]⟩,
  ⟨(45775638802,58773123072),[10566164668690,40658003681554]⟩,
  ⟨(47612298898,58773123072),[20441886004882,35487805511314,65579644524178,80625564030610]⟩,
  ⟨(50367289042,58773123072),[17094572979922,77278251005650]⟩]
-- END groups

def Hit (c : ℕ) : Prop := In common c ∧ ∃ g ∈ groups, In g.outer c ∧
    ∃ a ∈ g.seeds, In (a,period) c

private def bulk (a d : ℕ) : Bool := disjoint a d common || groups.all fun g =>
  disjoint a d g.outer || g.seeds.all fun r => disjoint a d (r,period)

private theorem bulk_sound {a d : ℕ} (ok : bulk a d=true) (t : ℕ) : ¬ Hit (a+d*t) := by
  rintro ⟨outer,g,gm,inside,r,rm,phase⟩
  rcases Bool.or_eq_true_iff.mp ok with miss|rest
  · exact disjoint_sound miss t outer
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rest g gm) with miss|tests
  · exact disjoint_sound miss t inside
  · exact disjoint_sound (List.all_eq_true.mp tests r rm) t phase

private def test (n : Node) : Bool := n.edges.all fun e =>
  e.prior.isSome || (disjoint e.gate.form.constant e.gate.form.slope mixed &&
    bulk e.gate.form.constant e.gate.form.slope)

-- BEGIN checked graph segments
private def Checks {start count : ℕ} (seg : Segment header start count) : Prop :=
  ∀ k n, seg.get k=some n → test n=true

private theorem ofList_checks {start : ℕ} {ns : List Node}
    {ok : Row314EnvelopeFootprintBatch.check header start ns=true}
    (checked : ns.all test=true) : Checks (ofList ok) := by
  intro k n hit
  have looked : ns[k]?=some n := hit
  exact List.all_eq_true.mp checked n (List.mem_of_getElem? looked)

private theorem append_checks {start a b : ℕ}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left) (hi : Checks right) : Checks (append left right) := by
  intro k n hit
  change (if k<a then left.get k else right.get (k-a))=some n at hit
  split at hit
  · exact lo _ _ hit
  · exact hi _ _ hit

open Row314CompFiveGraph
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

private theorem audit : Checks book := (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
-- END checked graph segments

theorem terminal_avoids {i u c : ℕ} (used : Used i u c) : ¬ (In mixed c ∨ Hit c) := by
  induction used with
  | @primitive i u n e found member bare =>
    have ok := List.all_eq_true.mp (audit i n found) e member
    simp only [bare,Option.isSome,Bool.false_or] at ok
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
    exact fun h => h.elim (disjoint_sound first u) (bulk_sound second u)
  | via _ _ _ _ _ _ _ ih => exact ih

theorem unmarked {c : ℕ} (hit : In mixed c ∨ Hit c) : ¬ Discounted c := by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact terminal_avoids used hit

theorem of_cofactor {q : ℕ} (phase : q%1769472=349005) : ¬ Discounted (82+576*q) := by
  apply unmarked
  left
  change (82+576*q) % (576*1769472) = (82+576*349005) % (576*1769472)
  omega

#print axioms of_cofactor
#print axioms unmarked
end CollatzConjecture.Row314AsymmetricMixedUnmarked
