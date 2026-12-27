import Collatz.Community.Ledger.Row314CrossBranch3247Payment
import Collatz.Community.Ledger.Row314NineSourceClassifier

namespace CollatzConjecture.Row314NineFamilyPayment
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveData (header)
open Row314CompFiveGraph (Used)
open Row314AffineTerminals (Terminal)
open Row314EnvelopeLocate (Contact)
open Row314CommonRank (parent Guard Below)
open Row314OwnTwoLift (OwnOne)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchSiblingCircuits (stock)
open ThreeLowPairRank (Q)
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private unmarked_unshielded no_shield from Collatz.Community.Ledger.Row314CrossBranch3247Payment
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4096
private def source (t : ℕ) := 86303+93312*t
private def ownerClaim : Claim :=
  ⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩
private abbrev Base (extra : ℕ → Prop) :=
  Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep extra
private noncomputable abbrev Mark (extra : ℕ → Prop) :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
private noncomputable abbrev price (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra
private structure State where
  index : ℕ
  claim : Claim
  parameter : Form
private def targets : List Form := [
  ⟨4779864342088762682747181077029242803602,5168038447611752913850001850369979711488⟩,
  ⟨387169011709189777302521667239368667612818,418611114256551986021850149879968356630528⟩,
  ⟨64528168618198300368071096788761317027602,69768519042758664336975024979994726105088⟩,
  ⟨213676587138567700545228510396562,231029321891594808422774159179776⟩,
  ⟨2688673692424929009045289355828949076882,2907021626781611014040626040833113587712⟩,
  ⟨1086815323580768263752160402,1175075896665419557814403072⟩,
  ⟨47261842249656958277394169971729228178,51099989533270506106182879624019574784⟩,
  ⟨53419146784641925136307172183186,57757330472898702105693539794944⟩,
  ⟨2225797782693413404164454470034,2406555436370779254403897491456⟩]
private def states : List State := [
  ⟨25,⟨⟨300466,746496⟩,3641⟩,⟨19654501656191556960089,21250649172913403461632⟩⟩,
  ⟨40,⟨⟨1190962,1492992⟩,58255⟩,⟨741932594231137849115376772206,802185145456926418134632497152⟩⟩,
  ⟨49,⟨⟨268210,1119744⟩,100663296⟩,⟨419296035332086548481892,453347182355485940514816⟩⟩,
  ⟨70,⟨⟨388018,746496⟩,11728300729437⟩,⟨7370438121071833860033,7968993439842526298112⟩⟩,
  ⟨79,⟨⟨1161010,1492992⟩,77673⟩,⟨834674168510030080254769677969,902458288639042220401461559296⟩⟩,
  ⟨89,⟨⟨268210,373248⟩,182399631658361502⟩,⟨1257888105996259645445676,1360041547066457821544448⟩⟩,
  ⟨91,⟨⟨295858,373248⟩,134217747⟩,⟨5935460753849102411105211919830,6417481163655411345077059977216⟩⟩,
  ⟨96,⟨⟨470962,497664⟩,77309422272⟩,⟨7728464523241018764459911353,8356095265176316855569088512⟩⟩,
  ⟨126,⟨⟨549298,1119744⟩,147576175988041580544⟩,⟨390499863151541,422212465065984⟩⟩,
  ⟨147,⟨⟨544690,1492992⟩,743620012647989913955347406⟩,⟨145869883486595540855321688141761560,157716017077995389216613826000060416⟩⟩,
  ⟨150,⟨⟨779698,1492992⟩,2594075858162648654⟩,⟨76775397094498264436,83010348331692982272⟩⟩,
  ⟨153,⟨⟨1286578,1492992⟩,127504151657738147677151⟩,⟨1561999452606165,1688849860263936⟩⟩,
  ⟨384,⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩,⟨1939633,2097152⟩⟩,
  ⟨1453,⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,⟨0,1⟩⟩,
  ⟨1957,⟨⟨165682,497664⟩,1366⟩,⟨2504022505530090240764309033909,2707374865917126661204384677888⟩⟩,
  ⟨2074,⟨⟨1286578,1492992⟩,44531199705696⟩,⟨1561999452606165,1688849860263936⟩⟩,
  ⟨2124,⟨⟨414514,746496⟩,220503917077181014383351266373643375889567⟩,⟨1669348337020060160509539355939,1804916577278084440802923118592⟩⟩]
private theorem headers_match : ∀ s ∈ states,header s.index=some s.claim := by
  intro s mem
  simp only [states,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl


private theorem graph_states {i u t : ℕ} {target : Form}
    (known : target ∈ targets) (hit : Used i u (value target t)) :
    ∃ s ∈ states,i=s.index ∧ u=value s.parameter t := by
  obtain ⟨j,d,p,member,index,_,parameter⟩ := Row314NineSourceClassifier.used_cases known hit
  change (j,d,p) ∈ states.map (fun s => (s.index,s.claim,s.parameter)) at member
  obtain ⟨s,member,same⟩ := List.mem_map.mp member
  have si : s.index=j := congrArg (fun x => x.1) same
  have sp : s.parameter=p := congrArg (fun x => x.2.2) same
  exact ⟨s,member,index.trans si.symm,by simpa only [sp] using parameter⟩
private def TargetFacts (ts : List Form) : Prop :=
  ∀ target ∈ ts,∀ t,OwnOne (value target t) ∧ Used 1453 t (value target t) ∧
    2^35*parent (source t) ≤ value target t ∧
    value target t ≤ ownerClaim.fee*parent (source t)
private structure Certificate (target : Form) where
  helpers : List Form
  helper_facts : ∀ helper ∈ helpers,∀ t,
    OwnOne (value helper t) ∧ Used 1453 t (value helper t) ∧
    2^35*parent (source t) ≤ value helper t ∧
    0<value helper t ∧ value helper t%9=1 ∧ value helper t<value target t
  comparison : ∀ P : ℕ → Prop,(∀ n,P n ↔ P (shortcutStep n)) → ∀ t,
    (∀ helper ∈ helpers,Q P (value helper t)) → Q P (value target t)
private def n11 : Node := ⟨⟨⟨102322,1119744⟩,68⟩,9,[],[⟨⟨⟨107794,1179648⟩,17,false⟩,none⟩,⟨⟨⟨6898834,75497472⟩,23,true⟩,none⟩]⟩
private theorem lookup11 : Row314CompFiveGraph.book.get 11=some n11 := by rfl
private def n25 : Node := ⟨⟨⟨300466,746496⟩,3641⟩,10,[],[⟨⟨⟨7596946,18874368⟩,21,false⟩,none⟩,⟨⟨⟨273490066,679477248⟩,23,true⟩,none⟩,⟨⟨⟨60775570,150994944⟩,24,true⟩,none⟩,⟨⟨⟨615354130,1528823808⟩,21,true⟩,none⟩,⟨⟨⟨1093962898,2717908992⟩,25,false⟩,none⟩,⟨⟨⟨136745362,339738624⟩,22,true⟩,none⟩]⟩
private theorem lookup25 : Row314CompFiveGraph.book.get 25=some n25 := by rfl
private def n40 : Node := ⟨⟨⟨1190962,1492992⟩,58255⟩,11,[],[⟨⟨⟨15417463186,19327352832⟩,31,false⟩,none⟩,⟨⟨⟨69378584338,86973087744⟩,30,true⟩,none⟩]⟩
private theorem lookup40 : Row314CompFiveGraph.book.get 40=some n40 := by rfl
private def n49 : Node := ⟨⟨⟨268210,1119744⟩,100663296⟩,9,[],[⟨⟨⟨6944162194,28991029248⟩,30,false⟩,none⟩,⟨⟨⟨55553297554,231928233984⟩,33,true⟩,none⟩,⟨⟨⟨31248729874,130459631616⟩,29,false⟩,none⟩,⟨⟨⟨249989838994,1043677052928⟩,32,true⟩,none⟩,⟨⟨⟨26998902612370,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨124994919826,521838526464⟩,31,true⟩,none⟩,⟨⟨⟨46873097362,195689447424⟩,28,false⟩,none⟩,⟨⟨⟨732392146,3057647616⟩,22,true⟩,none⟩,⟨⟨⟨488261458,2038431744⟩,23,false⟩,none⟩,⟨⟨⟨37035535762,154618822656⟩,34,false⟩,none⟩,⟨⟨⟨19774589842,82556485632⟩,22,true⟩,none⟩,⟨⟨⟨46873101970,195689447424⟩,28,true⟩,none⟩]⟩
private theorem lookup49 : Row314CompFiveGraph.book.get 49=some n49 := by rfl
private def n70 : Node := ⟨⟨⟨388018,746496⟩,11728300729437⟩,10,[40],[⟨⟨⟨5023050130,9663676416⟩,30,false⟩,none⟩,⟨⟨⟨271244706706,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨2169957653650,4174708211712⟩,34,true⟩,none⟩,⟨⟨⟨29294428325266,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨78118475537458,150289495621632⟩,36,true⟩,some 0⟩,⟨⟨⟨723319217938,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨15069151378,28991029248⟩,30,false⟩,none⟩]⟩
private theorem lookup70 : Row314CompFiveGraph.book.get 70=some n70 := by rfl
private def n87 : Node := ⟨⟨⟨15922,124416⟩,5435931856⟩,9,[],[⟨⟨⟨28306,221184⟩,13,false⟩,none⟩,⟨⟨⟨226450,1769472⟩,16,true⟩,none⟩,⟨⟨⟨127378,995328⟩,12,false⟩,none⟩,⟨⟨⟨1019026,7962624⟩,15,true⟩,none⟩,⟨⟨⟨9661906,75497472⟩,23,false⟩,none⟩,⟨⟨⟨380350663570,2972033482752⟩,24,false⟩,none⟩,⟨⟨⟨13692623888530,106993205379072⟩,26,true⟩,none⟩,⟨⟨⟨5409431659666,42268920643584⟩,31,true⟩,none⟩,⟨⟨⟨1352357914258,10567230160896⟩,29,false⟩,none⟩,⟨⟨⟨89044142482,695784701952⟩,33,true⟩,none⟩,⟨⟨⟨86550907006738,676302730297344⟩,35,false⟩,none⟩,⟨⟨⟨19233534890386,150289495621632⟩,36,true⟩,none⟩,⟨⟨⟨9893793682,77309411328⟩,33,true⟩,none⟩]⟩
private theorem lookup87 : Row314CompFiveGraph.book.get 87=some n87 := by rfl
private def n91 : Node := ⟨⟨⟨295858,373248⟩,134217747⟩,9,[],[⟨⟨⟨525970,663552⟩,13,false⟩,none⟩,⟨⟨⟨61279928722,77309411328⟩,33,false⟩,none⟩,⟨⟨⟨490239429778,618475290624⟩,36,true⟩,none⟩,⟨⟨⟨392634387154,495338913792⟩,23,false⟩,none⟩,⟨⟨⟨25128600777874,31701690482688⟩,29,true⟩,none⟩,⟨⟨⟨3309116151826,4174708211712⟩,34,true⟩,none⟩,⟨⟨⟨2206077434578,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨1103038717330,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨9927348466834,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨1240918558354,1565515579392⟩,31,true⟩,none⟩,⟨⟨⟨39709394026642,50096498540544⟩,36,true⟩,none⟩,⟨⟨⟨4963674253330,6262062317568⟩,33,true⟩,none⟩,⟨⟨⟨6618232337554,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨1654558084882,2087354105856⟩,33,false⟩,none⟩,⟨⟨⟨51704940178,65229815808⟩,28,true⟩,none⟩]⟩
private theorem lookup91 : Row314CompFiveGraph.book.get 91=some n91 := by rfl
private def n96 : Node := ⟨⟨⟨470962,497664⟩,77309422272⟩,11,[91],[⟨⟨⟨285786514,301989888⟩,25,false⟩,none⟩,⟨⟨⟨585290781586,618475290624⟩,36,false⟩,none⟩,⟨⟨⟨219484042642,231928233984⟩,33,true⟩,none⟩,⟨⟨⟨292645387666,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨60283090,63700992⟩,18,false⟩,none⟩,⟨⟨⟨329226046354,347892350976⟩,32,false⟩,none⟩,⟨⟨⟨585290749330,618475290624⟩,36,true⟩,none⟩,⟨⟨⟨271273906,286654464⟩,17,true⟩,some 0⟩,⟨⟨⟨40188754,42467328⟩,19,true⟩,none⟩,⟨⟨⟨82306580626,86973087744⟩,30,true⟩,none⟩,⟨⟨⟨46297451602,48922361856⟩,26,false⟩,none⟩,⟨⟨⟨3950715869650,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨1714720402,1811939328⟩,26,false⟩,none⟩,⟨⟨⟨13717763218,14495514624⟩,29,true⟩,none⟩]⟩
private theorem lookup96 : Row314CompFiveGraph.book.get 96=some n96 := by rfl
private def n126 : Node := ⟨⟨⟨549298,1119744⟩,147576175988041580544⟩,9,[49, 70, 25],[⟨⟨⟨18962319826,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨143995116178,293534171136⟩,27,false⟩,none⟩,⟨⟨⟨85330439506,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨589803998064562,1202315964973056⟩,39,false⟩,some 0⟩,⟨⟨⟨63997829650,130459631616⟩,29,true⟩,none⟩,⟨⟨⟨21332609938,43486543872⟩,29,true⟩,none⟩,⟨⟨⟨6911765794738,14089640214528⟩,31,false⟩,some 1⟩,⟨⟨⟨36862750905490,75144747810816⟩,35,false⟩,none⟩,⟨⟨⟨18431375450770,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨383986988434,782757789696⟩,30,true⟩,none⟩,⟨⟨⟨18431375464882,37572373905408⟩,34,false⟩,some 2⟩,⟨⟨⟨499983058,1019215872⟩,22,true⟩,none⟩,⟨⟨⟨9481161106,19327352832⟩,31,true⟩,none⟩,⟨⟨⟨1333288594,2717908992⟩,25,false⟩,none⟩,⟨⟨⟨10666308754,21743271936⟩,28,true⟩,none⟩]⟩
private theorem lookup126 : Row314CompFiveGraph.book.get 126=some n126 := by rfl
private def n150 : Node := ⟨⟨⟨779698,1492992⟩,2594075858162648654⟩,11,[96],[⟨⟨⟨1261687186,2415919104⟩,28,false⟩,none⟩,⟨⟨⟨10093497490,19327352832⟩,31,true⟩,none⟩,⟨⟨⟨4258194130,8153726976⟩,25,false⟩,none⟩,⟨⟨⟨161495955154,309237645312⟩,35,true⟩,none⟩,⟨⟨⟨26162344757170,50096498540544⟩,36,true⟩,some 0⟩,⟨⟨⟨306589977298,587068342272⟩,28,false⟩,none⟩,⟨⟨⟨726731797906,1391569403904⟩,34,false⟩,none⟩,⟨⟨⟨15140245906,28991029248⟩,30,true⟩,none⟩,⟨⟨⟨29570770,56623104⟩,21,false⟩,none⟩]⟩
private theorem lookup150 : Row314CompFiveGraph.book.get 150=some n150 := by rfl
private def n153 : Node := ⟨⟨⟨1286578,1492992⟩,127504151657738147677151⟩,11,[87, 150, 11],[⟨⟨⟨2081907730,2415919104⟩,28,false⟩,none⟩,⟨⟨⟨599589426322,695784701952⟩,33,false⟩,none⟩,⟨⟨⟨31618973746,36691771392⟩,24,false⟩,some 0⟩,⟨⟨⟨7026438610,8153726976⟩,25,true⟩,none⟩,⟨⟨⟨63237948850,73383542784⟩,25,true⟩,some 1⟩,⟨⟨⟨5269829266,6115295232⟩,23,true⟩,none⟩,⟨⟨⟨138950578,161243136⟩,13,true⟩,some 2⟩]⟩
private theorem lookup153 : Row314CompFiveGraph.book.get 153=some n153 := by rfl
private def n384 : Node := ⟨⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩,11,[153, 126, 127],[⟨⟨⟨496222634386,618475290624⟩,36,false⟩,none⟩,⟨⟨⟨1627858352115730,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨964656801253810,1202315964973056⟩,39,true⟩,some 0⟩,⟨⟨⟨180873150263218,225434243432448⟩,35,true⟩,some 1⟩,⟨⟨⟨88316967826,110075314176⟩,24,false⟩,none⟩,⟨⟨⟨11304571882258,14089640214528⟩,31,true⟩,none⟩,⟨⟨⟨992445268114,1236950581248⟩,37,false⟩,none⟩,⟨⟨⟨129370546,161243136⟩,13,false⟩,some 2⟩,⟨⟨⟨484592338,603979776⟩,26,false⟩,none⟩,⟨⟨⟨3876738706,4831838208⟩,29,true⟩,none⟩,⟨⟨⟨17036434,21233664⟩,18,false⟩,none⟩]⟩
private theorem lookup384 : Row314CompFiveGraph.book.get 384=some n384 := by rfl
private def n1453 : Node := ⟨⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,12,[384],[⟨⟨⟨17875665298,19327352832⟩,31,false⟩,none⟩,⟨⟨⟨143005322386,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨80440493842,86973087744⟩,30,false⟩,none⟩,⟨⟨⟨160880987026,173946175488⟩,31,false⟩,none⟩,⟨⟨⟨7722287378578,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨4343786623378,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨34750292987026,37572373905408⟩,34,true⟩,none⟩,⟨⟨⟨241321479058,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨2895857749810,3131031158784⟩,32,false⟩,some 0⟩,⟨⟨⟨50903749522,55037657088⟩,23,true⟩,none⟩]⟩
private theorem lookup1453 : Row314CompFiveGraph.book.get 1453=some n1453 := by rfl
private def e70_4 : Edge := ⟨⟨⟨78118475537458,150289495621632⟩,36,true⟩,some 0⟩
private def d70_4 : Claim := ⟨⟨1190962,1492992⟩,58255⟩
private theorem via70_4 (u c : ℕ)
    (hit : Used 40 (52323438+100663296*u) c) : Used 70 u c := by
  apply Terminal.via lookup70 (show e70_4 ∈ n70.edges by simp [e70_4,n70])
    (k:=0) (d:=d70_4) (j:=40) (by rfl) (by rfl) (by simp [n70]) (by rfl)
  exact hit
private def e96_7 : Edge := ⟨⟨⟨271273906,286654464⟩,17,true⟩,some 0⟩
private def d96_7 : Claim := ⟨⟨295858,373248⟩,134217747⟩
private theorem via96_7 (u c : ℕ)
    (hit : Used 91 (726+768*u) c) : Used 96 u c := by
  apply Terminal.via lookup96 (show e96_7 ∈ n96.edges by simp [e96_7,n96])
    (k:=0) (d:=d96_7) (j:=91) (by rfl) (by rfl) (by simp [n96]) (by rfl)
  exact hit
private def e126_3 : Edge := ⟨⟨⟨589803998064562,1202315964973056⟩,39,false⟩,some 0⟩
private def d126_3 : Claim := ⟨⟨268210,1119744⟩,100663296⟩
private theorem via126_3 (u c : ℕ)
    (hit : Used 49 (526731108+1073741824*u) c) : Used 126 u c := by
  apply Terminal.via lookup126 (show e126_3 ∈ n126.edges by simp [e126_3,n126])
    (k:=0) (d:=d126_3) (j:=49) (by rfl) (by rfl) (by simp [n126]) (by rfl)
  exact hit
private def e126_6 : Edge := ⟨⟨⟨6911765794738,14089640214528⟩,31,false⟩,some 1⟩
private def d126_6 : Claim := ⟨⟨388018,746496⟩,11728300729437⟩
private theorem via126_6 (u c : ℕ)
    (hit : Used 70 (9258945+18874368*u) c) : Used 126 u c := by
  apply Terminal.via lookup126 (show e126_6 ∈ n126.edges by simp [e126_6,n126])
    (k:=1) (d:=d126_6) (j:=70) (by rfl) (by rfl) (by simp [n126]) (by rfl)
  exact hit
private def e126_10 : Edge := ⟨⟨⟨18431375464882,37572373905408⟩,34,false⟩,some 2⟩
private def d126_10 : Claim := ⟨⟨300466,746496⟩,3641⟩
private theorem via126_10 (u c : ℕ)
    (hit : Used 25 (24690521+50331648*u) c) : Used 126 u c := by
  apply Terminal.via lookup126 (show e126_10 ∈ n126.edges by simp [e126_10,n126])
    (k:=2) (d:=d126_10) (j:=25) (by rfl) (by rfl) (by simp [n126]) (by rfl)
  exact hit
private def e150_4 : Edge := ⟨⟨⟨26162344757170,50096498540544⟩,36,true⟩,some 0⟩
private def d150_4 : Claim := ⟨⟨470962,497664⟩,77309422272⟩
private theorem via150_4 (u c : ℕ)
    (hit : Used 96 (52570297+100663296*u) c) : Used 150 u c := by
  apply Terminal.via lookup150 (show e150_4 ∈ n150.edges by simp [e150_4,n150])
    (k:=0) (d:=d150_4) (j:=96) (by rfl) (by rfl) (by simp [n150]) (by rfl)
  exact hit
private def e153_2 : Edge := ⟨⟨⟨31618973746,36691771392⟩,24,false⟩,some 0⟩
private def d153_2 : Claim := ⟨⟨15922,124416⟩,5435931856⟩
private theorem via153_2 (u c : ℕ)
    (hit : Used 87 (254139+294912*u) c) : Used 153 u c := by
  apply Terminal.via lookup153 (show e153_2 ∈ n153.edges by simp [e153_2,n153])
    (k:=0) (d:=d153_2) (j:=87) (by rfl) (by rfl) (by simp [n153]) (by rfl)
  exact hit
private def e153_4 : Edge := ⟨⟨⟨63237948850,73383542784⟩,25,true⟩,some 1⟩
private def d153_4 : Claim := ⟨⟨779698,1492992⟩,2594075858162648654⟩
private theorem via153_4 (u c : ℕ)
    (hit : Used 150 (42356+49152*u) c) : Used 153 u c := by
  apply Terminal.via lookup153 (show e153_4 ∈ n153.edges by simp [e153_4,n153])
    (k:=1) (d:=d153_4) (j:=150) (by rfl) (by rfl) (by simp [n153]) (by rfl)
  exact hit
private def e153_6 : Edge := ⟨⟨⟨138950578,161243136⟩,13,true⟩,some 2⟩
private def d153_6 : Claim := ⟨⟨102322,1119744⟩,68⟩
private theorem via153_6 (u c : ℕ)
    (hit : Used 11 (124+144*u) c) : Used 153 u c := by
  apply Terminal.via lookup153 (show e153_6 ∈ n153.edges by simp [e153_6,n153])
    (k:=2) (d:=d153_6) (j:=11) (by rfl) (by rfl) (by simp [n153]) (by rfl)
  exact hit
private def e384_2 : Edge := ⟨⟨⟨964656801253810,1202315964973056⟩,39,true⟩,some 0⟩
private def d384_2 : Claim := ⟨⟨1286578,1492992⟩,127504151657738147677151⟩
private theorem via384_2 (u c : ℕ)
    (hit : Used 153 (646123221+805306368*u) c) : Used 384 u c := by
  apply Terminal.via lookup384 (show e384_2 ∈ n384.edges by simp [e384_2,n384])
    (k:=0) (d:=d384_2) (j:=153) (by rfl) (by rfl) (by simp [n384]) (by rfl)
  exact hit
private def e384_3 : Edge := ⟨⟨⟨180873150263218,225434243432448⟩,35,true⟩,some 1⟩
private def d384_3 : Claim := ⟨⟨549298,1119744⟩,147576175988041580544⟩
private theorem via384_3 (u c : ℕ)
    (hit : Used 126 (161530805+201326592*u) c) : Used 384 u c := by
  apply Terminal.via lookup384 (show e384_3 ∈ n384.edges by simp [e384_3,n384])
    (k:=1) (d:=d384_3) (j:=126) (by rfl) (by rfl) (by simp [n384]) (by rfl)
  exact hit
private def e1453_8 : Edge := ⟨⟨⟨2895857749810,3131031158784⟩,32,false⟩,some 0⟩
private def d1453_8 : Claim := ⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩
private theorem via1453_8 (u c : ℕ)
    (hit : Used 384 (1939633+2097152*u) c) : Used 1453 u c := by
  apply Terminal.via lookup1453 (show e1453_8 ∈ n1453.edges by simp [e1453_8,n1453])
    (k:=0) (d:=d1453_8) (j:=384) (by rfl) (by rfl) (by simp [n1453]) (by rfl)
  exact hit
private def form9 : Form := ⟨3935338908882836819986,4254928870345606692864⟩
private def primitive9 : Edge := ⟨⟨⟨1627858352115730,2028908190892032⟩,35,false⟩,none⟩
private theorem used9 (t : ℕ) : Used 1453 t (value form9 t) := by
  apply via1453_8
  have hit := Terminal.primitive (header:=header) lookup384
    (show primitive9 ∈ n384.edges by simp [primitive9,n384])
    (show primitive9.prior=none by rfl) (u:=(1939633+2097152*t))
  convert hit using 1 <;> (try dsimp [form9,primitive9,value]) <;> ring
private def form10 : Form := ⟨3773664317988778693583890,4080124641199373464633344⟩
private def primitive10 : Edge := ⟨⟨⟨2081907730,2415919104⟩,28,false⟩,none⟩
private theorem used10 (t : ℕ) : Used 1453 t (value form10 t) := by
  apply via1453_8
  apply via384_2
  have hit := Terminal.primitive (header:=header) lookup153
    (show primitive10 ∈ n153.edges by simp [primitive10,n153])
    (show primitive10.prior=none by rfl) (u:=(1561999452606165+1688849860263936*t))
  convert hit using 1 <;> (try dsimp [form10,primitive10,value]) <;> ring
private def form11 : Form := ⟨1086815323580768263752160402,1175075896665419557814403072⟩
private def primitive11 : Edge := ⟨⟨⟨599589426322,695784701952⟩,33,false⟩,none⟩
private theorem used11 (t : ℕ) : Used 1453 t (value form11 t) := by
  apply via1453_8
  apply via384_2
  have hit := Terminal.primitive (header:=header) lookup153
    (show primitive11 ∈ n153.edges by simp [primitive11,n153])
    (show primitive11.prior=none by rfl) (u:=(1561999452606165+1688849860263936*t))
  convert hit using 1 <;> (try dsimp [form11,primitive11,value]) <;> ring
private def form12 : Form := ⟨101888936585697024726765202,110163365312383083545100288⟩
private def primitive12 : Edge := ⟨⟨⟨28306,221184⟩,13,false⟩,none⟩
private theorem used12 (t : ℕ) : Used 1453 t (value form12 t) := by
  apply via1453_8
  apply via384_2
  apply via153_2
  have hit := Terminal.primitive (header:=header) lookup87
    (show primitive12 ∈ n87.edges by simp [primitive12,n87])
    (show primitive12.prior=none by rfl) (u:=(460652382566989586619+498062089990157893632*t))
  convert hit using 1 <;> (try dsimp [form12,primitive12,value]) <;> ring
private def form13 : Form := ⟨815111492685576197814121618,881306922499064668360802304⟩
private def primitive13 : Edge := ⟨⟨⟨226450,1769472⟩,16,true⟩,none⟩
private theorem used13 (t : ℕ) : Used 1453 t (value form13 t) := by
  apply via1453_8
  apply via384_2
  apply via153_2
  have hit := Terminal.primitive (header:=header) lookup87
    (show primitive13 ∈ n87.edges by simp [primitive13,n87])
    (show primitive13.prior=none by rfl) (u:=(460652382566989586619+498062089990157893632*t))
  convert hit using 1 <;> (try dsimp [form13,primitive13,value]) <;> ring
private def form14 : Form := ⟨458500214635636611270443410,495735143905723875952951296⟩
private def primitive14 : Edge := ⟨⟨⟨127378,995328⟩,12,false⟩,none⟩
private theorem used14 (t : ℕ) : Used 1453 t (value form14 t) := by
  apply via1453_8
  apply via384_2
  apply via153_2
  have hit := Terminal.primitive (header:=header) lookup87
    (show primitive14 ∈ n87.edges by simp [primitive14,n87])
    (show primitive14.prior=none by rfl) (u:=(460652382566989586619+498062089990157893632*t))
  convert hit using 1 <;> (try dsimp [form14,primitive14,value]) <;> ring
private def form30 : Form := ⟨2333918135785528653685147010268184978,2523456273247926227465821216000966656⟩
private def primitive30 : Edge := ⟨⟨⟨285786514,301989888⟩,25,false⟩,none⟩
private theorem used30 (t : ℕ) : Used 1453 t (value form30 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  apply via150_4
  have hit := Terminal.primitive (header:=header) lookup96
    (show primitive30 ∈ n96.edges by simp [primitive30,n96])
    (show primitive30.prior=none by rfl) (u:=(7728464523241018764459911353+8356095265176316855569088512*t))
  convert hit using 1 <;> (try dsimp [form30,primitive30,value]) <;> ring
private def form33 : Form := ⟨2389932171044381341373590538514621414802,2584019223805876456925000925184989855744⟩
private def primitive33 : Edge := ⟨⟨⟨292645387666,309237645312⟩,35,false⟩,none⟩
private theorem used33 (t : ℕ) : Used 1453 t (value form33 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  apply via150_4
  have hit := Terminal.primitive (header:=header) lookup96
    (show primitive33 ∈ n96.edges by simp [primitive33,n96])
    (show primitive33.prior=none by rfl) (u:=(7728464523241018764459911353+8356095265176316855569088512*t))
  convert hit using 1 <;> (try dsimp [form33,primitive33,value]) <;> ring
private def form35 : Form := ⟨2688673692424929009045289355828949076882,2907021626781611014040626040833113587712⟩
private def primitive35 : Edge := ⟨⟨⟨329226046354,347892350976⟩,32,false⟩,none⟩
private theorem used35 (t : ℕ) : Used 1453 t (value form35 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  apply via150_4
  have hit := Terminal.primitive (header:=header) lookup96
    (show primitive35 ∈ n96.edges by simp [primitive35,n96])
    (show primitive35.prior=none by rfl) (u:=(7728464523241018764459911353+8356095265176316855569088512*t))
  convert hit using 1 <;> (try dsimp [form35,primitive35,value]) <;> ring
private def form36 : Form := ⟨4779864342088762682747181077029242803602,5168038447611752913850001850369979711488⟩
private def primitive36 : Edge := ⟨⟨⟨585290749330,618475290624⟩,36,true⟩,none⟩
private theorem used36 (t : ℕ) : Used 1453 t (value form36 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  apply via150_4
  have hit := Terminal.primitive (header:=header) lookup96
    (show primitive36 ∈ n96.edges by simp [primitive36,n96])
    (show primitive36.prior=none by rfl) (u:=(7728464523241018764459911353+8356095265176316855569088512*t))
  convert hit using 1 <;> (try dsimp [form36,primitive36,value]) <;> ring
private def form37 : Form := ⟨3938486854138079603093685579827562130,4258332461105875508848573302001631232⟩
private def primitive37 : Edge := ⟨⟨⟨525970,663552⟩,13,false⟩,none⟩
private theorem used37 (t : ℕ) : Used 1453 t (value form37 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  apply via150_4
  apply via96_7
  have hit := Terminal.primitive (header:=header) lookup91
    (show primitive37 ∈ n91.edges by simp [primitive37,n91])
    (show primitive37.prior=none by rfl) (u:=(5935460753849102411105211919830+6417481163655411345077059977216*t))
  convert hit using 1 <;> (try dsimp [form37,primitive37,value]) <;> ring
private def form51 : Form := ⟨387169011709189777302521667239368667612818,418611114256551986021850149879968356630528⟩
private def primitive51 : Edge := ⟨⟨⟨51704940178,65229815808⟩,28,true⟩,none⟩
private theorem used51 (t : ℕ) : Used 1453 t (value form51 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  apply via150_4
  apply via96_7
  have hit := Terminal.primitive (header:=header) lookup91
    (show primitive51 ∈ n91.edges by simp [primitive51,n91])
    (show primitive51.prior=none by rfl) (u:=(5935460753849102411105211919830+6417481163655411345077059977216*t))
  convert hit using 1 <;> (try dsimp [form51,primitive51,value]) <;> ring
private def form56 : Form := ⟨14003508814713171922110882061609111186,15140737639487557364794927296005799936⟩
private def primitive56 : Edge := ⟨⟨⟨1714720402,1811939328⟩,26,false⟩,none⟩
private theorem used56 (t : ℕ) : Used 1453 t (value form56 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  apply via150_4
  have hit := Terminal.primitive (header:=header) lookup96
    (show primitive56 ∈ n96.edges by simp [primitive56,n96])
    (show primitive56.prior=none by rfl) (u:=(7728464523241018764459911353+8356095265176316855569088512*t))
  convert hit using 1 <;> (try dsimp [form56,primitive56,value]) <;> ring
private def form57 : Form := ⟨112028070517705375376887056492872889490,121125901115900458918359418368046399488⟩
private def primitive57 : Edge := ⟨⟨⟨13717763218,14495514624⟩,29,true⟩,none⟩
private theorem used57 (t : ℕ) : Used 1453 t (value form57 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  apply via150_4
  have hit := Terminal.primitive (header:=header) lookup96
    (show primitive57 ∈ n96.edges by simp [primitive57,n96])
    (show primitive57.prior=none by rfl) (u:=(7728464523241018764459911353+8356095265176316855569088512*t))
  convert hit using 1 <;> (try dsimp [form57,primitive57,value]) <;> ring
private def form58 : Form := ⟨45072405099541621434330203015890,48732747586508279901678924201984⟩
private def primitive58 : Edge := ⟨⟨⟨306589977298,587068342272⟩,28,false⟩,none⟩
private theorem used58 (t : ℕ) : Used 1453 t (value form58 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  have hit := Terminal.primitive (header:=header) lookup150
    (show primitive58 ∈ n150.edges by simp [primitive58,n150])
    (show primitive58.prior=none by rfl) (u:=(76775397094498264436+83010348331692982272*t))
  convert hit using 1 <;> (try dsimp [form58,primitive58,value]) <;> ring
private def form60 : Form := ⟨2225797782693413404164454470034,2406555436370779254403897491456⟩
private def primitive60 : Edge := ⟨⟨⟨15140245906,28991029248⟩,30,true⟩,none⟩
private theorem used60 (t : ℕ) : Used 1453 t (value form60 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  have hit := Terminal.primitive (header:=header) lookup150
    (show primitive60 ∈ n150.edges by simp [primitive60,n150])
    (show primitive60.prior=none by rfl) (u:=(76775397094498264436+83010348331692982272*t))
  convert hit using 1 <;> (try dsimp [form60,primitive60,value]) <;> ring
private def form61 : Form := ⟨4347261294323073055008700114,4700303586661678231257612288⟩
private def primitive61 : Edge := ⟨⟨⟨29570770,56623104⟩,21,false⟩,none⟩
private theorem used61 (t : ℕ) : Used 1453 t (value form61 t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  have hit := Terminal.primitive (header:=header) lookup150
    (show primitive61 ∈ n150.edges by simp [primitive61,n150])
    (show primitive61.prior=none by rfl) (u:=(76775397094498264436+83010348331692982272*t))
  convert hit using 1 <;> (try dsimp [form61,primitive61,value]) <;> ring
private def form62 : Form := ⟨9552087804909096068134546,10327815498035914082353152⟩
private def primitive62 : Edge := ⟨⟨⟨5269829266,6115295232⟩,23,true⟩,none⟩
private theorem used62 (t : ℕ) : Used 1453 t (value form62 t) := by
  apply via1453_8
  apply via384_2
  have hit := Terminal.primitive (header:=header) lookup153
    (show primitive62 ∈ n153.edges by simp [primitive62,n153])
    (show primitive62.prior=none by rfl) (u:=(1561999452606165+1688849860263936*t))
  convert hit using 1 <;> (try dsimp [form62,primitive62,value]) <;> ring
private def form63 : Form := ⟨265335772358586001892626,286883763834330946732032⟩
private def primitive63 : Edge := ⟨⟨⟨107794,1179648⟩,17,false⟩,none⟩
private theorem used63 (t : ℕ) : Used 1453 t (value form63 t) := by
  apply via1453_8
  apply via384_2
  apply via153_6
  have hit := Terminal.primitive (header:=header) lookup11
    (show primitive63 ∈ n11.edges by simp [primitive63,n11])
    (show primitive63.prior=none by rfl) (u:=(224927921175287884+243194379878006784*t))
  convert hit using 1 <;> (try dsimp [form63,primitive63,value]) <;> ring
private def form66 : Form := ⟨114625053658909160191236754,123933785976430968988237824⟩
private def primitive66 : Edge := ⟨⟨⟨143995116178,293534171136⟩,27,false⟩,none⟩
private theorem used66 (t : ℕ) : Used 1453 t (value form66 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show primitive66 ∈ n126.edges by simp [primitive66,n126])
    (show primitive66.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [form66,primitive66,value]) <;> ring
private def form67 : Form := ⟨67925957723798020854066514,73442243541588722363400192⟩
private def primitive67 : Edge := ⟨⟨⟨85330439506,173946175488⟩,31,true⟩,none⟩
private theorem used67 (t : ℕ) : Used 1453 t (value form67 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show primitive67 ∈ n126.edges by simp [primitive67,n126])
    (show primitive67.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [form67,primitive67,value]) <;> ring
private def form68 : Form := ⟨12155823623882962519905907914539410,13143001423166282434717818833338368⟩
private def primitive68 : Edge := ⟨⟨⟨6944162194,28991029248⟩,30,false⟩,none⟩
private theorem used68 (t : ℕ) : Used 1453 t (value form68 t) := by
  apply via1453_8
  apply via384_3
  apply via126_3
  have hit := Terminal.primitive (header:=header) lookup49
    (show primitive68 ∈ n49.edges by simp [primitive68,n49])
    (show primitive68.prior=none by rfl) (u:=(419296035332086548481892+453347182355485940514816*t))
  convert hit using 1 <;> (try dsimp [form68,primitive68,value]) <;> ring
private def form71 : Form := ⟨437609650459786650716612684923418770,473148051233986167649841478000181248⟩
private def primitive71 : Edge := ⟨⟨⟨249989838994,1043677052928⟩,32,true⟩,none⟩
private theorem used71 (t : ℕ) : Used 1453 t (value form71 t) := by
  apply via1453_8
  apply via384_3
  apply via126_3
  have hit := Terminal.primitive (header:=header) lookup49
    (show primitive71 ∈ n49.edges by simp [primitive71,n49])
    (show primitive71.prior=none by rfl) (u:=(419296035332086548481892+453347182355485940514816*t))
  convert hit using 1 <;> (try dsimp [form71,primitive71,value]) <;> ring
private def form72 : Form := ⟨47261842249656958277394169971729228178,51099989533270506106182879624019574784⟩
private def primitive72 : Edge := ⟨⟨⟨26998902612370,112717121716224⟩,34,true⟩,none⟩
private theorem used72 (t : ℕ) : Used 1453 t (value form72 t) := by
  apply via1453_8
  apply via384_3
  apply via126_3
  have hit := Terminal.primitive (header:=header) lookup49
    (show primitive72 ∈ n49.edges by simp [primitive72,n49])
    (show primitive72.prior=none by rfl) (u:=(419296035332086548481892+453347182355485940514816*t))
  convert hit using 1 <;> (try dsimp [form72,primitive72,value]) <;> ring
private def form78 : Form := ⟨34615607116447967488325808084765586,37426750146438358964489413787123712⟩
private def primitive78 : Edge := ⟨⟨⟨19774589842,82556485632⟩,22,true⟩,none⟩
private theorem used78 (t : ℕ) : Used 1453 t (value form78 t) := by
  apply via1453_8
  apply via384_3
  apply via126_3
  have hit := Terminal.primitive (header:=header) lookup49
    (show primitive78 ∈ n49.edges by simp [primitive78,n49])
    (show primitive78.prior=none by rfl) (u:=(419296035332086548481892+453347182355485940514816*t))
  convert hit using 1 <;> (try dsimp [form78,primitive78,value]) <;> ring
private def form79 : Form := ⟨82051809461209997009364878423148178,88715259606372406434345277125033984⟩
private def primitive79 : Edge := ⟨⟨⟨46873101970,195689447424⟩,28,true⟩,none⟩
private theorem used79 (t : ℕ) : Used 1453 t (value form79 t) := by
  apply via1453_8
  apply via384_3
  apply via126_3
  have hit := Terminal.primitive (header:=header) lookup49
    (show primitive79 ∈ n49.edges by simp [primitive79,n49])
    (show primitive79.prior=none by rfl) (u:=(419296035332086548481892+453347182355485940514816*t))
  convert hit using 1 <;> (try dsimp [form79,primitive79,value]) <;> ring
private def form80 : Form := ⟨50944468292848515640549906,55081682656191541772550144⟩
private def primitive80 : Edge := ⟨⟨⟨63997829650,130459631616⟩,29,true⟩,none⟩
private theorem used80 (t : ℕ) : Used 1453 t (value form80 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show primitive80 ∈ n126.edges by simp [primitive80,n126])
    (show primitive80.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [form80,primitive80,value]) <;> ring
private def form81 : Form := ⟨16981489430949505213516690,18360560885397180590850048⟩
private def primitive81 : Edge := ⟨⟨⟨21332609938,43486543872⟩,29,true⟩,none⟩
private theorem used81 (t : ℕ) : Used 1453 t (value form81 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show primitive81 ∈ n126.edges by simp [primitive81,n126])
    (show primitive81.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [form81,primitive81,value]) <;> ring
private def form82 : Form := ⟨71225529046189233515076170131858,77009773963864936140924719726592⟩
private def primitive82 : Edge := ⟨⟨⟨5023050130,9663676416⟩,30,false⟩,none⟩
private theorem used82 (t : ℕ) : Used 1453 t (value form82 t) := by
  apply via1453_8
  apply via384_3
  apply via126_6
  have hit := Terminal.primitive (header:=header) lookup70
    (show primitive82 ∈ n70.edges by simp [primitive82,n70])
    (show primitive82.prior=none by rfl) (u:=(7370438121071833860033+7968993439842526298112*t))
  convert hit using 1 <;> (try dsimp [form82,primitive82,value]) <;> ring
private def form85 : Form := ⟨415387285397375609859924224208962962,449121001757260307573872965445484544⟩
private def primitive85 : Edge := ⟨⟨⟨29294428325266,56358560858112⟩,33,true⟩,none⟩
private theorem used85 (t : ℕ) : Used 1453 t (value form85 t) := by
  apply via1453_8
  apply via384_3
  apply via126_6
  have hit := Terminal.primitive (header:=header) lookup70
    (show primitive85 ∈ n70.edges by simp [primitive85,n70])
    (show primitive85.prior=none by rfl) (u:=(7370438121071833860033+7968993439842526298112*t))
  convert hit using 1 <;> (try dsimp [form85,primitive85,value]) <;> ring
private def form86 : Form := ⟨14339593026266288970682465953058070450578,15504115342835258741550005551109939134464⟩
private def primitive86 : Edge := ⟨⟨⟨15417463186,19327352832⟩,31,false⟩,none⟩
private theorem used86 (t : ℕ) : Used 1453 t (value form86 t) := by
  apply via1453_8
  apply via384_3
  apply via126_6
  apply via70_4
  have hit := Terminal.primitive (header:=header) lookup40
    (show primitive86 ∈ n40.edges by simp [primitive86,n40])
    (show primitive86.prior=none by rfl) (u:=(741932594231137849115376772206+802185145456926418134632497152*t))
  convert hit using 1 <;> (try dsimp [form86,primitive86,value]) <;> ring
private def form87 : Form := ⟨64528168618198300368071096788761317027602,69768519042758664336975024979994726105088⟩
private def primitive87 : Edge := ⟨⟨⟨69378584338,86973087744⟩,30,true⟩,none⟩
private theorem used87 (t : ℕ) : Used 1453 t (value form87 t) := by
  apply via1453_8
  apply via384_3
  apply via126_6
  apply via70_4
  have hit := Terminal.primitive (header:=header) lookup40
    (show primitive87 ∈ n40.edges by simp [primitive87,n40])
    (show primitive87.prior=none by rfl) (u:=(741932594231137849115376772206+802185145456926418134632497152*t))
  convert hit using 1 <;> (try dsimp [form87,primitive87,value]) <;> ring
private def form89 : Form := ⟨213676587138567700545228510396562,231029321891594808422774159179776⟩
private def primitive89 : Edge := ⟨⟨⟨15069151378,28991029248⟩,30,false⟩,none⟩
private theorem used89 (t : ℕ) : Used 1453 t (value form89 t) := by
  apply via1453_8
  apply via384_3
  apply via126_6
  have hit := Terminal.primitive (header:=header) lookup70
    (show primitive89 ∈ n70.edges by simp [primitive89,n70])
    (show primitive89.prior=none by rfl) (u:=(7370438121071833860033+7968993439842526298112*t))
  convert hit using 1 <;> (try dsimp [form89,primitive89,value]) <;> ring
private def form92 : Form := ⟨305666809757091093843309970,330490095937149250635300864⟩
private def primitive92 : Edge := ⟨⟨⟨383986988434,782757789696⟩,30,true⟩,none⟩
private theorem used92 (t : ℕ) : Used 1453 t (value form92 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show primitive92 ∈ n126.edges by simp [primitive92,n126])
    (show primitive92.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [form92,primitive92,value]) <;> ring
private def form93 : Form := ⟨370966297115568924557688695698,401092572728463209067316248576⟩
private def primitive93 : Edge := ⟨⟨⟨7596946,18874368⟩,21,false⟩,none⟩
private theorem used93 (t : ℕ) : Used 1453 t (value form93 t) := by
  apply via1453_8
  apply via384_3
  apply via126_10
  have hit := Terminal.primitive (header:=header) lookup25
    (show primitive93 ∈ n25.edges by simp [primitive93,n25])
    (show primitive93.prior=none by rfl) (u:=(19654501656191556960089+21250649172913403461632*t))
  convert hit using 1 <;> (try dsimp [form93,primitive93,value]) <;> ring
private def form94 : Form := ⟨13354786696160481284076793045138,14439332618224675526423384948736⟩
private def primitive94 : Edge := ⟨⟨⟨273490066,679477248⟩,23,true⟩,none⟩
private theorem used94 (t : ℕ) : Used 1453 t (value form94 t) := by
  apply via1453_8
  apply via384_3
  apply via126_10
  have hit := Terminal.primitive (header:=header) lookup25
    (show primitive94 ∈ n25.edges by simp [primitive94,n25])
    (show primitive94.prior=none by rfl) (u:=(19654501656191556960089+21250649172913403461632*t))
  convert hit using 1 <;> (try dsimp [form94,primitive94,value]) <;> ring
private def form97 : Form := ⟨53419146784641925136307172183186,57757330472898702105693539794944⟩
private def primitive97 : Edge := ⟨⟨⟨1093962898,2717908992⟩,25,false⟩,none⟩
private theorem used97 (t : ℕ) : Used 1453 t (value form97 t) := by
  apply via1453_8
  apply via384_3
  apply via126_10
  have hit := Terminal.primitive (header:=header) lookup25
    (show primitive97 ∈ n25.edges by simp [primitive97,n25])
    (show primitive97.prior=none by rfl) (u:=(19654501656191556960089+21250649172913403461632*t))
  convert hit using 1 <;> (try dsimp [form97,primitive97,value]) <;> ring
private def form98 : Form := ⟨6677393348080240642038396522898,7219666309112337763211692474368⟩
private def primitive98 : Edge := ⟨⟨⟨136745362,339738624⟩,22,true⟩,none⟩
private theorem used98 (t : ℕ) : Used 1453 t (value form98 t) := by
  apply via1453_8
  apply via384_3
  apply via126_10
  have hit := Terminal.primitive (header:=header) lookup25
    (show primitive98 ∈ n25.edges by simp [primitive98,n25])
    (show primitive98.prior=none by rfl) (u:=(19654501656191556960089+21250649172913403461632*t))
  convert hit using 1 <;> (try dsimp [form98,primitive98,value]) <;> ring
private def form99 : Form := ⟨398003658537879028441810,430325645751496420098048⟩
private def primitive99 : Edge := ⟨⟨⟨499983058,1019215872⟩,22,true⟩,none⟩
private theorem used99 (t : ℕ) : Used 1453 t (value form99 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show primitive99 ∈ n126.edges by simp [primitive99,n126])
    (show primitive99.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [form99,primitive99,value]) <;> ring
private def form100 : Form := ⟨7547328635977557872675218,8160249282398746929266688⟩
private def primitive100 : Edge := ⟨⟨⟨9481161106,19327352832⟩,31,true⟩,none⟩
private theorem used100 (t : ℕ) : Used 1453 t (value form100 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show primitive100 ∈ n126.edges by simp [primitive100,n126])
    (show primitive100.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [form100,primitive100,value]) <;> ring
private theorem target_facts : TargetFacts targets := by
  intro target known t
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_,used36 t,?_,?_⟩
    all_goals dsimp [OwnOne,form36,value,parent,source,ownerClaim]
    all_goals omega
  · refine ⟨?_,used51 t,?_,?_⟩
    all_goals dsimp [OwnOne,form51,value,parent,source,ownerClaim]
    all_goals omega
  · refine ⟨?_,used87 t,?_,?_⟩
    all_goals dsimp [OwnOne,form87,value,parent,source,ownerClaim]
    all_goals omega
  · refine ⟨?_,used89 t,?_,?_⟩
    all_goals dsimp [OwnOne,form89,value,parent,source,ownerClaim]
    all_goals omega
  · refine ⟨?_,used35 t,?_,?_⟩
    all_goals dsimp [OwnOne,form35,value,parent,source,ownerClaim]
    all_goals omega
  · refine ⟨?_,used11 t,?_,?_⟩
    all_goals dsimp [OwnOne,form11,value,parent,source,ownerClaim]
    all_goals omega
  · refine ⟨?_,used72 t,?_,?_⟩
    all_goals dsimp [OwnOne,form72,value,parent,source,ownerClaim]
    all_goals omega
  · refine ⟨?_,used97 t,?_,?_⟩
    all_goals dsimp [OwnOne,form97,value,parent,source,ownerClaim]
    all_goals omega
  · refine ⟨?_,used60 t,?_,?_⟩
    all_goals dsimp [OwnOne,form60,value,parent,source,ownerClaim]
    all_goals omega


open AffineHelperChain (Chain)
private def chain36 : Chain := ⟨form36,124,[⟨form37,true,109,109⟩,⟨form35,false,120,120⟩],124⟩
private theorem valid36 : chain36.Valid := by decide +kernel
private theorem comparison36 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form37 t))
    (paid1 : Q P (value form35 t))
    : Q P (value form36 t) := by
  apply Chain.sound (C:=chain36) inv valid36 t
  intro g member
  simp only [chain36,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact paid0
  · exact paid1
private def certificate36 : Certificate form36 where
  helpers := [form37,form35]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · refine ⟨?_,used37 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form37,form36,value,parent,source]
      all_goals omega
    · refine ⟨?_,used35 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form35,form36,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison36 inv t
    · exact buy form37 (by simp)
    · exact buy form35 (by simp)
private def chain51 : Chain := ⟨form51,124,[⟨form37,true,109,109⟩,⟨form33,true,123,123⟩],124⟩
private theorem valid51 : chain51.Valid := by decide +kernel
private theorem comparison51 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form37 t))
    (paid1 : Q P (value form33 t))
    : Q P (value form51 t) := by
  apply Chain.sound (C:=chain51) inv valid51 t
  intro g member
  simp only [chain51,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact paid0
  · exact paid1
private def certificate51 : Certificate form51 where
  helpers := [form37,form33]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · refine ⟨?_,used37 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form37,form51,value,parent,source]
      all_goals omega
    · refine ⟨?_,used33 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form33,form51,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison51 inv t
    · exact buy form37 (by simp)
    · exact buy form33 (by simp)
private def chain87 : Chain := ⟨form87,123,[⟨form85,false,101,101⟩,⟨form86,false,124,124⟩],123⟩
private theorem valid87 : chain87.Valid := by decide +kernel
private theorem comparison87 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form85 t))
    (paid1 : Q P (value form86 t))
    : Q P (value form87 t) := by
  apply Chain.sound (C:=chain87) inv valid87 t
  intro g member
  simp only [chain87,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact paid0
  · exact paid1
private def certificate87 : Certificate form87 where
  helpers := [form85,form86]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · refine ⟨?_,used85 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form85,form87,value,parent,source]
      all_goals omega
    · refine ⟨?_,used86 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form86,form87,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison87 inv t
    · exact buy form85 (by simp)
    · exact buy form86 (by simp)
private def chain89 : Chain := ⟨form89,98,[⟨form82,true,98,98⟩,⟨form81,false,76,76⟩,⟨form92,false,77,77⟩],98⟩
private theorem valid89 : chain89.Valid := by decide +kernel
private theorem comparison89 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form82 t))
    (paid1 : Q P (value form81 t))
    (paid2 : Q P (value form92 t))
    : Q P (value form89 t) := by
  apply Chain.sound (C:=chain89) inv valid89 t
  intro g member
  simp only [chain89,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact paid0
  · exact paid1
  · exact paid2
private def certificate89 : Certificate form89 where
  helpers := [form82,form81,form92]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨?_,used82 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form82,form89,value,parent,source]
      all_goals omega
    · refine ⟨?_,used81 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form81,form89,value,parent,source]
      all_goals omega
    · refine ⟨?_,used92 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form92,form89,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison89 inv t
    · exact buy form82 (by simp)
    · exact buy form81 (by simp)
    · exact buy form92 (by simp)
private def chain35 : Chain := ⟨form35,120,[⟨form30,true,113,113⟩,⟨form58,false,91,91⟩,⟨form57,false,117,117⟩,⟨form56,true,114,114⟩],120⟩
private theorem valid35 : chain35.Valid := by decide +kernel
private theorem comparison35 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form30 t))
    (paid1 : Q P (value form58 t))
    (paid2 : Q P (value form57 t))
    (paid3 : Q P (value form56 t))
    : Q P (value form35 t) := by
  apply Chain.sound (C:=chain35) inv valid35 t
  intro g member
  simp only [chain35,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
private def certificate35 : Certificate form35 where
  helpers := [form30,form58,form57,form56]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨?_,used30 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form30,form35,value,parent,source]
      all_goals omega
    · refine ⟨?_,used58 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form58,form35,value,parent,source]
      all_goals omega
    · refine ⟨?_,used57 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form57,form35,value,parent,source]
      all_goals omega
    · refine ⟨?_,used56 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form56,form35,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison35 inv t
    · exact buy form30 (by simp)
    · exact buy form58 (by simp)
    · exact buy form57 (by simp)
    · exact buy form56 (by simp)
private def chain11 : Chain := ⟨form11,82,[⟨form10,true,77,77⟩,⟨form9,false,56,56⟩,⟨form63,false,70,70⟩,⟨form62,false,72,72⟩,⟨form13,false,80,80⟩,⟨form12,true,77,77⟩],82⟩
private theorem valid11 : chain11.Valid := by decide +kernel
private theorem comparison11 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form10 t))
    (paid1 : Q P (value form9 t))
    (paid2 : Q P (value form63 t))
    (paid3 : Q P (value form62 t))
    (paid4 : Q P (value form13 t))
    (paid5 : Q P (value form12 t))
    : Q P (value form11 t) := by
  apply Chain.sound (C:=chain11) inv valid11 t
  intro g member
  simp only [chain11,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
private def certificate11 : Certificate form11 where
  helpers := [form10,form9,form63,form62,form13,form12]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_,used10 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form10,form11,value,parent,source]
      all_goals omega
    · refine ⟨?_,used9 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form9,form11,value,parent,source]
      all_goals omega
    · refine ⟨?_,used63 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form63,form11,value,parent,source]
      all_goals omega
    · refine ⟨?_,used62 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form62,form11,value,parent,source]
      all_goals omega
    · refine ⟨?_,used13 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form13,form11,value,parent,source]
      all_goals omega
    · refine ⟨?_,used12 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form12,form11,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison11 inv t
    · exact buy form10 (by simp)
    · exact buy form9 (by simp)
    · exact buy form63 (by simp)
    · exact buy form62 (by simp)
    · exact buy form13 (by simp)
    · exact buy form12 (by simp)
private def chain72 : Chain := ⟨form72,111,[⟨form78,true,99,99⟩,⟨form79,true,105,105⟩,⟨form66,false,74,74⟩,⟨form67,true,78,78⟩,⟨form68,false,107,107⟩,⟨form71,true,109,109⟩],111⟩
private theorem valid72 : chain72.Valid := by decide +kernel
private theorem comparison72 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form78 t))
    (paid1 : Q P (value form79 t))
    (paid2 : Q P (value form66 t))
    (paid3 : Q P (value form67 t))
    (paid4 : Q P (value form68 t))
    (paid5 : Q P (value form71 t))
    : Q P (value form72 t) := by
  apply Chain.sound (C:=chain72) inv valid72 t
  intro g member
  simp only [chain72,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
private def certificate72 : Certificate form72 where
  helpers := [form78,form79,form66,form67,form68,form71]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_,used78 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form78,form72,value,parent,source]
      all_goals omega
    · refine ⟨?_,used79 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form79,form72,value,parent,source]
      all_goals omega
    · refine ⟨?_,used66 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form66,form72,value,parent,source]
      all_goals omega
    · refine ⟨?_,used67 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form67,form72,value,parent,source]
      all_goals omega
    · refine ⟨?_,used68 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form68,form72,value,parent,source]
      all_goals omega
    · refine ⟨?_,used71 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form71,form72,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison72 inv t
    · exact buy form78 (by simp)
    · exact buy form79 (by simp)
    · exact buy form66 (by simp)
    · exact buy form67 (by simp)
    · exact buy form68 (by simp)
    · exact buy form71 (by simp)
private def chain97 : Chain := ⟨form97,96,[⟨form94,false,94,94⟩,⟨form93,true,92,92⟩,⟨form80,false,76,76⟩,⟨form100,false,78,78⟩,⟨form99,false,69,69⟩,⟨form98,false,93,93⟩],96⟩
private theorem valid97 : chain97.Valid := by decide +kernel
private theorem comparison97 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form94 t))
    (paid1 : Q P (value form93 t))
    (paid2 : Q P (value form80 t))
    (paid3 : Q P (value form100 t))
    (paid4 : Q P (value form99 t))
    (paid5 : Q P (value form98 t))
    : Q P (value form97 t) := by
  apply Chain.sound (C:=chain97) inv valid97 t
  intro g member
  simp only [chain97,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
private def certificate97 : Certificate form97 where
  helpers := [form94,form93,form80,form100,form99,form98]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_,used94 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form94,form97,value,parent,source]
      all_goals omega
    · refine ⟨?_,used93 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form93,form97,value,parent,source]
      all_goals omega
    · refine ⟨?_,used80 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form80,form97,value,parent,source]
      all_goals omega
    · refine ⟨?_,used100 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form100,form97,value,parent,source]
      all_goals omega
    · refine ⟨?_,used99 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form99,form97,value,parent,source]
      all_goals omega
    · refine ⟨?_,used98 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form98,form97,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison97 inv t
    · exact buy form94 (by simp)
    · exact buy form93 (by simp)
    · exact buy form80 (by simp)
    · exact buy form100 (by simp)
    · exact buy form99 (by simp)
    · exact buy form98 (by simp)
private def chain60 : Chain := ⟨form60,93,[⟨form61,false,84,84⟩,⟨form14,false,76,76⟩],93⟩
private theorem valid60 : chain60.Valid := by decide +kernel
private theorem comparison60 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid0 : Q P (value form61 t))
    (paid1 : Q P (value form14 t))
    : Q P (value form60 t) := by
  apply Chain.sound (C:=chain60) inv valid60 t
  intro g member
  simp only [chain60,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact paid0
  · exact paid1
private def certificate60 : Certificate form60 where
  helpers := [form61,form14]
  helper_facts := by
    intro helper member t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · refine ⟨?_,used61 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form61,form60,value,parent,source]
      all_goals omega
    · refine ⟨?_,used14 t,?_,?_,?_,?_⟩
      all_goals dsimp [OwnOne,form14,form60,value,parent,source]
      all_goals omega
  comparison := by
    intro P inv t buy
    apply comparison60 inv t
    · exact buy form61 (by simp)
    · exact buy form14 (by simp)
private theorem certificates {target : ThreeHeightSixGateCertificates.Form}
    (known : target ∈ targets) : Nonempty (Certificate target) := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨certificate36⟩
  · exact ⟨certificate51⟩
  · exact ⟨certificate87⟩
  · exact ⟨certificate89⟩
  · exact ⟨certificate35⟩
  · exact ⟨certificate11⟩
  · exact ⟨certificate72⟩
  · exact ⟨certificate97⟩
  · exact ⟨certificate60⟩

private def blocked40 (t : ℕ) :=
  1107699427726334959626464597890571314+1197656004686027486863661241187958784*t
private def blocked79 (t : ℕ) :=
  1246161856192126829579729091051454258+1347363005271780922721618896336453632*t
private def blocked384 (t : ℕ) := 2895857749810+3131031158784*t



namespace Foot60
private def caller (t : ℕ) := 2225797782693413404164454470034+2406555436370779254403897491456*t
open ThreeHeightSixGateCertificates (Gate)
open Row314FootRank (Foot CompanionBook)
private def avoids (m r : ℕ) (gs : List Gate) : Bool := gs.all fun g =>
  decide (r % Nat.gcd m g.form.slope ≠ g.form.constant % Nat.gcd m g.form.slope)

private theorem all_foot_checks {gs : List Gate} (known : CompanionBook gs) :
    avoids 2406555436370779254403897491456 2225797782693413404164454470034 gs=true := by
  cases known <;> decide +kernel

private theorem hull_apart {m r b s a : ℕ}
    (apart : r % Nat.gcd m s ≠ a % Nat.gcd m s)
    (phase : b % m=r) (hit : b % s=a % s) : False := by
  have eq₁ : b % Nat.gcd m s=r % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) phase
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m s)] at e
    exact e
  have eq₂ : b % Nat.gcd m s=a % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

private theorem no_foot_of {m r b : ℕ}
    (checks : ∀ gs, CompanionBook gs → avoids m r gs=true)
    (phase : b % m=r) : ¬Foot b := by
  rintro ⟨gs,known,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (checks gs known) g mem)
  exact hull_apart apart phase hit

private theorem caller_not_foot (t : ℕ) : ¬Foot (caller t) := by
  apply no_foot_of (fun _ h => all_foot_checks h)
  unfold caller
  omega

end Foot60
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootRank (Foot CompanionBook)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
private def blocked40Form : Form := ⟨1107699427726334959626464597890571314,1197656004686027486863661241187958784⟩
private def blocked79Form : Form := ⟨1246161856192126829579729091051454258,1347363005271780922721618896336453632⟩
private def blocked384Form : Form := ⟨2895857749810,3131031158784⟩
private def legacy384Form : Form := ⟨5148191555218,5566277615616⟩
private def caller36Form : Form := ⟨4779864342088762682747181077029242803602,5168038447611752913850001850369979711488⟩
private def caller87Form : Form := ⟨64528168618198300368071096788761317027602,69768519042758664336975024979994726105088⟩
private def caller89Form : Form := ⟨213676587138567700545228510396562,231029321891594808422774159179776⟩
private def caller35Form : Form := ⟨2688673692424929009045289355828949076882,2907021626781611014040626040833113587712⟩
private def caller11Form : Form := ⟨1086815323580768263752160402,1175075896665419557814403072⟩
private def caller72Form : Form := ⟨47261842249656958277394169971729228178,51099989533270506106182879624019574784⟩
private def caller97Form : Form := ⟨53419146784641925136307172183186,57757330472898702105693539794944⟩
private def footForms : List Form := [blocked40Form,blocked79Form,blocked384Form,legacy384Form,caller36Form,caller87Form,caller89Form,caller35Form,caller11Form,caller72Form,caller97Form]
private def sourceForms : List Form := [blocked40Form,blocked79Form,blocked384Form]
private def avoids (m r : ℕ) (gs : List Gate) : Bool := gs.all fun g =>
  decide (r % Nat.gcd m g.form.slope ≠ g.form.constant % Nat.gcd m g.form.slope)

private theorem all_foot_checks {gs : List Gate} (known : CompanionBook gs) :
    footForms.all (fun f => avoids f.slope f.constant gs)=true := by
  cases known <;> decide +kernel
private theorem hull_apart {m r b s a : ℕ}
    (apart : r % Nat.gcd m s ≠ a % Nat.gcd m s)
    (phase : b % m=r) (hit : b % s=a % s) : False := by
  have eq₁ : b % Nat.gcd m s=r % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) phase
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m s)] at e
    exact e
  have eq₂ : b % Nat.gcd m s=a % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

private theorem no_foot_of {m r b : ℕ}
    (checks : ∀ gs, CompanionBook gs → avoids m r gs=true)
    (phase : b % m=r) : ¬Foot b := by
  rintro ⟨gs,known,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (checks gs known) g mem)
  exact hull_apart apart phase hit

private theorem foot_of_mem {f : Form} (member : f ∈ footForms) (t : ℕ)
    (phase : value f t%f.slope=f.constant) : ¬Foot (value f t) := by
  apply no_foot_of (fun gs known => List.all_eq_true.mp (all_foot_checks known) f member) phase
private theorem blocked40_not_foot (t : ℕ) : ¬Foot (blocked40 t) := by
  apply foot_of_mem (f:=blocked40Form) (by simp [footForms]) t
  dsimp [blocked40Form,value]
  omega
private theorem blocked79_not_foot (t : ℕ) : ¬Foot (blocked79 t) := by
  apply foot_of_mem (f:=blocked79Form) (by simp [footForms]) t
  dsimp [blocked79Form,value]
  omega
private theorem blocked384_not_foot (t : ℕ) : ¬Foot (blocked384 t) := by
  apply foot_of_mem (f:=blocked384Form) (by simp [footForms]) t
  dsimp [blocked384Form,value]
  omega
private theorem legacy384_not_foot (t : ℕ) : ¬Foot (value legacy384Form t) := by
  apply foot_of_mem (f:=legacy384Form) (by simp [footForms]) t
  dsimp [legacy384Form,value]
  omega
private theorem caller36_not_foot (t : ℕ) : ¬Foot (value form36 t) := by
  apply foot_of_mem (f:=caller36Form) (by simp [footForms]) t
  dsimp [caller36Form,value]
  omega
private theorem caller87_not_foot (t : ℕ) : ¬Foot (value form87 t) := by
  apply foot_of_mem (f:=caller87Form) (by simp [footForms]) t
  dsimp [caller87Form,value]
  omega
private theorem caller89_not_foot (t : ℕ) : ¬Foot (value form89 t) := by
  apply foot_of_mem (f:=caller89Form) (by simp [footForms]) t
  dsimp [caller89Form,value]
  omega
private theorem caller35_not_foot (t : ℕ) : ¬Foot (value form35 t) := by
  apply foot_of_mem (f:=caller35Form) (by simp [footForms]) t
  dsimp [caller35Form,value]
  omega
private theorem caller11_not_foot (t : ℕ) : ¬Foot (value form11 t) := by
  apply foot_of_mem (f:=caller11Form) (by simp [footForms]) t
  dsimp [caller11Form,value]
  omega
private theorem caller72_not_foot (t : ℕ) : ¬Foot (value form72 t) := by
  apply foot_of_mem (f:=caller72Form) (by simp [footForms]) t
  dsimp [caller72Form,value]
  omega
private theorem caller97_not_foot (t : ℕ) : ¬Foot (value form97 t) := by
  apply foot_of_mem (f:=caller97Form) (by simp [footForms]) t
  dsimp [caller97Form,value]
  omega
private theorem caller60_not_foot (t : ℕ) : ¬Foot (value form60 t) :=
  Foot60.caller_not_foot t
private theorem all_cheap_checks {gs : List Gate} (known : Row314JointCheap.Known gs) :
    sourceForms.all (fun f => avoids f.slope f.constant gs)=true := by
  cases known <;> decide +kernel
private theorem no_cheap {f : Form} (member : f ∈ sourceForms) (t : ℕ)
    (phase : value f t%f.slope=f.constant) : ¬Row314JointCheap.ExtraCheap (value f t) := by
  rintro ⟨gs,known,g,mem,hit⟩
  have checks := List.all_eq_true.mp (all_cheap_checks known) f member
  have apart := of_decide_eq_true (List.all_eq_true.mp checks g mem)
  exact hull_apart apart phase hit
private def receiptAvoids (m r : ℕ) (rs : List Row314FootInterior.Receipt) : Bool := rs.all fun a =>
  decide (r % Nat.gcd m a.gate.form.slope ≠ a.gate.form.constant % Nat.gcd m a.gate.form.slope)

private theorem all_interior_checks {rs : List Row314FootInterior.Receipt}
    (known : Row314JointInterior.PathData rs) :
    sourceForms.all (fun f => receiptAvoids f.slope f.constant rs)=true := by
  cases known <;> decide +kernel
private theorem no_interior {f : Form} (member : f ∈ sourceForms) (t : ℕ)
    (phase : value f t%f.slope=f.constant) : ¬Row314JointInterior.Donors (value f t) := by
  rintro ⟨rs,known,r,mem,hit⟩
  have checks := List.all_eq_true.mp (all_interior_checks known) f member
  have apart := of_decide_eq_true (List.all_eq_true.mp checks r mem)
  exact hull_apart apart phase hit
private theorem blocked40_not_cheap (t : ℕ) : ¬Row314JointCheap.ExtraCheap (blocked40 t) := by
  apply no_cheap (f:=blocked40Form) (by simp [sourceForms]) t
  dsimp [blocked40Form,value]
  omega
private theorem blocked40_not_interior (t : ℕ) : ¬Row314JointInterior.Donors (blocked40 t) := by
  apply no_interior (f:=blocked40Form) (by simp [sourceForms]) t
  dsimp [blocked40Form,value]
  omega
private theorem blocked79_not_cheap (t : ℕ) : ¬Row314JointCheap.ExtraCheap (blocked79 t) := by
  apply no_cheap (f:=blocked79Form) (by simp [sourceForms]) t
  dsimp [blocked79Form,value]
  omega
private theorem blocked79_not_interior (t : ℕ) : ¬Row314JointInterior.Donors (blocked79 t) := by
  apply no_interior (f:=blocked79Form) (by simp [sourceForms]) t
  dsimp [blocked79Form,value]
  omega
private theorem blocked384_not_cheap (t : ℕ) : ¬Row314JointCheap.ExtraCheap (blocked384 t) := by
  apply no_cheap (f:=blocked384Form) (by simp [sourceForms]) t
  dsimp [blocked384Form,value]
  omega
private theorem blocked384_not_interior (t : ℕ) : ¬Row314JointInterior.Donors (blocked384 t) := by
  apply no_interior (f:=blocked384Form) (by simp [sourceForms]) t
  dsimp [blocked384Form,value]
  omega
private theorem blocked40_not_keep
    (t : ℕ) : ¬Keep (blocked40 t) := by
  intro held
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff (blocked40 t)).mp held with low | middle
  · rcases low with donor | legacy | image
    · rcases Row314LocalizedFootprints.lowDonors_subset donor with cheap | inside
      · exact blocked40_not_cheap t cheap
      · exact blocked40_not_interior t inside
    · obtain ⟨v,eq,_⟩ := legacy
      change blocked40 t=82+288*(127+288*v) at eq
      unfold blocked40 at eq
      omega
    · obtain ⟨v,eq,_⟩ := image
      change blocked40 t=82+288*(1007+1728*v) at eq
      unfold blocked40 at eq
      omega
  · rcases middle with footprint | image
    · exact blocked40_not_foot t footprint
    · obtain ⟨v,eq,_⟩ := image
      change blocked40 t=82+288*(1007+1728*v) at eq
      unfold blocked40 at eq
      omega
private theorem blocked79_not_keep
    (t : ℕ) : ¬Keep (blocked79 t) := by
  intro held
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff (blocked79 t)).mp held with low | middle
  · rcases low with donor | legacy | image
    · rcases Row314LocalizedFootprints.lowDonors_subset donor with cheap | inside
      · exact blocked79_not_cheap t cheap
      · exact blocked79_not_interior t inside
    · obtain ⟨v,eq,_⟩ := legacy
      change blocked79 t=82+288*(127+288*v) at eq
      unfold blocked79 at eq
      omega
    · obtain ⟨v,eq,_⟩ := image
      change blocked79 t=82+288*(1007+1728*v) at eq
      unfold blocked79 at eq
      omega
  · rcases middle with footprint | image
    · exact blocked79_not_foot t footprint
    · obtain ⟨v,eq,_⟩ := image
      change blocked79 t=82+288*(1007+1728*v) at eq
      unfold blocked79 at eq
      omega
private theorem blocked384_not_keep
    (t : ℕ) : ¬Keep (blocked384 t) := by
  intro held
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff (blocked384 t)).mp held with low | middle
  · rcases low with donor | legacy | image
    · rcases Row314LocalizedFootprints.lowDonors_subset donor with cheap | inside
      · exact blocked384_not_cheap t cheap
      · exact blocked384_not_interior t inside
    · obtain ⟨v,eq,hit⟩ := legacy
      change blocked384 t=82+288*(127+288*v) at eq
      change Foot (parent (226+512*v)) at hit
      have parameter : v=34913408+37748736*t := by
        unfold blocked384 at eq
        omega
      have physical : parent (226+512*v)=value legacy384Form t := by
        rw [parameter]
        unfold parent value legacy384Form
        ring
      exact legacy384_not_foot t (physical ▸ hit)
    · obtain ⟨v,eq,_⟩ := image
      change blocked384 t=82+288*(1007+1728*v) at eq
      unfold blocked384 at eq
      omega
  · rcases middle with footprint | image
    · exact blocked384_not_foot t footprint
    · obtain ⟨v,eq,_⟩ := image
      change blocked384 t=82+288*(1007+1728*v) at eq
      unfold blocked384 at eq
      omega


namespace Shield51

namespace TransitionShape
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314FootInterior (Receipt)
open Row314ConditionalInterior (Registered Transition)
open private avoids_at mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 14000000
set_option maxRecDepth 36000

private def settled (f : Form) (r : Receipt) : Prop :=
  Avoids r.gate.form.constant r.gate.form.slope 576 82 ∨
  (f.constant%147456=51346 ∧ f.slope%147456=0 ∧
    r.gate.form.constant%82944=28882 ∧ r.gate.form.slope%82944=0 ∧
    16*r.gate.form.constant+2=9*f.constant ∧ 16*r.gate.form.slope=9*f.slope)

private instance (f : Form) (r : Receipt) : Decidable (settled f r) := by unfold settled; infer_instance

private theorem book_checked {f rs} (tag : Registered f rs) :
    rs.all (fun r => decide (settled f r))=true := by
  cases tag <;> decide +kernel

/-- All even-height transitions have the same affine law. The source and
arrival congruences distinguish the two ends of a transition. -/
private theorem shape {b c : ℕ} (step : Transition b c) :
    b%147456=51346 ∧ c%82944=28882 ∧ 16*c+2=9*b := by
  obtain ⟨even,f,rs,registered,r,member,t,rfl,rfl⟩ := step
  have check : settled f r := of_decide_eq_true (List.all_eq_true.mp (book_checked registered) _ member)
  rcases check with outside | ⟨a,d,u,v,e,g⟩
  · exact (avoids_at outside t even).elim
  refine ⟨mod_val f t _ _ a d,mod_val r.gate.form t _ _ u v,?_⟩
  calc
    16*value r.gate.form t+2 = (16*r.gate.form.constant+2)+(16*r.gate.form.slope)*t := by unfold value; ring
    _ = 9*value f t := by rw [e,g]; unfold value; ring
end TransitionShape

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootOne (Ticket)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

private def caller : Form :=
  ⟨387169011709189777302521667239368667612818,418611114256551986021850149879968356630528⟩
private def cheapSource : Form :=
  ⟨217782569086419249732668437822144875532210,235468751769310492137290709307482200604672⟩
private def carrySource : Form := ⟨544690,373248⟩
private def carryTarget : Form := ⟨968338,663552⟩

private def Apart (a b : Form) : Prop :=
  a.constant % Nat.gcd a.slope b.slope ≠ b.constant % Nat.gcd a.slope b.slope
private instance (a b : Form) : Decidable (Apart a b) := by unfold Apart; infer_instance

private theorem apart_ne {f g : Form} (h : Apart f g) (u t : ℕ) :
    value f u≠value g t := by
  intro eq
  have hf := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left f.slope g.slope)
  have hg := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right f.slope g.slope)
  apply h
  have hm := congrArg (fun x => x % Nat.gcd f.slope g.slope) eq
  simpa [value,Nat.add_mod,Nat.mul_mod,hf,hg] using hm

private theorem direct_miss {b : ℕ} (hit : Row314RepriceLower.DirectImages b) :
    ∀ t,b≠value caller t := by
  cases hit <;> intro t eq <;> dsimp [value,caller] at eq <;> omega

private theorem incoming_checked {f : Form} {gs : List Gate}
    (known : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (Apart g.form caller ∨
      (f=carrySource ∧ g.form=carryTarget)))=true := by
  cases known <;> decide +kernel

/-- The one literal CarrySix incoming address. No old-Shield premise or
    arbitrary source relabelling is used. -/
private theorem incoming_source {b : ℕ} (t : ℕ)
    (hit : Row314CarrySix.Edge b (value caller t)) : b=value cheapSource t := by
  obtain ⟨f,gs,known,g,member,u,source,target⟩ := hit
  have checked := of_decide_eq_true (List.all_eq_true.mp (incoming_checked known) g member)
  rcases checked with outside | ⟨sourceForm,targetForm⟩
  · exact False.elim (apart_ne outside u t target.symm)
  · have parameter : u=583479533946382163421286752567046240+
        630864068311981556866455304000241664*t := by
      rw [targetForm] at target
      dsimp [value,caller,carryTarget] at target
      omega
    calc
      b = value f u := source
      _ = value cheapSource t := by
        rw [sourceForm,parameter]
        dsimp [value,carrySource,cheapSource]
        ring

private theorem donor_checked {rs : List Ticket}
    (known : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => decide (Apart r.gate.form cheapSource))=true := by
  cases known <;> decide +kernel

private theorem carry_checked {f : Form} {gs : List Gate}
    (known : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (Apart g.form cheapSource))=true := by
  cases known <;> decide +kernel

private theorem no_six_donor (t : ℕ) :
    ¬Row314TwoFamilyIndependentOne.SixDonor (value cheapSource t) := by
  rintro ⟨_,rs,known,r,member,u,eq⟩
  have outside := of_decide_eq_true (List.all_eq_true.mp (donor_checked known) r member)
  exact apart_ne outside u t eq.symm

private theorem no_carry {b : ℕ} (t : ℕ) :
    ¬Row314CarrySix.Edge b (value cheapSource t) := by
  rintro ⟨f,gs,known,g,member,u,_,eq⟩
  have outside := of_decide_eq_true (List.all_eq_true.mp (carry_checked known) g member)
  exact apart_ne outside u t eq.symm

private theorem six_images_miss {b : ℕ} (hit : Row314TwoFamilyLower.SixImages b) :
    ∀ t,b≠value cheapSource t := by
  cases hit <;> intro t eq <;> dsimp [value,cheapSource] at eq <;> omega

private theorem source_not_cheap (t : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix (value cheapSource t) := by
  rintro (donor | ⟨_,b,edge⟩ | image)
  · exact no_six_donor t donor
  · exact no_carry t edge
  · exact six_images_miss image t rfl

private theorem caller_not_shield (t : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.Shield (value caller t) := by
  intro hit
  cases hit with
  | seed _ reason =>
    rcases reason with direct | ⟨b,cheap,edge⟩
    · exact direct_miss direct t rfl
    · have address := incoming_source t edge
      exact source_not_cheap t (address ▸ cheap)
  | next _ transition =>
    have phase := (TransitionShape.shape transition).2.1
    have residue := congrArg (fun n : ℕ => n%128) phase
    rw [Nat.mod_mod_of_dvd _ (by decide : 128∣82944)] at residue
    dsimp [value,caller] at residue
    omega


end Shield51
private def ownerState : State := ⟨1453,ownerClaim,⟨0,1⟩⟩

/-- Forward-only source interface. It retains the actual selected contact,
    including its full Claim and original natural parameter. It requires no
    independently proved uniform selector or active-source existence. -/
private def SelectedSource (targets : List Form) (Guard Base : ℕ → Prop)
    (pick : ℕ → Option Contact) : Prop :=
  ∀ target ∈ targets,∀ t h q,Guard h → Base h → h%8=7 →
    pick (h/8)=some q → Used q.index q.parameter (value target t) →
    q.index=1453 ∧ q.parameter=t ∧ q.claim=ownerClaim ∧ parent h=parent (source t)

private theorem state_is_owner {Keep : ℕ → Prop}
    (no40 : ∀ t,¬Keep (blocked40 t))
    (no79 : ∀ t,¬Keep (blocked79 t))
    (no384 : ∀ t,¬Keep (blocked384 t))
    {s : State} (known : s ∈ states) (t : ℕ)
    (phase : value s.claim.form (value s.parameter t)%2304=2098)
    (held : Keep (value s.claim.form (value s.parameter t))) :
    s=ownerState := by
  simp only [states,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp [value] at phase
    omega
  · have eq : value ⟨1190962,1492992⟩ (value ⟨741932594231137849115376772206,802185145456926418134632497152⟩ t)=blocked40 t := by
      dsimp [value,blocked40]
      ring
    exact False.elim (no40 t (eq ▸ held))
  · dsimp [value] at phase
    omega
  · dsimp [value] at phase
    omega
  · have eq : value ⟨1161010,1492992⟩ (value ⟨834674168510030080254769677969,902458288639042220401461559296⟩ t)=blocked79 t := by
      dsimp [value,blocked79]
      ring
    exact False.elim (no79 t (eq ▸ held))
  · dsimp [value] at phase
    omega
  · dsimp [value] at phase
    omega
  · dsimp [value] at phase
    omega
  · dsimp [value] at phase
    omega
  · dsimp [value] at phase
    omega
  · dsimp [value] at phase
    omega
  · dsimp [value] at phase
    omega
  · have eq : value ⟨1197874,1492992⟩ (value ⟨1939633,2097152⟩ t)=blocked384 t := by
      dsimp [value,blocked384]
      ring
    exact False.elim (no384 t (eq ▸ held))
  · rfl
  · have eq : value ⟨165682,497664⟩ (value ⟨2504022505530090240764309033909,2707374865917126661204384677888⟩ t)=blocked79 t := by
      dsimp [value,blocked79]
      ring
    exact False.elim (no79 t (eq ▸ held))
  · dsimp [value] at phase
    omega
  · have eq : value ⟨414514,746496⟩ (value ⟨1669348337020060160509539355939,1804916577278084440802923118592⟩ t)=blocked79 t := by
      dsimp [value,blocked79]
      ring
    exact False.elim (no79 t (eq ▸ held))

private theorem selected_source {Guard Base Keep : ℕ → Prop} {pick : ℕ → Option Contact}
    (graph : ∀ i u target t,target ∈ targets → Used i u (value target t) →
      ∃ s ∈ states,i=s.index ∧ u=value s.parameter t)
    (selection : ∀ h z,pick (h/8)=some z →
      Row314CompFiveData.header z.index=some z.claim ∧
        value z.claim.form z.parameter=2098+2304*(h/8))
    (base_keep : ∀ h,Base h → h%8=7 → Keep (parent h))
    (no40 : ∀ t,¬Keep (blocked40 t))
    (no79 : ∀ t,¬Keep (blocked79 t))
    (no384 : ∀ t,¬Keep (blocked384 t)) : SelectedSource targets Guard Base pick := by
  intro target known t h q _ base five chosen used
  obtain ⟨hdr,address⟩ := selection h q chosen
  have physical : value q.claim.form q.parameter=parent h :=
    address.trans (by unfold parent; omega)
  obtain ⟨s,hs,index,parameter⟩ := graph q.index q.parameter target t known used
  have claim_eq : q.claim=s.claim := by
    rw [index,headers_match s hs] at hdr
    exact (Option.some.inj hdr).symm
  have same : value s.claim.form (value s.parameter t)=parent h := by
    simpa only [claim_eq,parameter] using physical
  have phase : value s.claim.form (value s.parameter t)%2304=2098 := by
    rw [same]
    unfold parent
    omega
  have kept : Keep (value s.claim.form (value s.parameter t)) := by
    rw [same]
    exact base_keep h base five
  have owner := state_is_owner no40 no79 no384 hs t phase kept
  subst s
  refine ⟨index,?_,claim_eq,?_⟩
  · simpa [ownerState,value] using parameter
  · calc
      parent h = value ownerState.claim.form (value ownerState.parameter t) := same.symm
      _ = parent (source t) := by dsimp [ownerState,ownerClaim,value,parent,source]; ring


private theorem actual_source {extra : ℕ → Prop} :
    SelectedSource targets Guard (Base extra) Row314CompFiveLocate.pick := by
  apply selected_source (Keep:=Keep)
  · intro i u target t known used
    exact graph_states known used
  · intro h q chosen
    obtain ⟨contact,selected,hdr,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
    rw [chosen] at selected
    cases Option.some.inj selected
    exact ⟨hdr,address⟩
  · intro h base five
    rcases base.1 with ⟨even,_⟩ | ⟨_,held⟩
    · omega
    · exact held
  · exact blocked40_not_keep
  · exact blocked79_not_keep
  · exact blocked384_not_keep

private theorem target_not_shield {target : Form} (known : target ∈ targets) (t : ℕ) :
    ¬Shield (value target t) := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_shield (caller36_not_foot t)
  · exact Shield51.caller_not_shield t
  · exact no_shield (caller87_not_foot t)
  · exact no_shield (caller89_not_foot t)
  · exact no_shield (caller35_not_foot t)
  · exact no_shield (caller11_not_foot t)
  · exact no_shield (caller72_not_foot t)
  · exact no_shield (caller97_not_foot t)
  · exact no_shield (caller60_not_foot t)

private theorem marked_helpers {extra : ℕ → Prop}
    (includes : ∀ h,Row314BatchPointed.Extra h → extra h)
    {target : Form} (known : target ∈ targets) (cert : Certificate target) (t : ℕ)
    (marked : Mark extra (value target t)) :
    ∀ helper ∈ cert.helpers,Mark extra (value helper t) := by
  obtain ⟨_,h,guard,base,five,⟨q,chosen,used,cap⟩,_⟩ := marked
  obtain ⟨index,parameter,_,address⟩ := actual_source target known t h q guard base five chosen used
  have old : Row314BatchPointed.Residual h :=
    ⟨base.1,base.2.1,base.2.2.1,base.2.2.2.1,fun p => base.2.2.2.2 (includes h p)⟩
  intro helper member
  obtain ⟨own,helperUsed,large,_,_,small⟩ := cert.helper_facts helper member t
  have sameUsed : Used q.index q.parameter (value helper t) := by
    simpa only [index,parameter] using helperUsed
  refine ⟨own,h,guard,base,five,⟨q,chosen,sameUsed,small.le.trans cap⟩,?_⟩
  calc
    _ ≤ 2^65*parent h := Row314BatchSiblingCircuits.fiveUpper guard old five
    _ = 2^30*(2^35*parent h) := by norm_num [← Nat.mul_assoc]
    _ ≤ 2^30*value helper t := Nat.mul_le_mul_left _ (by simpa only [address] using large)
    _ ≤ _ := oneLower _ own.1

theorem caller_paid {extra P : ℕ → Prop}
    (includes : ∀ h,Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    {target : ThreeHeightSixGateCertificates.Form} (known : target ∈ [
  ⟨4779864342088762682747181077029242803602,5168038447611752913850001850369979711488⟩,
  ⟨387169011709189777302521667239368667612818,418611114256551986021850149879968356630528⟩,
  ⟨64528168618198300368071096788761317027602,69768519042758664336975024979994726105088⟩,
  ⟨213676587138567700545228510396562,231029321891594808422774159179776⟩,
  ⟨2688673692424929009045289355828949076882,2907021626781611014040626040833113587712⟩,
  ⟨1086815323580768263752160402,1175075896665419557814403072⟩,
  ⟨47261842249656958277394169971729228178,51099989533270506106182879624019574784⟩,
  ⟨53419146784641925136307172183186,57757330472898702105693539794944⟩,
  ⟨2225797782693413404164454470034,2406555436370779254403897491456⟩]) (t : ℕ)
    (below : Row314CommonRank.Below
      (Row314CostedPointed.weight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
        Row314TwoFamilyIndependentPointed.Keep extra) P
      (ThreeHeightSixGateCertificates.value target t)) :
    ThreeLowPairRank.Q P (ThreeHeightSixGateCertificates.value target t) := by
  classical
  change Below (price extra) P (value target t) at below
  obtain ⟨cert⟩ := certificates known
  by_cases marked : Mark extra (value target t)
  · have helpers := marked_helpers includes known cert t marked
    apply cert.comparison P inv t
    intro helper member
    obtain ⟨_,_,_,positive,unit,small⟩ := cert.helper_facts helper member t
    have wc : price extra (value target t)=value target t := Row314CostlyTerminalLift.at_discount marked
    have wh : price extra (value helper t)=value helper t := Row314CostlyTerminalLift.at_discount (helpers helper member)
    exact below _ positive unit (by rw [wh,wc];exact small)
  · exact unmarked_unshielded inv (target_facts target known t).1
      (target_not_shield known t) marked below

#print axioms caller_paid
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h : ℕ,Row314CommonRank.Guard h → Row314BatchPointed.Callback h →
      ¬Row314CommonRank.Paid Row314BatchPointed.weight h →
      ¬Row314BatchSeedCriterion.Covered h →
      (¬∃ u : ℕ,Row314CommonRank.parent h=
        3897238274136643644007641497808658+4158527794048706551609934865235968*u) →
      (¬∃ target ∈ [
  ⟨4779864342088762682747181077029242803602,5168038447611752913850001850369979711488⟩,
  ⟨387169011709189777302521667239368667612818,418611114256551986021850149879968356630528⟩,
  ⟨64528168618198300368071096788761317027602,69768519042758664336975024979994726105088⟩,
  ⟨213676587138567700545228510396562,231029321891594808422774159179776⟩,
  ⟨2688673692424929009045289355828949076882,2907021626781611014040626040833113587712⟩,
  ⟨1086815323580768263752160402,1175075896665419557814403072⟩,
  ⟨47261842249656958277394169971729228178,51099989533270506106182879624019574784⟩,
  ⟨53419146784641925136307172183186,57757330472898702105693539794944⟩,
  ⟨2225797782693413404164454470034,2406555436370779254403897491456⟩],∃ t : ℕ,
        Row314CommonRank.parent h=ThreeHeightSixGateCertificates.value target t) →
      Row314CommonRank.Below Row314BatchPointed.weight ReachesOne (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q ReachesOne (Row314CommonRank.parent h) := by
  apply Row314CrossBranch3247Payment.open_steps_iff_remaining.trans
  constructor
  · intro prior h guard callback unpaid uncovered priorCut _ below
    exact prior h guard callback unpaid uncovered priorCut below
  · intro remaining h guard callback unpaid uncovered priorCut below
    classical
    by_cases hit : ∃ target ∈ targets,∃ t : ℕ,parent h=value target t
    · obtain ⟨target,known,t,address⟩ := hit
      change Q ReachesOne (parent h)
      rw [address]
      apply caller_paid (extra:=Row314BatchPointed.Extra) (fun _ member => member) invariant known t
      change Below Row314BatchPointed.weight ReachesOne (value target t)
      simpa only [address] using below
    · exact remaining h guard callback unpaid uncovered priorCut hit below

#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314NineFamilyPayment
