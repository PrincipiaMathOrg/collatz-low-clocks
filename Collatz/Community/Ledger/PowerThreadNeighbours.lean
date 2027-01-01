import Collatz.Community.Ledger.PowerThreadLine

/-!
# Ternary lifting at the original physical buyer

A chart is a family of unmarked height-one buyers. Branches choose
affine chains at the same rank on arbitrary ternary refinements.
-/
namespace CollatzConjecture.PowerThreadNeighbours
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank Source)
open Row314FootRank (CompanionBook)
open Row314LocalizedFootprints (LowDonors)
open PowerThreadTernary (Token Aligned sub sub_value joint paired foot Route Covered)
open ThreeLowPairRank (Q)
open PowerThreadPair (Marked)
open PowerThreadOffsets (B)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 500

/-- The parameter of the fee condition and the helper agree literally. -/
def lifted (w : Form) {ys : List Gate} (q : CompanionBook ys) (j : ℕ) (h : j< ys.length)
    (back : Bool) (k : ℕ)
    (ok : Aligned (sub ⟨82+288*226,288*512⟩ w) (ys[j]'h).form) : Token := by
  refine ⟨⟨sub ⟨82+288*127,288*288⟩ w,back,k,k⟩,?_⟩
  intro t
  have z:=foot q j h ok t
  rw [sub_value] at z
  refine .inr (.inl ⟨value w t,?_,?_⟩)
  · change value (sub _ _) _=82+288*(127+288*value w t)
    rw [sub_value]
    change (82+288*127)+(288*288)*value w t=_
    ring
  change (Row314FootRank.Foot (82+288*(226+512*value w t)))
  rw [show 82+288*(226+512*value w t)=value (⟨82+288*226,288*512⟩ : Form) (value w t) by
    change _=(82+288*226)+(288*512)*value w t;ring]
  exact z

def direct (f : Form) (ok : ∀ t, Row314DirectSupport.Donors (value f t))
    (w : Form) (back : Bool) (k : ℕ) : Token := by
  refine ⟨⟨sub f w,back,k,k⟩,?_⟩
  intro t
  exact .inl (.inr (.inr (.inl (by rw [sub_value];exact ok _))))

def Good (f : Form) := ∀ t, value f t%576=82 ∧ ¬Marked (value f t)

def Holds (f : Form) (r m : ℕ) := ∀ t, Covered (value f (r+m*t))

theorem split {f : Form} {r m : ℕ}
    (a : Holds f r (3*m)) (b : Holds f (r+m) (3*m)) (c : Holds f (r+2*m) (3*m)) :
    Holds f r m := by
  intro t
  obtain ⟨k,h|h|h⟩:=PowerThreadLine.trits t
  · rw [h,show r+m*(3*k)=r+3*m*k by ring]
    exact a k
  · rw [h,show r+m*(1+3*k)=r+m+3*m*k by ring]
    exact b k
  rw [h,show r+m*(2+3*k)=r+2*m+3*m*k by ring]
  exact c k

theorem leaf {f : Form} (good : Good f) {r m : ℕ} {rs : List Token} {k : ℕ}
    (pos : 0<(sub f ⟨r,m⟩).slope) (ok : Route (sub f ⟨r,m⟩) k k rs) :
    Holds f r m := by
  intro t
  obtain ⟨one,off⟩:=good (r+m*t)
  exact ⟨one,off,_,t,k,k,rs,pos,(sub_value f ⟨r,m⟩ t).symm,ok⟩

theorem good : Good B := fun t => ⟨PowerThreadOffsets.one t,PowerThreadOffsets.free t⟩

theorem original : Holds B 6 9 := by
  intro v
  rw [←(PowerThreadOffsets.embeds v).1]
  exact PowerThreadLine.covered v

def c9r1 : List Token := [
  joint .b41472_17074Path 4 (by decide) ⟨2831222453723535206061874,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨11324889814894141449012274,87042659012253300578844672⟩ false 83 (by decide +kernel),
  lifted ⟨4050096207223227541,31128880624384868352⟩ .of243_104 12 (by decide) true 70 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨1061708420146325607336754,8160249282398746929266688⟩ false 78 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨530854210073162803668274,4080124641199373464633344⟩ false 77 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨213579292177787361,1641562064176545792⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c9r1Ok : Holds B 1 9 :=
  leaf (k:=32) (rs:=c9r1) good (by decide) (by decide +kernel)

def c9r2 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨31494444557716761171185458,130563988518379950868267008⟩ true 82 (by decide +kernel),
  joint .b41472_18610Path 3 (by decide) ⟨16816003478448866374622770,69712754611742420055883776⟩ false 70 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨656134261619099190939442,2720083094132915643088896⟩ false 78 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨791950154172585292,3283124128353091584⟩
      .of81_64 0 (by decide) false 71 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨791950154172585292,3283124128353091584⟩
      .of81_64 0 (by decide) true 73 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨23620833418287581768749618,97922991388784963151200256⟩ true 80 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨625738393420314300,2594073385365405696⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel)]

theorem c9r2Ok : Holds B 2 9 :=
  leaf (k:=32) (rs:=c9r2) good (by decide) (by decide +kernel)

def c27r0 : List Token := [
  paired .of729_357 0 (by decide) ⟨7300391276576371,1152921504606846976⟩
      .of243_77 14 (by decide) false 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨3306966515954213173629490,522255954073519803473068032⟩ true 84 (by decide +kernel)]

theorem c27r0Ok : Holds B 0 27 :=
  leaf (k:=32) (rs:=c27r0) good (by decide) (by decide +kernel)

def c27r3 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨2555641910727350526543922,21760664753063325144711168⟩ true 81 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨203104171016005716,1729382256910270464⟩
      .of81_28 0 (by decide) false 80 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨135402780677337141,1152921504606846976⟩
      .of243_7 18 (by decide) false 80 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨4332888981674788668,36893488147419103232⟩
      .of81_64 0 (by decide) false 85 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨9749000208768274508,83010348331692982272⟩
      .of81_64 0 (by decide) false 82 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨8625291448704808117899826,73442243541588722363400192⟩ false 78 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨30667702928728206563119666,261127977036759901736534016⟩ false 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨578370861994797537,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c27r3Ok : Holds B 3 27 :=
  leaf (k:=32) (rs:=c27r3) good (by decide) (by decide +kernel)

def c27r4 : List Token := [
  joint .b124416_44722Path 7 (by decide) ⟨840398114284275854524978,5440166188265831286177792⟩ false 79 (by decide +kernel),
  joint .b41472_31204Path 3 (by decide) ⟨5042388685705655143030066,32640997129594987717066752⟩ false 80 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨210099528571068964292914,1360041547066457821544448⟩ true 77 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨80678218971290476965827122,522255954073519803473068032⟩ false 84 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨150274893215467178,972777519512027136⟩
      .of729_491 12 (by decide) true 77 (by decide +kernel)]

theorem c27r4Ok : Holds B 4 27 :=
  leaf (k:=32) (rs:=c27r4) good (by decide) (by decide +kernel)

def c27r7 : List Token := [
  joint .b124416_113842Path 3 (by decide) ⟨11558888192732723535024946,43521329506126650289422336⟩ true 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨69353329156396342234092082,261127977036759901736534016⟩ true 83 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨39011247650472935060277298,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨92471105541861771804709426,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨24686805153814904340029746,92950339482323226741178368⟩ true 72 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨156044990601891741013521202,587537948332709778907201536⟩ true 81 (by decide +kernel)]

theorem c27r7Ok : Holds B 7 27 :=
  leaf (k:=32) (rs:=c27r7) good (by decide) (by decide +kernel)

def c27r9 : List Token := [
  paired .of729_600 0 (by decide) ⟨391607559478858696,1152921504606846976⟩
      .of243_77 14 (by decide) false 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨177392284540460814331318834,522255954073519803473068032⟩ true 84 (by decide +kernel)]

theorem c27r9Ok : Holds B 9 27 :=
  leaf (k:=32) (rs:=c27r9) good (by decide) (by decide +kernel)

def c27r13 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨12752560167155644707016498,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨4250853389051881569006130,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨354237782420990130750514,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨31845442124474635430695474,65281994259189975434133504⟩ false 81 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨4499285962772317875,9223372036854775808⟩
      .of243_212 29 (by decide) true 82 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨254763536995797078123516466,522255954073519803473068032⟩ false 84 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨474534066386142890,972777519512027136⟩
      .of729_491 12 (by decide) true 77 (by decide +kernel)]

theorem c27r13Ok : Holds B 13 27 :=
  leaf (k:=32) (rs:=c27r13) good (by decide) (by decide +kernel)

def c27r16 : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨104263992112433094769337650,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨4639187637326887562347570,7745861623526935561764864⟩ false 70 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨55670251647922650748170802,92950339482323226741178368⟩ true 72 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨52131996056216547146059570,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨14662123890810903822781234,24480747847196240787800064⟩ false 78 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨7331061945405451911390514,12240373923598120393900032⟩ false 77 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨2949516065805363681,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c27r16Ok : Holds B 16 27 :=
  leaf (k:=32) (rs:=c27r16) good (by decide) (by decide +kernel)

def c27r18 : List Token := [
  paired .of729_114 0 (by decide) ⟨775914727681141021,1152921504606846976⟩
      .of243_77 14 (by decide) false 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨351477602564967415489008178,522255954073519803473068032⟩ true 84 (by decide +kernel)]

theorem c27r18Ok : Holds B 18 27 :=
  leaf (k:=32) (rs:=c27r18) good (by decide) (by decide +kernel)

def c27r22 : List Token := [
  joint .b124416_86194Path 1 (by decide) ⟨17868702292512653514573874,21760664753063325144711168⟩ true 81 (by decide +kernel),
  paired .of729_185 0 (by decide) ⟨5547175274700128,6755399441055744⟩
      .of81_28 1 (by decide) true 79 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨285899236680202457448015154,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨428848855020303679281205810,522255954073519803473068032⟩ false 84 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨798793239556818602,972777519512027136⟩
      .of729_491 12 (by decide) true 77 (by decide +kernel)]

theorem c27r22Ok : Holds B 22 27 :=
  leaf (k:=32) (rs:=c27r22) good (by decide) (by decide +kernel)

def c27r23 : List Token := [
  paired .of729_548 0 (by decide) ⟨63322797441007508156,73786976294838206464⟩
      .of81_28 0 (by decide) true 85 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨2226192097535420208,2594073385365405696⟩
      .of729_314 0 (by decide) true 77 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨8452573120329798988,9849372385059274752⟩
      .of81_64 0 (by decide) false 71 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨8452573120329798988,9849372385059274752⟩
      .of81_64 0 (by decide) true 73 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨252107813325452495788216882,293768974166354889453600768⟩ true 80 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨6678576292606260924,7782220156096217088⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel)]

theorem c27r23Ok : Holds B 23 27 :=
  leaf (k:=32) (rs:=c27r23) good (by decide) (by decide +kernel)

def c27r25 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨24371352602446048049663794,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨8123784200815349349888562,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨676982016734612445824050,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b41472_40420Path 1 (by decide) ⟨154051018919165143297536562,165245047968574625317650432⟩ true 76 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨81146215726967647498290994,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_40420Path 6 (by decide) ⟨51350339639721713812185394,55081682656191541772550144⟩ true 76 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨40573107863483823259010866,43521329506126650289422336⟩ true 82 (by decide +kernel)]

theorem c27r25Ok : Holds B 25 27 :=
  leaf (k:=32) (rs:=c27r25) good (by decide) (by decide +kernel)

def c27r26 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨168740035825213316820406834,174085318024506601157689344⟩ true 84 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨71521350362656200613,73786976294838206464⟩
      .of243_116 6 (by decide) false 85 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨26695200980160701566587442,27540841328095770886275072⟩ true 75 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨7543267421061396156,7782220156096217088⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel)]

theorem c27r26Ok : Holds B 26 27 :=
  leaf (k:=32) (rs:=c27r26) good (by decide) (by decide +kernel)

def c81r5 : List Token := [
  joint .b41472_2404Path 0 (by decide) ⟨88907584075666263664005682,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨33340344028374848917770802,522255954073519803473068032⟩ true 84 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨9420986607410246972,147573952589676412928⟩
      .of81_64 0 (by decide) false 87 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨943162431811807713,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r5Ok : Holds B 5 81 :=
  leaf (k:=32) (rs:=c81r5) good (by decide) (by decide +kernel)

def c81r8 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨118537103569970061750030130,1175075896665419557814403072⟩ true 82 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨2791254104095507532,27670116110564327424⟩
      .of81_64 0 (by decide) false 82 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨118537103569970061641910322,1175075896665419557814403072⟩ true 82 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨6366005826478760508,63107160369505763328⟩
      .of81_64 0 (by decide) false 62 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨9376470106608959954122546,92950339482323226741178368⟩ true 72 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨158049471426626748650448178,1566767862220559410419204096⟩ true 84 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨2469522991041042954621490,24480747847196240787800064⟩ false 78 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨63291173219610479786446642,627414791505681780502953984⟩ false 70 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨930418034698502510,9223372036854775808⟩
      .of243_88 17 (by decide) true 82 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨4889092474735688454706,48466299163780426235904⟩ false 50 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨105366314284417840684241458,1044511908147039606946136064⟩ false 85 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨88902827677477553066608690,881306922499064668360802304⟩ true 80 (by decide +kernel),
  joint .b13824_10930Path 5 (by decide) ⟨177805655354955106059236146,1762613844998129336721604608⟩ true 81 (by decide +kernel)]

theorem c81r8Ok : Holds B 8 81 :=
  leaf (k:=32) (rs:=c81r8) good (by decide) (by decide +kernel)

def c81r12 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨11784327464214777761795890,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨3928109154738259253932594,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨327342429561521604494386,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨11087145576098548876,73786976294838206464⟩
      .of81_28 0 (by decide) false 87 (by decide +kernel),
  joint .b124416_65202Path 1 (by decide) ⟨49659058943851574097155890,330490095937149250635300864⟩ false 77 (by decide +kernel),
  joint .b124416_65202Path 4 (by decide) ⟨29427590485245377242759474,195845982777569926302400512⟩ true 81 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨4096400604921614190898,27262293279626489757696⟩ false 46 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨1185301100961115216,7888395046188220416⟩
      .of243_65 0 (by decide) true 59 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨19618393656830251498721074,130563988518379950868267008⟩ false 82 (by decide +kernel),
  joint .b13824_12978Path 5 (by decide) ⟨22070692863934030550223154,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b124416_46258Path 4 (by decide) ⟨156947149254641995089254962,1044511908147039606946136064⟩ true 85 (by decide +kernel)]

theorem c81r12Ok : Holds B 12 81 :=
  leaf (k:=32) (rs:=c81r12) good (by decide) (by decide +kernel)

def c81r14 : List Token := [
  joint .b41472_33508Path 0 (by decide) ⟨121825044493169399283094066,696341272098026404630757376⟩ false 86 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨24507017443445129540,140079962809731907584⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

theorem c81r14Ok : Holds B 14 81 :=
  leaf (k:=32) (rs:=c81r14) good (by decide) (by decide +kernel)

def c81r17 : List Token := [
  joint .b41472_26596Path 5 (by decide) ⟨373651638132525018188161330,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  joint .b124416_23730Path 0 (by decide) ⟨140119364299696881788569906,660980191874298501270601728⟩ true 78 (by decide +kernel),
  joint .b4608_2738Path 1 (by decide) ⟨157634284837158992065966642,743602715858585813929426944⟩ false 75 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨295230923956562977469106226,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨313544825020350540,1479074071160291328⟩
      .of81_64 0 (by decide) true 54 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨1649731345231996720,7782220156096217088⟩
      .of729_314 0 (by decide) true 77 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨6263823701427737932,29548117155177824256⟩
      .of81_64 0 (by decide) false 71 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨6263823701427737932,29548117155177824256⟩
      .of81_64 0 (by decide) true 73 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨186825819066262520354083378,881306922499064668360802304⟩ true 80 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨4949194035695990460,23346660468288651264⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel)]

theorem c81r17Ok : Holds B 17 81 :=
  leaf (k:=32) (rs:=c81r17) good (by decide) (by decide +kernel)

def c81r21 : List Token := [
  joint .b4608_1202Path 3 (by decide) ⟨1599632976197146938775858,6120186961799060196950016⟩ true 76 (by decide +kernel),
  joint .b4608_1202Path 20 (by decide) ⟨97177703303976676530639922,371801357929292906964713472⟩ false 74 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨51188255238308702058222130,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨327974748650921283407352370,1254829583011363561005907968⟩ true 71 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨136502013968823205394675506,522255954073519803473068032⟩ false 84 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨364005370583528547712861234,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨45500671322941068795856690,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b4608_2738Path 1 (by decide) ⟨153564765714926107186016818,587537948332709778907201536⟩ false 81 (by decide +kernel),
  joint .b13824_12978Path 5 (by decide) ⟨38391191428731524408756530,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b13824_12978Path 3 (by decide) ⟨172760361429291859839412018,660980191874298501270601728⟩ true 78 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨72883277477982503391011122,278851018446969680223535104⟩ true 72 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨460694297144778293039477554,1762613844998129336721604608⟩ true 81 (by decide +kernel)]

theorem c81r21Ok : Holds B 21 81 :=
  leaf (k:=32) (rs:=c81r21) good (by decide) (by decide +kernel)

def c81r35 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨34053679631854717501869874,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨11351226543951572500623922,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨945935545329297708385330,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨128156012170136355928,295147905179352825856⟩
      .of243_27 0 (by decide) true 87 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨1328721534179973738738226,3060093480899530098475008⟩ false 75 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨250304711269797566,576460752303423488⟩
      .of81_28 0 (by decide) true 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨363239249406450316327293490,836553055340909040670605312⟩ true 72 (by decide +kernel),
  joint .b41472_40420Path 6 (by decide) ⟨544858874109675474504196402,1254829583011363561005907968⟩ true 71 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨430505777074311486028007218,991470287811447751905902592⟩ true 77 (by decide +kernel)]

theorem c81r35Ok : Holds B 35 81 :=
  leaf (k:=32) (rs:=c81r35) good (by decide) (by decide +kernel)

def c81r41 : List Token := [
  joint .b4608_1202Path 2 (by decide) ⟨55994224512877801436422450,110163365312383083545100288⟩ false 77 (by decide +kernel)]

theorem c81r41Ok : Holds B 41 81 :=
  leaf (k:=32) (rs:=c81r41) good (by decide) (by decide +kernel)

def c81r48 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨46640704770085987789737778,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨15546901590028662596579890,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1295575132502388549714994,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨685646207229582924,1152921504606846976⟩
      .of81_64 0 (by decide) true 79 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨3235284708263852161929778,5440166188265831286177792⟩ false 79 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨1617642354131926122645298,2720083094132915643088896⟩ false 78 (by decide +kernel),
  joint .b124416_103090Path 20 (by decide) ⟨174705374246248019718719794,293768974166354889453600768⟩ false 80 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨77646832998332452389556786,130563988518379950868267008⟩ true 82 (by decide +kernel)]

theorem c81r48Ok : Holds B 48 81 :=
  leaf (k:=32) (rs:=c81r48) good (by decide) (by decide +kernel)

def c81r59 : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨254340653384925367653459250,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨5961109063709188305602866,8160249282398746929266688⟩ true 78 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨1263323691412435818,1729382256910270464⟩
      .of729_491 12 (by decide) false 81 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨84316678256805332,115422332637413376⟩
      .of243_184 13 (by decide) true 64 (by decide +kernel)]

theorem c81r59Ok : Holds B 59 81 :=
  leaf (k:=32) (rs:=c81r59) good (by decide) (by decide +kernel)

def c81r66 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨64068893423021592803708722,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨21356297807673864267903538,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1779691483972822022325298,2178523581616950626746368⟩ true 65 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨8888421055756962668728114,10880332376531662572355584⟩ false 80 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨241113852423962745510,295147905179352825856⟩
      .of729_452 0 (by decide) false 87 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨114434894802779193668,140079962809731907584⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

theorem c81r66Ok : Holds B 66 81 :=
  leaf (k:=32) (rs:=c81r66) good (by decide) (by decide +kernel)

def c81r68 : List Token := [
  paired .of729_114 0 (by decide) ⟨1940636367351435958,2305843009213693952⟩
      .of81_73 0 (by decide) false 83 (by decide +kernel),
  lifted ⟨11317791294393574513697,13447676429734263128064⟩ .of729_719 18 (by decide) false 74 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨34931454612325847263,41505174165846491136⟩
      .of243_55 0 (by decide) true 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨494481846846251532496441906,587537948332709778907201536⟩ true 81 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨219769709709445125817005874,261127977036759901736534016⟩ true 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨12434096881047628257,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r68Ok : Holds B 68 81 :=
  leaf (k:=32) (rs:=c81r68) good (by decide) (by decide +kernel)

def c81r71 : List Token := [
  joint .b41472_40420Path 6 (by decide) ⟨1548727534797944576002564402,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨917764465065448637612837170,1044511908147039606946136064⟩ true 85 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1223685953420598186068447794,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨86040418599885809957561650,97922991388784963151200256⟩ true 80 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨36468683285134976696,41505174165846491136⟩
      .of243_27 0 (by decide) false 82 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨569823176330234006,648518346341351424⟩
      .of81_28 0 (by decide) true 78 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨6078113880855829410,6917529027641081856⟩
      .of243_227 0 (by decide) true 83 (by decide +kernel)]

theorem c81r71Ok : Holds B 71 81 :=
  leaf (k:=32) (rs:=c81r71) good (by decide) (by decide +kernel)

def c81r75 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨72782987749489395310694194,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨24260995916496465103565362,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨2021749659708038758630450,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨115554964546641447244,124515522497539473408⟩
      .of81_64 0 (by decide) false 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨76676727834853025602376242,82622523984287312658825216⟩ true 75 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨40389387501486367395940402,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨323115100011890939152601650,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b124416_65202Path 1 (by decide) ⟨306706911339412102369056562,330490095937149250635300864⟩ false 77 (by decide +kernel),
  joint .b124416_65202Path 4 (by decide) ⟨181752243756688653255737650,195845982777569926302400512⟩ true 81 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨3209860126295595743,3458764513820540928⟩
      .of243_7 18 (by decide) true 80 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨5048673437685795905751346,5440166188265831286177792⟩ false 79 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨408942548452549468366294834,440653461249532334180401152⟩ false 79 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨727008975026754611234563378,783383931110279705209602048⟩ true 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨13710867375407163873,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r75Ok : Holds B 75 81 :=
  leaf (k:=32) (rs:=c81r75) good (by decide) (by decide +kernel)

def c243r32 : List Token := [
  paired .of729_76 0 (by decide) ⟨1221089669527133012,9223372036854775808⟩
      .of81_28 0 (by decide) true 82 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨92189183134613977805911858,696341272098026404630757376⟩ false 86 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨5867848624341445089,44322175732766736384⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c243r32Ok : Holds B 32 243 :=
  leaf (k:=32) (rs:=c243r32) good (by decide) (by decide +kernel)

def c243r39 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨303412883548945482503147314,1882244374517045341508861952⟩ true 70 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨11894268113681539221,73786976294838206464⟩
      .of243_126 0 (by decide) true 86 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨336745190202436808058472498,2089023816294079213892272128⟩ false 86 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨28578476474803922821,177288702931066945536⟩
      .of729_86 0 (by decide) true 73 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨95154144909452313460,590295810358705651712⟩
      .of243_184 13 (by decide) false 88 (by decide +kernel)]

theorem c243r39Ok : Holds B 39 243 :=
  leaf (k:=32) (rs:=c243r39) good (by decide) (by decide +kernel)

def c243r44 : List Token := [
  lifted ⟨10059388991045694613,55340232221128654848⟩ .of243_104 12 (by decide) false 74 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨353650394216450198,1945555039024054272⟩
      .of81_28 0 (by decide) true 78 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨3772270871642135458,20752587082923245568⟩
      .of243_227 0 (by decide) true 83 (by decide +kernel)]

theorem c243r44Ok : Holds B 44 243 :=
  leaf (k:=32) (rs:=c243r44) good (by decide) (by decide +kernel)

def c243r62 : List Token := [
  joint .b124416_60594Path 0 (by decide) ⟨712628965673283765926393650,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨9439110301246692948,36893488147419103232⟩
      .of81_28 0 (by decide) false 86 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨589944393827918305,2305843009213693952⟩
      .of81_73 0 (by decide) false 83 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨113269323614960314700,442721857769029238784⟩
      .of81_64 0 (by decide) false 86 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨354366317862393676,1385067991648960512⟩
      .of81_64 0 (by decide) true 65 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨712628965673283761698535218,2785365088392105618523029504⟩ false 88 (by decide +kernel)]

theorem c243r62Ok : Holds B 62 243 :=
  leaf (k:=32) (rs:=c243r62) good (by decide) (by decide +kernel)

def c243r113 : List Token := [
  joint .b41472_100Path 5 (by decide) ⟨972908821501868338467457330,2089023816294079213892272128⟩ false 86 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨729681616126401253850518066,1566767862220559410419204096⟩ true 84 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨461751647704988293451206450,991470287811447751905902592⟩ true 77 (by decide +kernel),
  paired .of729_13 0 (by decide) ⟨536943376893173951,1152921504606846976⟩
      .of243_0 12 (by decide) true 86 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨729681616126401253548528178,1566767862220559410419204096⟩ false 84 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨34364376121163132914,73786976294838206464⟩
      .of2187_375 0 (by decide) true 85 (by decide +kernel)]

theorem c243r113Ok : Holds B 113 243 :=
  leaf (k:=32) (rs:=c243r113) good (by decide) (by decide +kernel)

def c243r120 : List Token := [
  joint .b41472_23140Path 0 (by decide) ⟨344362154100154404245901874,696341272098026404630757376⟩ false 86 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨207821536675933798724,420239888429195722752⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

theorem c243r120Ok : Holds B 120 243 :=
  leaf (k:=32) (rs:=c243r120) good (by decide) (by decide +kernel)

def c243r125 : List Token := [
  paired .of729_76 0 (by decide) ⟨18558680380700029,36028797018963968⟩
      .of2187_492 15 (by decide) true 74 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨76016354839347323261,147573952589676412928⟩
      .of2187_492 15 (by decide) false 86 (by decide +kernel)]

theorem c243r125Ok : Holds B 125 243 :=
  leaf (k:=32) (rs:=c243r125) good (by decide) (by decide +kernel)

def c243r143 : List Token := [
  paired .of729_413 0 (by decide) ⟨21736939683719727354,36893488147419103232⟩
      .of243_23 0 (by decide) false 85 (by decide +kernel),
  paired .of729_131 10 (by decide) ⟨53732059154702694,91197892454252544⟩
      .of81_28 1 (by decide) false 72 (by decide +kernel),
  joint .b41472_18610Path 3 (by decide) ⟨519249232836417330901589554,881306922499064668360802304⟩ true 80 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1018919047674362217,1729382256910270464⟩
      .of81_28 0 (by decide) true 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1478643323194329037221433906,2509659166022727122011815936⟩ true 72 (by decide +kernel),
  joint .b41472_40420Path 6 (by decide) ⟨2217964984791493555845407026,3764488749034090683017723904⟩ true 71 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨1752466160822908488569210674,2974410863434343255717707776⟩ true 77 (by decide +kernel)]

theorem c243r143Ok : Holds B 143 243 :=
  leaf (k:=32) (rs:=c243r143) good (by decide) (by decide +kernel)

def c243r194 : List Token := [
  paired .of729_90 0 (by decide) ⟨7370004360763650218,9223372036854775808⟩
      .of729_491 12 (by decide) false 85 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨2225666791466526323966609458,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨116182075739712963514930,145398897491341278707712⟩ false 50 (by decide +kernel),
  lifted ⟨8490245023599725081749,10625324586456701730816⟩ .of243_104 12 (by decide) true 80 (by decide +kernel)]

theorem c243r194Ok : Holds B 194 243 :=
  leaf (k:=32) (rs:=c243r194) good (by decide) (by decide +kernel)

def c243r201 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨1558242466560309043509055282,1882244374517045341508861952⟩ true 70 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨61085585643573676863,73786976294838206464⟩
      .of243_126 0 (by decide) true 86 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨120370521346459420103218,145398897491341278707712⟩ false 50 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨274885135396081546684,332041393326771929088⟩
      .of81_64 0 (by decide) true 85 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨3817849102723354814,4611686018427387904⟩
      .of6561_3663 12 (by decide) false 81 (by decide +kernel)]

theorem c243r201Ok : Holds B 201 243 :=
  leaf (k:=32) (rs:=c243r201) good (by decide) (by decide +kernel)

def c243r206 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨2363215684720457465536317490,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨1650687086899153046,1945555039024054272⟩
      .of81_28 0 (by decide) true 78 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨17607328926924299170,20752587082923245568⟩
      .of243_227 0 (by decide) true 83 (by decide +kernel)]

theorem c243r206Ok : Holds B 206 243 :=
  leaf (k:=32) (rs:=c243r206) good (by decide) (by decide +kernel)

def c243r224 : List Token := [
  paired .of729_170 0 (by decide) ⟨34034769066192761764,36893488147419103232⟩
      .of243_23 0 (by decide) false 85 (by decide +kernel),
  paired .of729_131 10 (by decide) ⟨84131356639453542,91197892454252544⟩
      .of81_28 1 (by decide) false 72 (by decide +kernel),
  joint .b41472_18610Path 3 (by decide) ⟨813018207002772220355190322,881306922499064668360802304⟩ true 80 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1595379799977785705,1729382256910270464⟩
      .of81_28 0 (by decide) true 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨2315196378535238077892039218,2509659166022727122011815936⟩ true 72 (by decide +kernel),
  joint .b41472_40420Path 6 (by decide) ⟨3472794567802857116851314994,3764488749034090683017723904⟩ true 71 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨2743936448634356240475113266,2974410863434343255717707776⟩ true 77 (by decide +kernel)]

theorem c243r224Ok : Holds B 224 243 :=
  leaf (k:=32) (rs:=c243r224) good (by decide) (by decide +kernel)

theorem node9r0 : Holds B 0 9 :=
  split (r:=0) (m:=9) c27r0Ok c27r9Ok c27r18Ok

theorem node81r39 : Holds B 39 81 :=
  split (r:=39) (m:=81) c243r39Ok c243r120Ok c243r201Ok

theorem node27r12 : Holds B 12 27 :=
  split (r:=12) (m:=27) c81r12Ok node81r39 c81r66Ok

theorem node27r21 : Holds B 21 27 :=
  split (r:=21) (m:=27) c81r21Ok c81r48Ok c81r75Ok

theorem node9r3 : Holds B 3 9 :=
  split (r:=3) (m:=9) c27r3Ok node27r12 node27r21

theorem node3r0 : Holds B 0 3 :=
  split (r:=0) (m:=3) node9r0 node9r3 original

theorem node9r4 : Holds B 4 9 :=
  split (r:=4) (m:=9) c27r4Ok c27r13Ok c27r22Ok

theorem node9r7 : Holds B 7 9 :=
  split (r:=7) (m:=9) c27r7Ok c27r16Ok c27r25Ok

theorem node3r1 : Holds B 1 3 :=
  split (r:=1) (m:=3) c9r1Ok node9r4 node9r7

theorem node81r32 : Holds B 32 81 :=
  split (r:=32) (m:=81) c243r32Ok c243r113Ok c243r194Ok

theorem node27r5 : Holds B 5 27 :=
  split (r:=5) (m:=27) c81r5Ok node81r32 c81r59Ok

theorem node27r14 : Holds B 14 27 :=
  split (r:=14) (m:=27) c81r14Ok c81r41Ok c81r68Ok

theorem node9r5 : Holds B 5 9 :=
  split (r:=5) (m:=9) node27r5 node27r14 c27r23Ok

theorem node81r62 : Holds B 62 81 :=
  split (r:=62) (m:=81) c243r62Ok c243r143Ok c243r224Ok

theorem node27r8 : Holds B 8 27 :=
  split (r:=8) (m:=27) c81r8Ok c81r35Ok node81r62

theorem node81r44 : Holds B 44 81 :=
  split (r:=44) (m:=81) c243r44Ok c243r125Ok c243r206Ok

theorem node27r17 : Holds B 17 27 :=
  split (r:=17) (m:=27) c81r17Ok node81r44 c81r71Ok

theorem node9r8 : Holds B 8 9 :=
  split (r:=8) (m:=9) node27r8 node27r17 c27r26Ok

theorem node3r2 : Holds B 2 3 :=
  split (r:=2) (m:=3) c9r2Ok node9r5 node9r8

theorem complete : Holds B 0 1 :=
  split (r:=0) (m:=1) node3r0 node3r1 node3r2

theorem covered (n : ℕ) : Covered (value B n) := by
  simpa only [one_mul,zero_add] using complete n

theorem entire (n : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P (value B n) → Q P (value B n) :=
  PowerThreadTernary.use_covered (covered n) inv

theorem joined (n : ℕ) : PowerThreadLine.Joined (value B n) :=
  PowerThreadLine.by_rank.mpr (fun _ inv => entire n inv)

theorem avoids {h : ℕ} (s : PowerThreadLine.Separated h) (n : ℕ) : parent h≠value B n := by
  intro e
  apply s.2
  rw [e]
  exact joined n

#print axioms split
#print axioms leaf
#print axioms good
#print axioms original
#print axioms c9r1Ok
#print axioms c9r2Ok
#print axioms c27r0Ok
#print axioms c27r3Ok
#print axioms c27r4Ok
#print axioms c27r7Ok
#print axioms c27r9Ok
#print axioms c27r13Ok
#print axioms c27r16Ok
#print axioms c27r18Ok
#print axioms c27r22Ok
#print axioms c27r23Ok
#print axioms c27r25Ok
#print axioms c27r26Ok
#print axioms c81r5Ok
#print axioms c81r8Ok
#print axioms c81r12Ok
#print axioms c81r14Ok
#print axioms c81r17Ok
#print axioms c81r21Ok
#print axioms c81r35Ok
#print axioms c81r41Ok
#print axioms c81r48Ok
#print axioms c81r59Ok
#print axioms c81r66Ok
#print axioms c81r68Ok
#print axioms c81r71Ok
#print axioms c81r75Ok
#print axioms c243r32Ok
#print axioms c243r39Ok
#print axioms c243r44Ok
#print axioms c243r62Ok
#print axioms c243r113Ok
#print axioms c243r120Ok
#print axioms c243r125Ok
#print axioms c243r143Ok
#print axioms c243r194Ok
#print axioms c243r201Ok
#print axioms c243r206Ok
#print axioms c243r224Ok
#print axioms node9r0
#print axioms node81r39
#print axioms node27r12
#print axioms node27r21
#print axioms node9r3
#print axioms node3r0
#print axioms node9r4
#print axioms node9r7
#print axioms node3r1
#print axioms node81r32
#print axioms node27r5
#print axioms node27r14
#print axioms node9r5
#print axioms node81r62
#print axioms node27r8
#print axioms node81r44
#print axioms node27r17
#print axioms node9r8
#print axioms node3r2
#print axioms complete
#print axioms covered
#print axioms entire
#print axioms joined
#print axioms avoids
end CollatzConjecture.PowerThreadNeighbours
