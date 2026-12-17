import Collatz.Community.Ledger.Row314StockForest

namespace CollatzConjecture.Row314EarlierBottom

open ThreeHeightSixGateCertificates (Form value)
open Row314MergeForest (Offer low high Ready lifted)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314Ray29Transfer (B)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

abbrev bottom (t : ℕ) := 1876520883988 + 1114512556032*t

structure Cell where
  first : ℕ
  depth : ℕ
  sourceFirst : ℕ
  sourceStep : ℕ
  clock : ℕ
  crossed : Bool

def targetIndex (c : Cell) (j : ℕ) := c.first + 3^c.depth*j
def sourceIndex (c : Cell) (j : ℕ) := c.sourceFirst + c.sourceStep*j

private def earlier (c : Cell) : Offer :=
  (⟨B c.sourceFirst, 2972033482752*c.sourceStep⟩,c.clock)
private def later (c : Cell) : Offer :=
  (⟨bottom c.first, 1114512556032*3^c.depth⟩,21)

private def Joins (c : Cell) : Prop :=
  if c.crossed then low (earlier c) = high (later c) ∧ high (earlier c) = low (later c)
  else low (earlier c) = low (later c) ∧ high (earlier c) = high (later c)

private instance (c : Cell) : Decidable (Joins c) := by
  unfold Joins; split <;> infer_instance

private def Valid (c : Cell) (r : ℕ) : Prop :=
  c.first%81=r ∧ 3^c.depth%81=0 ∧ c.first<3^c.depth ∧
  c.sourceFirst<c.first ∧ c.sourceStep≤3^c.depth ∧
  2^c.clock ∣ (earlier c).1.slope ∧ 2^21 ∣ (later c).1.slope ∧ Joins c
private instance (c : Cell) (r : ℕ) : Decidable (Valid c r) := by
  unfold Valid; infer_instance

private theorem earlier_value (c : Cell) (j : ℕ) :
    value (earlier c).1 j = B (sourceIndex c j) := by
  simp only [earlier,value,B,sourceIndex]
  ring
private theorem later_value (c : Cell) (j : ℕ) :
    value (later c).1 j = bottom (targetIndex c j) := by
  simp only [later,value,bottom,targetIndex]
  ring

private theorem pay {c : Cell} {r : ℕ} (v : Valid c r) (j : ℕ)
    {P : ℕ → Prop} (inv : Inv P) (funds : Below old P (B (targetIndex c j))) :
    Q P (bottom (targetIndex c j)) := by
  obtain ⟨_,_,_,less,step,divS,divT,edge⟩ := v
  have smaller : sourceIndex c j < targetIndex c j :=
    Nat.add_lt_add_of_lt_of_le less (Nat.mul_le_mul_right j step)
  have w : old (B (sourceIndex c j)) < old (B (targetIndex c j)) := by
    rw [Row314StockForest.price29, Row314StockForest.price29]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide +kernel)
    apply Nat.mul_lt_mul_of_pos_left _ (by decide +kernel)
    unfold B
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left smaller (by decide)) _
  have ticket := funds (B (sourceIndex c j)) (by unfold B; omega) (by unfold B; omega) w
  rw [← earlier_value c j] at ticket
  have src := (lifted inv (earlier c) (by change 0 < B _; unfold B; omega) divS).mp ticket
  rw [← later_value c j]
  apply (lifted inv (later c) (by change 0 < bottom _; unfold bottom; omega) divT).mpr
  unfold Ready at src ⊢
  unfold Joins at edge
  split at edge
  · rw [edge.1, edge.2] at src
    exact src.symm
  · rw [edge.1, edge.2] at src
    exact src

private def cell0 : {c : Cell // Valid c 0} :=
  ⟨⟨653087124563169192643212003,57,514943063728501570625747776,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell1 : {c : Cell // Valid c 1} :=
  ⟨⟨684483773503223670021469711,59,479732040701243266658614080,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell2 : {c : Cell // Valid c 2} :=
  ⟨⟨1495942850119008739154774969,57,1179513981259815886378908480,1237940039285380274899124224,114,false⟩, by decide +kernel⟩

private def cell3 : {c : Cell // Valid c 3} :=
  ⟨⟨69565591230541148803559898,55,61707093889023505901697856,154742504910672534362390528,111,true⟩, by decide +kernel⟩

private def cell4 : {c : Cell // Valid c 4} :=
  ⟨⟨42106396191387031114846311928,60,39347974153982919343764290368,39614081257132168796771975168,119,false⟩, by decide +kernel⟩

private def cell5 : {c : Cell // Valid c 5} :=
  ⟨⟨5477919074384117346291119,53,5466492388588759572167488,19342813113834066795298816,108,true⟩, by decide +kernel⟩

private def cell6 : {c : Cell // Valid c 6} :=
  ⟨⟨5898170115483973892126800701,60,5511776505521282651029388096,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell7 : {c : Cell // Valid c 7} :=
  ⟨⟨12492495278474203130668723258,60,11674102411944370536277228352,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell8 : {c : Cell // Valid c 8} :=
  ⟨⟨10087237395739107153759041720,59,7069811101771904527834954560,9903520314283042199192993792,117,false⟩, by decide +kernel⟩

private def cell9 : {c : Cell // Valid c 9} :=
  ⟨⟨321598402761637515250196638848,62,267137997167609202029991443264,316912650057057350374175801344,122,false⟩, by decide +kernel⟩

private def cell10 : {c : Cell // Valid c 10} :=
  ⟨⟨42125519039719102941458454958,60,39365844249977380446393219904,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell11 : {c : Cell // Valid c 11} :=
  ⟨⟨26457475164926231416129209056,60,24724225845338702198307175232,39614081257132168796771975168,119,false⟩, by decide +kernel⟩

private def cell12 : {c : Cell // Valid c 12} :=
  ⟨⟨8741855781276156054336425214,60,8169170160657471734432283456,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell13 : {c : Cell // Valid c 13} :=
  ⟨⟨3543997732936346063166977353,59,2483870809618434080289995584,9903520314283042199192993792,117,false⟩, by decide +kernel⟩

private def cell14 : {c : Cell // Valid c 14} :=
  ⟨⟨5234221917753864808310165327,59,3668493044379540207384542016,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell15 : {c : Cell // Valid c 15} :=
  ⟨⟨39696214827721619462426142027,60,37095685604450940729043336000,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell16 : {c : Cell // Valid c 16} :=
  ⟨⟨1685403837979196552168997841,60,1574991750763851803222227776,39614081257132168796771975168,119,false⟩, by decide +kernel⟩

private def cell17 : {c : Cell // Valid c 17} :=
  ⟨⟨6312551569278672575304112283,60,5899011515131032017082399552,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell18 : {c : Cell // Valid c 18} :=
  ⟨⟨1276593432200778169746502209,57,1006562384081372483058547520,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell19 : {c : Cell // Valid c 19} :=
  ⟨⟨17690543168154227847993465181,60,16531622231133568611128589120,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell20 : {c : Cell // Valid c 20} :=
  ⟨⟨797709380976664753949428034,57,628974140134588472110496576,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell21 : {c : Cell // Valid c 21} :=
  ⟨⟨36119393764317018010234495983,60,33753184809166664795618949952,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell22 : {c : Cell // Valid c 22} :=
  ⟨⟨31219414296587376747259057897,60,29174206722917823048552954688,39614081257132168796771975168,119,false⟩, by decide +kernel⟩

private def cell23 : {c : Cell // Valid c 23} :=
  ⟨⟨9747706692085439450848115549,59,6831845259994742286588197696,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell24 : {c : Cell // Valid c 24} :=
  ⟨⟨476188962683497888641438894,57,375463233212492769410562880,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell25 : {c : Cell // Valid c 25} :=
  ⟨⟨1464153507650230045899775351,59,1026176773380618641768332096,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell26 : {c : Cell // Valid c 26} :=
  ⟨⟨282010544593859587946717655206,62,234254061637202133001042017088,316912650057057350374175801344,122,true⟩, by decide +kernel⟩

private def cell27 : {c : Cell // Valid c 27} :=
  ⟨⟨2878682226330535764978006,52,2154508071274882448636736,4835703278458516698824704,106,true⟩, by decide +kernel⟩

private def cell28 : {c : Cell // Valid c 28} :=
  ⟨⟨2836405085417660847159884917,59,1987942523339291675969338176,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell29 : {c : Cell // Valid c 29} :=
  ⟨⟨13880764991222788889020010015,59,9728569139999228773092440896,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell30 : {c : Cell // Valid c 30} :=
  ⟨⟨7861109813498356743799657479,59,5509591898292641463614454592,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell31 : {c : Cell // Valid c 31} :=
  ⟨⟨1419645826041744843317562142,57,1119355662631206375891548992,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell32 : {c : Cell // Valid c 32} :=
  ⟨⟨31971871193802930765411601964,60,29877369596535587600132619072,39614081257132168796771975168,119,false⟩, by decide +kernel⟩

private def cell33 : {c : Cell // Valid c 33} :=
  ⟨⟨12957362816572925514918037779,62,10763125443626249266545179456,316912650057057350374175801344,122,true⟩, by decide +kernel⟩

private def cell34 : {c : Cell // Valid c 34} :=
  ⟨⟨5155510102758975485261027266,59,3613326536280251954243976000,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell35 : {c : Cell // Valid c 35} :=
  ⟨⟨957790274880120810170440697,57,755193970308364414840093504,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell36 : {c : Cell // Valid c 36} :=
  ⟨⟨140585166476523771791035356,55,124703922064307149037779776,154742504910672534362390528,111,true⟩, by decide +kernel⟩

private def cell37 : {c : Cell // Valid c 37} :=
  ⟨⟨10329988486739276200882748671,59,7239947313580022492451453760,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell38 : {c : Cell // Valid c 38} :=
  ⟨⟨445574157758460977331848024,57,351324215843112547106569024,1237940039285380274899124224,114,false⟩, by decide +kernel⟩

private def cell39 : {c : Cell // Valid c 39} :=
  ⟨⟨25388930574103213653659557851,60,23725682423313836995345791808,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell40 : {c : Cell // Valid c 40} :=
  ⟨⟨7106553176235272610266003350,59,4980748104719232069444713280,9903520314283042199192993792,117,false⟩, by decide +kernel⟩

private def cell41 : {c : Cell // Valid c 41} :=
  ⟨⟨34396425590876470280831961308,60,32143089591126097080156830528,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell42 : {c : Cell // Valid c 42} :=
  ⟨⟨1033573596816226492618458846,57,814947247489266873730743104,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell43 : {c : Cell // Valid c 43} :=
  ⟨⟨252846660878171420633499599485,62,210028874513955238125876951872,316912650057057350374175801344,122,true⟩, by decide +kernel⟩

private def cell44 : {c : Cell // Valid c 44} :=
  ⟨⟨109435420658659148337135817052,62,90903309353861896548314659648,316912650057057350374175801344,122,false⟩, by decide +kernel⟩

private def cell45 : {c : Cell // Valid c 45} :=
  ⟨⟨2463841323500883979115178,52,1844026398353052035857216,4835703278458516698824704,106,true⟩, by decide +kernel⟩

private def cell46 : {c : Cell // Valid c 46} :=
  ⟨⟨40246230812963768102601983890,60,37609669624199760834922167104,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell47 : {c : Cell // Valid c 47} :=
  ⟨⟨6311364261300035538387491,53,6298199047397704559901504,19342813113834066795298816,108,true⟩, by decide +kernel⟩

private def cell48 : {c : Cell // Valid c 48} :=
  ⟨⟨39819683479110924629713162323,60,37211065730586914161631050560,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell49 : {c : Cell // Valid c 49} :=
  ⟨⟨39906951638821419157945303,55,35398851185503217525078848,154742504910672534362390528,111,false⟩, by decide +kernel⟩

private def cell50 : {c : Cell // Valid c 50} :=
  ⟨⟨9375061835375151671000894,55,8316005235601521943657280,154742504910672534362390528,111,true⟩, by decide +kernel⟩

private def cell51 : {c : Cell // Valid c 51} :=
  ⟨⟨579141807073451750609822112,59,405901340130810622978964288,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell52 : {c : Cell // Valid c 52} :=
  ⟨⟨1076869781199882297501727633,57,849085219278538241479949120,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell53 : {c : Cell // Valid c 53} :=
  ⟨⟨13703866829343117585018236906,59,9604587068429443172012276544,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell54 : {c : Cell // Valid c 54} :=
  ⟨⟨300438199203807202636437315,57,236888097989318594025110336,1237940039285380274899124224,114,false⟩, by decide +kernel⟩

private def cell55 : {c : Cell // Valid c 55} :=
  ⟨⟨879078459885231487121302636,57,693131648696665130056956736,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell56 : {c : Cell // Valid c 56} :=
  ⟨⟨61873351481634448741897295,55,54883810251145453656750912,154742504910672534362390528,111,true⟩, by decide +kernel⟩

private def cell57 : {c : Cell // Valid c 57} :=
  ⟨⟨131936761394299890065396478,55,117032486589396635077458752,154742504910672534362390528,111,true⟩, by decide +kernel⟩

private def cell58 : {c : Cell // Valid c 58} :=
  ⟨⟨4156483761656474978082555850,59,2913142011994897586435799872,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell59 : {c : Cell // Valid c 59} :=
  ⟨⟨40234064932905623312890473905,60,37598300740196663527684062016,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell60 : {c : Cell // Valid c 60} :=
  ⟨⟨32666041352301721725329870235,60,30526064140018362294782278464,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell61 : {c : Cell // Valid c 61} :=
  ⟨⟨1260078634279447000485744157,57,993540873905137484758661952,1237940039285380274899124224,114,false⟩, by decide +kernel⟩

private def cell62 : {c : Cell // Valid c 62} :=
  ⟨⟨6454498589185331821757859233,60,6031659477809553047788075840,39614081257132168796771975168,119,false⟩, by decide +kernel⟩

private def cell63 : {c : Cell // Valid c 63} :=
  ⟨⟨9187786409050282241477933658,60,8585887533865366185944693568,39614081257132168796771975168,119,false⟩, by decide +kernel⟩

private def cell64 : {c : Cell // Valid c 64} :=
  ⟨⟨61127452129558628678534809840,62,50775952223718854009344375616,316912650057057350374175801344,122,true⟩, by decide +kernel⟩

private def cell65 : {c : Cell // Valid c 65} :=
  ⟨⟨68935939404528251874352883339,62,57262127632650249059184032576,316912650057057350374175801344,122,false⟩, by decide +kernel⟩

private def cell66 : {c : Cell // Valid c 66} :=
  ⟨⟨377330885177900011924061239698,62,313432579485215586923310103360,316912650057057350374175801344,122,false⟩, by decide +kernel⟩

private def cell67 : {c : Cell // Valid c 67} :=
  ⟨⟨31467132936133619744754730030,60,29405697125991529940505475904,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell68 : {c : Cell // Valid c 68} :=
  ⟨⟨443913057217322145945881816,57,350014479102570869680126784,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell69 : {c : Cell // Valid c 69} :=
  ⟨⟨36877282487588617204141435425,60,34461423665784511311836756800,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell70 : {c : Cell // Valid c 70} :=
  ⟨⟨188463881736888594494049970693,62,156548861789406823191086775104,316912650057057350374175801344,122,true⟩, by decide +kernel⟩

private def cell71 : {c : Cell // Valid c 71} :=
  ⟨⟨42204230854713992264507593019,60,39439399594109764783913974592,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell72 : {c : Cell // Valid c 72} :=
  ⟨⟨16388591176874946964946166945,60,15314962104968157304854821696,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell73 : {c : Cell // Valid c 73} :=
  ⟨⟨17851038645425927401740106,53,17813802204552619246107456,19342813113834066795298816,108,false⟩, by decide +kernel⟩

private def cell74 : {c : Cell // Valid c 74} :=
  ⟨⟨7177791976883917035304898,57,5659511652223600651549504,1237940039285380274899124224,114,true⟩, by decide +kernel⟩

private def cell75 : {c : Cell // Valid c 75} :=
  ⟨⟨4519473650690189653844060340,59,3167549621000462507323833152,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell76 : {c : Cell // Valid c 76} :=
  ⟨⟨26101901341026717566467260964,60,24391945933065116040368896832,39614081257132168796771975168,119,true⟩, by decide +kernel⟩

private def cell77 : {c : Cell // Valid c 77} :=
  ⟨⟨9409738661967037073780452460,59,6594974644420220085507078976,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def cell78 : {c : Cell // Valid c 78} :=
  ⟨⟨917109837191854127677485201,59,642771955705332824060083008,9903520314283042199192993792,117,false⟩, by decide +kernel⟩

private def cell79 : {c : Cell // Valid c 79} :=
  ⟨⟨980075790471856517930722381,57,772765548806797503340100416,1237940039285380274899124224,114,false⟩, by decide +kernel⟩

private def cell80 : {c : Cell // Valid c 80} :=
  ⟨⟨9102476674742281551673190351,59,6379624878848959120940350272,9903520314283042199192993792,117,true⟩, by decide +kernel⟩

private def witness : (r : Fin 81) → {c : Cell // Valid c r.val}
  | ⟨0,_⟩ => cell0
  | ⟨1,_⟩ => cell1
  | ⟨2,_⟩ => cell2
  | ⟨3,_⟩ => cell3
  | ⟨4,_⟩ => cell4
  | ⟨5,_⟩ => cell5
  | ⟨6,_⟩ => cell6
  | ⟨7,_⟩ => cell7
  | ⟨8,_⟩ => cell8
  | ⟨9,_⟩ => cell9
  | ⟨10,_⟩ => cell10
  | ⟨11,_⟩ => cell11
  | ⟨12,_⟩ => cell12
  | ⟨13,_⟩ => cell13
  | ⟨14,_⟩ => cell14
  | ⟨15,_⟩ => cell15
  | ⟨16,_⟩ => cell16
  | ⟨17,_⟩ => cell17
  | ⟨18,_⟩ => cell18
  | ⟨19,_⟩ => cell19
  | ⟨20,_⟩ => cell20
  | ⟨21,_⟩ => cell21
  | ⟨22,_⟩ => cell22
  | ⟨23,_⟩ => cell23
  | ⟨24,_⟩ => cell24
  | ⟨25,_⟩ => cell25
  | ⟨26,_⟩ => cell26
  | ⟨27,_⟩ => cell27
  | ⟨28,_⟩ => cell28
  | ⟨29,_⟩ => cell29
  | ⟨30,_⟩ => cell30
  | ⟨31,_⟩ => cell31
  | ⟨32,_⟩ => cell32
  | ⟨33,_⟩ => cell33
  | ⟨34,_⟩ => cell34
  | ⟨35,_⟩ => cell35
  | ⟨36,_⟩ => cell36
  | ⟨37,_⟩ => cell37
  | ⟨38,_⟩ => cell38
  | ⟨39,_⟩ => cell39
  | ⟨40,_⟩ => cell40
  | ⟨41,_⟩ => cell41
  | ⟨42,_⟩ => cell42
  | ⟨43,_⟩ => cell43
  | ⟨44,_⟩ => cell44
  | ⟨45,_⟩ => cell45
  | ⟨46,_⟩ => cell46
  | ⟨47,_⟩ => cell47
  | ⟨48,_⟩ => cell48
  | ⟨49,_⟩ => cell49
  | ⟨50,_⟩ => cell50
  | ⟨51,_⟩ => cell51
  | ⟨52,_⟩ => cell52
  | ⟨53,_⟩ => cell53
  | ⟨54,_⟩ => cell54
  | ⟨55,_⟩ => cell55
  | ⟨56,_⟩ => cell56
  | ⟨57,_⟩ => cell57
  | ⟨58,_⟩ => cell58
  | ⟨59,_⟩ => cell59
  | ⟨60,_⟩ => cell60
  | ⟨61,_⟩ => cell61
  | ⟨62,_⟩ => cell62
  | ⟨63,_⟩ => cell63
  | ⟨64,_⟩ => cell64
  | ⟨65,_⟩ => cell65
  | ⟨66,_⟩ => cell66
  | ⟨67,_⟩ => cell67
  | ⟨68,_⟩ => cell68
  | ⟨69,_⟩ => cell69
  | ⟨70,_⟩ => cell70
  | ⟨71,_⟩ => cell71
  | ⟨72,_⟩ => cell72
  | ⟨73,_⟩ => cell73
  | ⟨74,_⟩ => cell74
  | ⟨75,_⟩ => cell75
  | ⟨76,_⟩ => cell76
  | ⟨77,_⟩ => cell77
  | ⟨78,_⟩ => cell78
  | ⟨79,_⟩ => cell79
  | ⟨80,_⟩ => cell80
  | ⟨n+81,h⟩ => by omega

def chart (r : Fin 81) : Cell := (witness r).val

theorem address (r : Fin 81) (j : ℕ) : targetIndex (chart r) j % 81 = r.val := by
  obtain ⟨a,b,_⟩ := (witness r).property
  unfold chart targetIndex
  rw [Nat.add_mod, Nat.mul_mod, b, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, a]
  exact Nat.mod_eq_of_lt r.isLt

theorem smaller (r : Fin 81) (j : ℕ) :
    sourceIndex (chart r) j < targetIndex (chart r) j := by
  obtain ⟨_,_,_,a,b,_⟩ := (witness r).property
  exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right j b)

theorem purchased (r : Fin 81) (j : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (funds : Below old P (B (targetIndex (chart r) j))) :
    Q P (bottom (targetIndex (chart r) j)) :=
  pay (witness r).property j inv funds

#print axioms address
#print axioms smaller
#print axioms purchased
end CollatzConjecture.Row314EarlierBottom
