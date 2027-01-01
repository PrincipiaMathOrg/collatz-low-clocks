import Collatz.Community.Ledger.PowerThreadNeighbours

/-!
# Dropping a ternary condition on the height-one buyer

Different branches use different receipts. A virtual receipt carries a
constraint on the actual index in the book.
-/
namespace CollatzConjecture.PowerThreadUnwind
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank Source)
open PowerThreadTernary (Token sub sub_value joint paired Covered)
open PowerThreadNeighbours (Holds Good split leaf lifted direct)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 500

def virtualGate {gs : List Gate} {a d : ℕ}
    (use : Row314VirtualLocalRays.Used gs a d) (i : ℕ) (hi : i< gs.length)
    (w : Form) (back : Bool) (k : ℕ) : Token := by
  refine ⟨⟨sub (gs[i]'hi).form (sub ⟨a,d⟩ w),back,k,k⟩,?_⟩
  intro t
  refine .inl (.inr (.inr (.inr ⟨gs,a,d,use,gs[i]'hi,List.getElem_mem ..,value w t,?_⟩)))
  change value (sub _ _) _=_
  rw [sub_value,sub_value]
  rfl

def B : Form := ⟨3512105790603346,6847565144260608⟩

theorem good : Good B := fun t =>
  ⟨by unfold value B;dsimp;omega,PowerThreadMask.unmarked Extra (by unfold value B;dsimp;omega)⟩

theorem original : Holds B 0 3 := by
  intro t
  rw [show value B (0+3*t)=value PowerThreadOffsets.B t by
    unfold B PowerThreadOffsets.B value;dsimp;omega]
  exact PowerThreadNeighbours.covered _

def c9r5 : List Token := [
  joint .b41472_31204Path 4 (by decide) ⟨2108748089472575991563314,3442605166011971360784384⟩ false 72 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨9762722636447111072050,15937986879685052596224⟩ true 69 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨527187022368143992521778,860651291502992840196096⟩ false 70 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨6326244268417727910261298,10327815498035914082353152⟩ true 72 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨529661601369743428,864691128455135232⟩
      .of81_28 0 (by decide) false 78 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨19994055959443684981985074,32640997129594987717066752⟩ false 80 (by decide +kernel),
  joint .b4608_1202Path 1 (by decide) ⟨14995541969582763737827378,24480747847196240787800064⟩ true 78 (by decide +kernel),
  joint .b4608_1202Path 3 (by decide) ⟨468610686549461366806834,765023370224882524618752⟩ true 73 (by decide +kernel),
  joint .b4608_1202Path 20 (by decide) ⟨28468099207879778033521714,46475169741161613370589184⟩ true 71 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨937221373098922733613874,1530046740449765049237504⟩ true 74 (by decide +kernel),
  joint .b41472_13490Path 3 (by decide) ⟨6664685319814557673105714,10880332376531662572355584⟩ false 80 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨22069233390405964,36028797018963968⟩
      .of81_64 0 (by decide) false 76 (by decide +kernel),
  paired .of729_87 0 (by decide) ⟨132415400342435789,216172782113783808⟩
      .of81_25 0 (by decide) false 81 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨3332342659907278823901490,5440166188265831286177792⟩ true 79 (by decide +kernel)]

theorem c9r5Ok : Holds B 5 9 :=
  leaf (k:=32) (rs:=c9r5) good (by decide) (by decide +kernel)

def c27r8 : List Token := [
  paired .of729_76 0 (by decide) ⟨817891977521455180,2594073385365405696⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨214405474555384346889010,680020773533228910772224⟩ true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨13721950371544600606396210,43521329506126650289422336⟩ true 82 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1715243796443075085324082,5440166188265831286177792⟩ false 79 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨27443900743089199837385266,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨23155791251981512335307570,73442243541588722363400192⟩ false 78 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨321608211833076560204338,1020031160299843366158336⟩ false 75 (by decide +kernel),
  paired .of729_656 0 (by decide) ⟨8519708099181825,27021597764222976⟩
      .of27_13 18 (by decide) false 73 (by decide +kernel)]

theorem c27r8Ok : Holds B 8 27 :=
  leaf (k:=32) (rs:=c27r8) good (by decide) (by decide +kernel)

def c27r11 : List Token := [
  joint .b41472_9394Path 5 (by decide) ⟨62632081068760512930327346,146884487083177444726800384⟩ false 79 (by decide +kernel),
  joint .b41472_9394Path 6 (by decide) ⟨2319706706250389367789874,5440166188265831286177792⟩ false 79 (by decide +kernel),
  virtualGate .u23748 0 (by decide) ⟨30005489194692,70368744177664⟩ false 81,
  joint .b41472_12772Path 0 (by decide) ⟨41754720712507008417042994,97922991388784963151200256⟩ true 80 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨1106122353673166916,2594073385365405696⟩
      .of81_28 0 (by decide) false 78 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨289963338281298644043826,680020773533228910772224⟩ true 76 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨39634363801325008413561394,92950339482323226741178368⟩ true 72 (by decide +kernel),
  joint .b41472_40420Path 6 (by decide) ⟨59451545701987512633598258,139425509223484840111767552⟩ true 71 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨46974060801570380352472882,110163365312383083545100288⟩ true 77 (by decide +kernel)]

theorem c27r11Ok : Holds B 11 27 :=
  leaf (k:=32) (rs:=c27r11) good (by decide) (by decide +kernel)

def c27r17 : List Token := [
  paired .of729_76 0 (by decide) ⟨1682583105976590412,2594073385365405696⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨1121722070651060274,1729382256910270464⟩
      .of243_23 0 (by decide) true 78 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨56458120413840296397375538,87042659012253300578844672⟩ false 83 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨1682583105976590404,2594073385365405696⟩
      .of81_28 0 (by decide) false 78 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨63515385465570335271407410,97922991388784963151200256⟩ false 80 (by decide +kernel),
  joint .b4608_1202Path 1 (by decide) ⟨47636539099177751454894130,73442243541588722363400192⟩ true 78 (by decide +kernel),
  joint .b4608_1202Path 3 (by decide) ⟨1488641846849304732965170,2295070110674647573856256⟩ true 73 (by decide +kernel),
  joint .b4608_1202Path 20 (by decide) ⟨90434992196095262527640626,139425509223484840111767552⟩ true 71 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨2977283693698609465930546,4590140221349295147712512⟩ true 74 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨5292948788797526584215346,8160249282398746929266688⟩ false 78 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨220539532866563608807474,340010386766614455386112⟩ false 75 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨5652187012255952489826610,8714094326467802506985472⟩ true 67 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨28229060206920141928548658,43521329506126650289422336⟩ true 82 (by decide +kernel)]

theorem c27r17Ok : Holds B 17 27 :=
  leaf (k:=32) (rs:=c27r17) good (by decide) (by decide +kernel)

def c27r19 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨6297675480883198405545778,8714094326467802506985472⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨2099225160294399468515890,2904698108822600835661824⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨174935430024533289042994,242058175735216736305152⟩ true 65 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨1965803899534947493530418,2720083094132915643088896⟩ true 78 (by decide +kernel),
  joint .b41472_23218Path 9 (by decide) ⟨11794823397209684636022322,16320498564797493858533376⟩ true 79 (by decide +kernel),
  joint .b41472_23218Path 8 (by decide) ⟨44783470086280521352397362,61966892988215484494118912⟩ true 73 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨4745427246759257989,6566248256706183168⟩
      .of729_86 0 (by decide) false 73 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨2812105035116597324,3891110078048108544⟩
      .of81_64 0 (by decide) false 76 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨234342086259716442,324259173170675712⟩
      .of59049_34521 15 (by decide) true 74 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨10627327373990397149071666,14705034175914416730537984⟩ false 63 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨156228057506477628,216172782113783808⟩
      .of243_206 11 (by decide) true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨141537880766516215336390450,195845982777569926302400512⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1186356811689814497,1641562064176545792⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c27r19Ok : Holds B 19 27 :=
  leaf (k:=32) (rs:=c27r19) good (by decide) (by decide +kernel)

def c27r22 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨7265908183824065350766386,8714094326467802506985472⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨2421969394608021783589426,2904698108822600835661824⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨201830782884001815299122,242058175735216736305152⟩ true 65 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨2152861684096019357336626,2581953874508978520588288⟩ false 70 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨25834340209152232288039474,30983446494107742247059456⟩ true 72 (by decide +kernel),
  joint .b13824_4274Path 1 (by decide) ⟨68891573891072619210191410,82622523984287312658825216⟩ true 75 (by decide +kernel),
  joint .b124416_23730Path 0 (by decide) ⟨61236954569842328138991922,73442243541588722363400192⟩ false 78 (by decide +kernel),
  lifted ⟨77866814384259959100,93386641873154605056⟩ .of729_105 5 (by decide) false 70 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨18144282835508837971956274,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨4490192893140787827250,5385144351531158470656⟩ false 50 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨81649272759789778027450930,97922991388784963151200256⟩ false 80 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨9072141417754419775967794,10880332376531662572355584⟩ false 80 (by decide +kernel)]

theorem c27r22Ok : Holds B 22 27 :=
  leaf (k:=32) (rs:=c27r22) good (by decide) (by decide +kernel)

def c81r2 : List Token := [
  lifted ⟨54939016582947653948,1770887431076116955136⟩ .of729_105 5 (by decide) false 79 (by decide +kernel),
  direct ⟨132185465650,77309411328⟩ (fun t => .gate3 t) ⟨157181787251321,5066549580791808⟩ true 82,
  paired .of729_220 0 (by decide) ⟨241431225218031684,7782220156096217088⟩
      .of81_28 0 (by decide) false 78 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨281923355920376940850,9087431093208829919232⟩ false 46 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨81575045115849808,2629465015396073472⟩
      .of243_65 0 (by decide) true 59 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨1350181271542521747605554,43521329506126650289422336⟩ false 82 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨78590893625660,2533274790395904⟩
      .of81_64 0 (by decide) false 68 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨1716844268217113292,55340232221128654848⟩
      .of81_64 0 (by decide) true 83 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨203707596277714124,6566248256706183168⟩
      .of81_64 0 (by decide) true 72 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨429211067054278314,13835058055282163712⟩
      .of729_491 12 (by decide) false 84 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨5767278204811509792755506,185900678964646453482356736⟩ true 73 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨3417646343592005803210546,110163365312383083545100288⟩ true 77 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨572281422739037772,18446744073709551616⟩
      .of81_64 0 (by decide) true 83 (by decide +kernel)]

theorem c81r2Ok : Holds B 2 81 :=
  leaf (k:=32) (rs:=c81r2) good (by decide) (by decide +kernel)

def c81r7 : List Token := [
  paired .of729_220 0 (by decide) ⟨855484664261789116,9223372036854775808⟩
      .of81_64 0 (by decide) false 83 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨4310657189546187570794290,46475169741161613370589184⟩ false 71 (by decide +kernel),
  joint .b124416_42162Path 0 (by decide) ⟨2554463519731074117030706,27540841328095770886275072⟩ true 75 (by decide +kernel)]

theorem c81r7Ok : Holds B 7 81 :=
  leaf (k:=32) (rs:=c81r7) good (by decide) (by decide +kernel)

def c81r10 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨3392977372060597569883954,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨1130992457353532523295282,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨94249371446127710274610,726174527205650208915456⟩ true 65 (by decide +kernel),
  paired .of729_218 0 (by decide) ⟨42085231734274847,324259173170675712⟩
      .of729_606 0 (by decide) false 81 (by decide +kernel),
  paired .of729_218 1 (by decide) ⟨42085231734274847,324259173170675712⟩
      .of729_606 0 (by decide) false 76 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨5386909661987180581,41505174165846491136⟩
      .of729_606 6 (by decide) false 82 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨7182546215982907442,55340232221128654848⟩
      .of243_23 0 (by decide) true 83 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨176518255803995933526322,1360041547066457821544448⟩ true 77 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨16945752557183610756305458,130563988518379950868267008⟩ true 82 (by decide +kernel)]

theorem c81r10Ok : Holds B 10 81 :=
  leaf (k:=32) (rs:=c81r10) good (by decide) (by decide +kernel)

def c81r13 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨4361210075001464515104562,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨1453736691667154838368818,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨121144724305596236530738,726174527205650208915456⟩ true 65 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨6154789630930053308,36893488147419103232⟩
      .of81_64 0 (by decide) true 85 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨730280214998048316,4377498837804122112⟩
      .of81_64 0 (by decide) true 74 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨2308046111598769996,13835058055282163712⟩
      .of81_64 0 (by decide) false 81 (by decide +kernel),
  joint .b124416_106674Path 4 (by decide) ⟨43562911671284251137089842,261127977036759901736534016⟩ false 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨821565241872804321,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r13Ok : Holds B 13 81 :=
  leaf (k:=32) (rs:=c81r13) good (by decide) (by decide +kernel)

def c81r16 : List Token := [
  paired .of729_76 0 (by decide) ⟨15042430235743002956,73786976294838206464⟩
      .of81_64 0 (by decide) true 85 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨106468636456402572144316978,522255954073519803473068032⟩ true 84 (by decide +kernel),
  joint .b41472_40420Path 6 (by decide) ⟨8421835500945906653274418,41311261992143656329412608⟩ true 74 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨6654289778525160812463922,32640997129594987717066752⟩ true 80 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨892409801583386172,4377498837804122112⟩
      .of81_64 0 (by decide) true 74 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨3760607558935750796,18446744073709551616⟩
      .of81_28 0 (by decide) true 85 (by decide +kernel),
  joint .b41472_34660Path 0 (by decide) ⟨50531013005675440087056178,247867571952861937976475648⟩ true 75 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨6498329861840975783218,31875973759370105192448⟩ false 70 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨235037972433484364,1152921504606846976⟩
      .of81_64 0 (by decide) false 79 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨564728077564486420,2770135983297921024⟩
      .of81_28 0 (by decide) true 69 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨33687342003783618147780658,165245047968574625317650432⟩ true 76 (by decide +kernel)]

theorem c81r16Ok : Holds B 16 81 :=
  leaf (k:=32) (rs:=c81r16) good (by decide) (by decide +kernel)

def c81r20 : List Token := [
  joint .b41472_31204Path 4 (by decide) ⟨7846423366159194926203954,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨36326034102588865399090,143441881917165473366016⟩ true 69 (by decide +kernel),
  joint .b124416_8370Path 1 (by decide) ⟨88172702627676440590637362,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b4608_2738Path 1 (by decide) ⟨105926715443149132090159666,418276527670454520335302656⟩ false 71 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨9299464730262749622716722,36721121770794361181700096⟩ true 77 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1167889470890845793,4611686018427387904⟩
      .of81_73 0 (by decide) false 84 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨7846423366159195298859826,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨2066547717836166667847986,8160249282398746929266688⟩ true 78 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨20529307105503148,81064793292668928⟩
      .of27_13 18 (by decide) false 73 (by decide +kernel)]

theorem c81r20Ok : Holds B 20 81 :=
  leaf (k:=32) (rs:=c81r20) good (by decide) (by decide +kernel)

def c81r26 : List Token := [
  joint .b41472_31204Path 4 (by decide) ⟨10141493476833842500060210,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨46951358689045567129906,143441881917165473366016⟩ true 69 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨55646054742572523735346,170005193383307227693056⟩ true 74 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨3018991685252415692,9223372036854775808⟩
      .of81_64 0 (by decide) false 82 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨2264243763939311766,6917529027641081856⟩
      .of81_28 0 (by decide) false 83 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨16026063765860887482730546,48961495694392481575600128⟩ false 79 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨10141493476833842872716082,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨5342021255286962510402098,16320498564797493858533376⟩ true 79 (by decide +kernel),
  paired .of729_656 0 (by decide) ⟨26534106608663809,81064793292668928⟩
      .of27_13 18 (by decide) false 73 (by decide +kernel)]

theorem c81r26Ok : Holds B 26 81 :=
  leaf (k:=32) (rs:=c81r26) good (by decide) (by decide +kernel)

def c81r28 : List Token := [
  joint .b13824_12978Path 5 (by decide) ⟨61279962970579611156564274,174085318024506601157689344⟩ true 84 (by decide +kernel),
  direct ⟨31129325362,19327352832⟩ (fun t => .gate0 t) ⟨423228556253741,1202315964973056⟩ true 70,
  joint .b41472_17074Path 4 (by decide) ⟨45959972227934708904302386,130563988518379950868267008⟩ true 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨45959972227934707224711730,130563988518379950868267008⟩ false 82 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨103409937512853091096036402,293768974166354889453600768⟩ false 80 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨65439101082352346713018162,185900678964646453482356736⟩ true 73 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨38778726567319909163366194,110163365312383083545100288⟩ true 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1914998842830612803604274,5440166188265831286177792⟩ false 79 (by decide +kernel)]

theorem c81r28Ok : Holds B 28 81 :=
  leaf (k:=32) (rs:=c81r28) good (by decide) (by decide +kernel)

def c81r31 : List Token := [
  joint .b124416_49842Path 5 (by decide) ⟨72324311414376292454048050,185900678964646453482356736⟩ true 73 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨171435404834077137599817010,440653461249532334180401152⟩ false 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨33863783670928817303360050,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨33863783670928817344046386,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨135455134683715297692389938,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b124416_79026Path 15 (by decide) ⟨6349459438299152537818930,16320498564797493858533376⟩ false 79 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨33863783670928813577195314,87042659012253300578844672⟩ false 83 (by decide +kernel)]

theorem c81r31Ok : Holds B 31 81 :=
  leaf (k:=32) (rs:=c81r31) good (by decide) (by decide +kernel)

def c81r34 : List Token := [
  joint .b13824_12978Path 3 (by decide) ⟨83447068177277613222782770,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b13824_12978Path 2 (by decide) ⟨20861767044319403305695538,48961495694392481575600128⟩ false 79 (by decide +kernel),
  joint .b13824_12978Path 5 (by decide) ⟨18543792928283914049505586,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨250341204531832841059946290,587537948332709778907201536⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨2098335736232339937,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r34Ok : Holds B 34 81 :=
  leaf (k:=32) (rs:=c81r34) good (by decide) (by decide +kernel)

def c81r37 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨5038923505275854940932146,10880332376531662572355584⟩ true 80 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨300343245582333500,648518346341351424⟩
      .of243_206 11 (by decide) true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨272101869284896166204657458,587537948332709778907201536⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨2280731521140845025,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r37Ok : Holds B 37 81 :=
  leaf (k:=32) (rs:=c81r37) good (by decide) (by decide +kernel)

def c81r40 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨87070380455691701164216882,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨130605570683537551793735986,261127977036759901736534016⟩ false 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨2463127306049350113,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r40Ok : Holds B 40 81 :=
  leaf (k:=32) (rs:=c81r40) good (by decide) (by decide +kernel)

def c81r43 : List Token := [
  joint .b41472_28338Path 4 (by decide) ⟨23379496206742430896278322,43521329506126650289422336⟩ false 82 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨1763682060638570135,3283124128353091584⟩
      .of243_130 7 (by decide) false 74 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨348381641607618790,648518346341351424⟩
      .of243_206 11 (by decide) true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨315623198791022816494079794,587537948332709778907201536⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨2645523090957855201,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r43Ok : Holds B 43 81 :=
  leaf (k:=32) (rs:=c81r43) good (by decide) (by decide +kernel)

def c81r47 : List Token := [
  joint .b41472_31204Path 4 (by decide) ⟨18174238864195109008557106,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨84139994741644023187762,143441881917165473366016⟩ true 69 (by decide +kernel),
  joint .b124416_23730Path 0 (by decide) ⟨86159354615443480091871538,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨4786630811969082228511282,8160249282398746929266688⟩ true 78 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨6086515823324943804,10376293541461622784⟩
      .of81_64 0 (by decide) false 80 (by decide +kernel),
  joint .b124416_106674Path 4 (by decide) ⟨12764348831917552547602738,21760664753063325144711168⟩ true 81 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨2705118143699975094,4611686018427387904⟩
      .of81_73 0 (by decide) false 84 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨18174238864195109381212978,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨4786630811969082310936882,8160249282398746929266688⟩ true 78 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨47550904869726124,81064793292668928⟩
      .of27_13 18 (by decide) false 73 (by decide +kernel)]

theorem c81r47Ok : Holds B 47 81 :=
  leaf (k:=32) (rs:=c81r47) good (by decide) (by decide +kernel)

def c81r53 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨138167835580370857185496882,209138263835227260167651328⟩ true 70 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨21564374887105587221140018,32640997129594987717066752⟩ true 80 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨28752499849474120197378610,43521329506126650289422336⟩ true 82 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨36560694185224052412,55340232221128654848⟩
      .of81_64 0 (by decide) true 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨218339295731944113817389106,330490095937149250635300864⟩ false 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨142147978992151079719474,215162822875748210049024⟩ false 68 (by decide +kernel),
  joint .b124416_103090Path 20 (by decide) ⟨194079373983950274808662322,293768974166354889453600768⟩ false 80 (by decide +kernel)]

theorem c81r53Ok : Holds B 53 81 :=
  leaf (k:=32) (rs:=c81r53) good (by decide) (by decide +kernel)

def c81r56 : List Token := [
  paired .of729_76 0 (by decide) ⟨5429577995948843084,7782220156096217088⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨121457603769174487085126194,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨45546601413440432669870386,65281994259189975434133504⟩ true 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨68319902120160647638192690,97922991388784963151200256⟩ false 80 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨15182200471146810607178290,21760664753063325144711168⟩ false 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨4559803037621805926043442,6535570744850851880239104⟩ true 65 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨11386650353360107946102578,16320498564797493858533376⟩ true 79 (by decide +kernel),
  paired .of729_656 0 (by decide) ⟨14478874655863581297,20752587082923245568⟩
      .of81_28 0 (by decide) false 81 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨45546601413440431914895666,65281994259189975434133504⟩ false 81 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨1608763850651509034,2305843009213693952⟩
      .of729_491 12 (by decide) true 83 (by decide +kernel)]

theorem c81r56Ok : Holds B 56 81 :=
  leaf (k:=32) (rs:=c81r56) good (by decide) (by decide +kernel)

def c81r61 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨19852933322055335638634290,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨6617644440685111879545394,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨551470370057092656628786,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨264407222109275716508750386,348170636049013202315378688⟩ true 85 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨18489484975165999,24346898290704384⟩
      .of729_86 0 (by decide) false 57 (by decide +kernel),
  paired .of729_87 0 (by decide) ⟨1477490489050424009,1945555039024054272⟩
      .of81_73 0 (by decide) true 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨16525451381829732339535666,21760664753063325144711168⟩ false 81 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨99152708290978396253598514,130563988518379950868267008⟩ false 82 (by decide +kernel),
  joint .b4608_1202Path 3 (by decide) ⟨49576354145489198126799154,65281994259189975434133504⟩ false 81 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨15686268303846191594807602,20655630996071828164706304⟩ true 73 (by decide +kernel),
  joint .b124416_103090Path 0 (by decide) ⟨99152708290978396187565874,130563988518379950868267008⟩ true 82 (by decide +kernel)]

theorem c81r61Ok : Holds B 61 81 :=
  leaf (k:=32) (rs:=c81r61) good (by decide) (by decide +kernel)

def c81r64 : List Token := [
  joint .b13824_11442Path 12 (by decide) ⟨2166425241029935599027250,2720083094132915643088896⟩ false 78 (by decide +kernel),
  direct ⟨31129325362,19327352832⟩ (fun t => .gate0 t) ⟨957591207352877,1202315964973056⟩ true 70,
  joint .b41472_12772Path 0 (by decide) ⟨138651215425915878837621298,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨467947852062466092507057970,587537948332709778907201536⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨3922293585317390817,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r64Ok : Holds B 64 81 :=
  leaf (k:=32) (rs:=c81r64) good (by decide) (by decide +kernel)

def c81r67 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨21789398727937069529075506,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨7263132909312356509692466,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨605261075776029709141042,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨6456118141610983558317106,7745861623526935561764864⟩ false 70 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨77473417699331802699805234,92950339482323226741178368⟩ true 72 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨1368229790075298637,1641562064176545792⟩
      .of729_14 10 (by decide) false 71 (by decide +kernel),
  paired .of729_220 3 (by decide) ⟨120118939046391100,144115188075855872⟩
      .of81_64 0 (by decide) true 83 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨120118939046391100,144115188075855872⟩
      .of81_64 0 (by decide) true 77 (by decide +kernel),
  joint .b124416_106674Path 4 (by decide) ⟨217648229695790852294779186,261127977036759901736534016⟩ false 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨4104689370225895905,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r67Ok : Holds B 67 81 :=
  leaf (k:=32) (rs:=c81r67) good (by decide) (by decide +kernel)

def c81r70 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨303092848336943847347884594,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨303092848336943847388570930,348170636049013202315378688⟩ false 85 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨1905371180059733772,2188749418902061056⟩
      .of81_73 0 (by decide) true 75 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨564554423721402598,648518346341351424⟩
      .of243_206 11 (by decide) true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨511469181568592742796480306,587537948332709778907201536⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨4287085155134400993,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c81r70Ok : Holds B 70 81 :=
  leaf (k:=32) (rs:=c81r70) good (by decide) (by decide +kernel)

def c81r74 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨20017903749605327539261234,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨90080566873223972782903858,97922991388784963151200256⟩ true 80 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨4242346816509104396,4611686018427387904⟩
      .of81_73 0 (by decide) false 84 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨28502054362231023463566130,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨7506713906101997954025778,8160249282398746929266688⟩ true 78 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨74572502633949100,81064793292668928⟩
      .of27_13 18 (by decide) false 73 (by decide +kernel)]

theorem c81r74Ok : Holds B 74 81 :=
  leaf (k:=32) (rs:=c81r74) good (by decide) (by decide +kernel)

def c81r80 : List Token := [
  joint .b41472_31204Path 4 (by decide) ⟨30797124472905670664766514,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨142579279967155882707250,143441881917165473366016⟩ true 69 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨7699281118226417660822578,7745861623526935561764864⟩ false 70 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨92391373418717011929870898,92950339482323226741178368⟩ true 72 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨7735421005162537028,7782220156096217088⟩
      .of81_28 0 (by decide) false 78 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨253474275497166012565810,255007790074960841539584⟩ false 73 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨346076877478797329145041458,348170636049013202315378688⟩ true 85 (by decide +kernel)]

theorem c81r80Ok : Holds B 80 81 :=
  leaf (k:=32) (rs:=c81r80) good (by decide) (by decide +kernel)

def c243r4 : List Token := [
  joint .b41472_23218Path 9 (by decide) ⟨808260666696286086313522,43521329506126650289422336⟩ true 82 (by decide +kernel),
  direct ⟨31129325362,19327352832⟩ (fun t => .gate0 t) ⟨66986788854317,3606947894919168⟩ true 70,
  joint .b4608_1202Path 14 (by decide) ⟨340984968762495710635570,18360560885397180590850048⟩ true 76 (by decide +kernel),
  joint .b4608_1202Path 1 (by decide) ⟨7274346000266575160231986,391691965555139852604801024⟩ true 82 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨454646625016660947514162,24480747847196240787800064⟩ true 78 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨32734557001199589612834610,1762613844998129336721604608⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨274377887147289057,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c243r4Ok : Holds B 4 243 :=
  leaf (k:=32) (rs:=c243r4) good (by decide) (by decide +kernel)

def c243r25 : List Token := [
  joint .b41472_18610Path 0 (by decide) ⟨1626496965286900192921906,15491723247053871123529728⟩ false 71 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨6536526513016413452,62257761248769736704⟩
      .of243_130 8 (by decide) false 80 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨2891550160510044786118450,27540841328095770886275072⟩ true 75 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨15493988771594461516,147573952589676412928⟩
      .of81_64 0 (by decide) true 86 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨18277452866433862564236082,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨9138726433216931282117938,87042659012253300578844672⟩ true 83 (by decide +kernel)]

theorem c243r25Ok : Holds B 25 243 :=
  leaf (k:=32) (rs:=c243r25) good (by decide) (by decide +kernel)

def c243r29 : List Token := [
  joint .b41472_23218Path 8 (by decide) ⟨45156114128684665147933234,371801357929292906964713472⟩ false 74 (by decide +kernel),
  joint .b41472_23218Path 9 (by decide) ⟨11892968330188553783817778,97922991388784963151200256⟩ false 80 (by decide +kernel),
  joint .b124416_103090Path 5 (by decide) ⟨190287493283016861614862130,1566767862220559410419204096⟩ false 84 (by decide +kernel),
  joint .b124416_103090Path 20 (by decide) ⟨3344897342865530770573618,27540841328095770886275072⟩ true 75 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨13379589371462123087350066,110163365312383083545100288⟩ true 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨35678904990565659921125938,293768974166354889453600768⟩ false 80 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨2642881851153011832558130,21760664753063325144711168⟩ false 81 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨160555072457545468946977330,1321960383748597002541203456⟩ false 79 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨60208152171579550867801906,495735143905723875952951296⟩ true 76 (by decide +kernel)]

theorem c243r29Ok : Holds B 29 243 :=
  leaf (k:=32) (rs:=c243r29) good (by decide) (by decide +kernel)

def c243r55 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨38837370544297464694834,170005193383307227693056⟩ true 74 (by decide +kernel),
  joint .b41472_17074Path 4 (by decide) ⟨89481301734061359193724722,391691965555139852604801024⟩ true 82 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨11072035989456648180274,48466299163780426235904⟩ false 50 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨238616804624163634171496242,1044511908147039606946136064⟩ false 85 (by decide +kernel)]

theorem c243r55Ok : Holds B 55 243 :=
  leaf (k:=32) (rs:=c243r55) good (by decide) (by decide +kernel)

def c243r79 : List Token := [
  paired .of729_76 0 (by decide) ⟨48288200458189219924,147573952589676412928⟩
      .of81_28 0 (by decide) true 86 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨113926158188203993822540594,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨28481539547050998262532146,87042659012253300578844672⟩ true 83 (by decide +kernel)]

theorem c243r79Ok : Holds B 79 243 :=
  leaf (k:=32) (rs:=c243r79) good (by decide) (by decide +kernel)

def c243r82 : List Token := [
  joint .b13824_12978Path 1 (by decide) ⟨504994365490088849921913394,1487205431717171627858853888⟩ true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨472898244409557368280698674,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨293613873676432524,864691128455135232⟩
      .of81_28 0 (by decide) true 79 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨29556140275597337894955826,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨44334210413396006842433842,130563988518379950868267008⟩ true 82 (by decide +kernel),
  joint .b41472_26596Path 0 (by decide) ⟨11083552603349000528212786,32640997129594987717066752⟩ false 80 (by decide +kernel),
  joint .b4608_1202Path 3 (by decide) ⟨5541776301674500264106290,16320498564797493858533376⟩ false 79 (by decide +kernel)]

theorem c243r82Ok : Holds B 82 243 :=
  leaf (k:=32) (rs:=c243r82) good (by decide) (by decide +kernel)

def c243r85 : List Token := [
  joint .b41472_9394Path 6 (by decide) ⟨7657685251035918091393330,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b41472_9394Path 5 (by decide) ⟨206757501777969788467620658,587537948332709778907201536⟩ true 81 (by decide +kernel),
  joint .b41472_9394Path 4 (by decide) ⟨5451613816411312781861170,15491723247053871123529728⟩ true 71 (by decide +kernel),
  joint .b41472_9394Path 1 (by decide) ⟨45946111506215508548361010,130563988518379950868267008⟩ true 82 (by decide +kernel),
  joint .b13824_4274Path 8 (by decide) ⟨68919167259323262820954162,195845982777569926302400512⟩ true 81 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨17055529713380157592114,48466299163780426235904⟩ false 50 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨122522964016574693181788722,348170636049013202315378688⟩ false 85 (by decide +kernel)]

theorem c243r85Ok : Holds B 85 243 :=
  leaf (k:=32) (rs:=c243r85) good (by decide) (by decide +kernel)

def c243r106 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨34376423866168339816943410,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨11458807955389446605648434,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨954900662949120550470706,2178523581616950626746368⟩ true 65 (by decide +kernel),
  joint .b124416_23730Path 0 (by decide) ⟨38152946103968031898913074,87042659012253300578844672⟩ true 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨2021415821921456225,4611686018427387904⟩
      .of81_73 0 (by decide) true 84 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨686753029871424578115587890,1566767862220559410419204096⟩ false 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨14307354788988012036491314,32640997129594987717066752⟩ true 80 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨305223568831744256837421874,696341272098026404630757376⟩ false 86 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨4042831643842912346,9223372036854775808⟩
      .of243_27 0 (by decide) false 85 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨610447137663488494750912306,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨457835353247616371097995314,1044511908147039606946136064⟩ true 85 (by decide +kernel)]

theorem c243r106Ok : Holds B 106 243 :=
  leaf (k:=32) (rs:=c243r106) good (by decide) (by decide +kernel)

def c243r110 : List Token := [
  paired .of729_76 0 (by decide) ⟨10617724766679654476,23346660468288651264⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨158342988301452591961510450,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b124416_103090Path 5 (by decide) ⟨712543447356536665087930162,1566767862220559410419204096⟩ false 84 (by decide +kernel),
  joint .b124416_103090Path 20 (by decide) ⟨12525177785564121065998642,27540841328095770886275072⟩ true 75 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨50100711142256484269050162,110163365312383083545100288⟩ true 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨133601896379350623072326194,293768974166354889453600768⟩ false 80 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨160503303615402729435973426,352920820221946001532911616⟩ false 66 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨22570777070916008824408114,49629490343711156465565696⟩ false 60 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨633371953205810362399838002,1392682544196052809261514752⟩ true 87 (by decide +kernel)]

theorem c243r110Ok : Holds B 110 243 :=
  leaf (k:=32) (rs:=c243r110) good (by decide) (by decide +kernel)

def c243r133 : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨46703469395395571442994,85002596691653613846528⟩ true 73 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨968443141382922570835414834,1762613844998129336721604608⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨8117396638213007841,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c243r133Ok : Holds B 133 243 :=
  leaf (k:=32) (rs:=c243r133) good (by decide) (by decide +kernel)

def c243r136 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨44058750895577009269149490,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨14686250298525669756383794,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1223854191543805813031986,2178523581616950626746368⟩ true 65 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨27505661281555163813906482,48961495694392481575600128⟩ true 79 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨20726078198509810680,36893488147419103232⟩
      .of243_22 0 (by decide) false 85 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨586787440673176827612194098,1044511908147039606946136064⟩ false 85 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨17405926279734127082902066,30983446494107742247059456⟩ false 72 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨586787440673176827420920626,1044511908147039606946136064⟩ true 85 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨33199169692486051717,59096234310355648512⟩
      .of729_86 0 (by decide) false 73 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨3886139662220589500,6917529027641081856⟩
      .of81_64 0 (by decide) true 81 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨1528092293419731357623602,2720083094132915643088896⟩ true 78 (by decide +kernel)]

theorem c243r136Ok : Holds B 136 243 :=
  leaf (k:=32) (rs:=c243r136) good (by decide) (by decide +kernel)

def c243r139 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨799576865887643826779886130,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨399788432943821912367993394,696341272098026404630757376⟩ false 86 (by decide +kernel),
  joint .b41472_40420Path 6 (by decide) ⟨720431737576286013904199986,1254829583011363561005907968⟩ true 71 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨569230014875090183825540914,991470287811447751905902592⟩ true 77 (by decide +kernel)]

theorem c243r139Ok : Holds B 139 243 :=
  leaf (k:=32) (rs:=c243r139) good (by decide) (by decide +kernel)

def c243r160 : List Token := [
  joint .b124416_23730Path 0 (by decide) ⟨229983036871208394615998770,348170636049013202315378688⟩ true 85 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨1285130364100681958,1945555039024054272⟩
      .of243_206 11 (by decide) true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1164289124160492497137815346,1762613844998129336721604608⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨9758958702389553633,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c243r160Ok : Holds B 160 243 :=
  leaf (k:=32) (rs:=c243r160) good (by decide) (by decide +kernel)

def c243r163 : List Token := [
  joint .b41472_18610Path 0 (by decide) ⟨10424265722873049226037554,15491723247053871123529728⟩ false 71 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨175711079839045307116651570,261127977036759901736534016⟩ false 83 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨750547132046859544239575602,1115404073787878720894140416⟩ false 74 (by decide +kernel),
  joint .b124416_75954Path 1 (by decide) ⟨58570359946348435711586866,87042659012253300578844672⟩ false 83 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨581844249828144268,864691128455135232⟩
      .of81_28 0 (by decide) true 79 (by decide +kernel),
  joint .b41472_17074Path 4 (by decide) ⟨263566619758567960351414066,391691965555139852604801024⟩ false 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨58570359946348435549753906,87042659012253300578844672⟩ false 83 (by decide +kernel),
  joint .b41472_100Path 5 (by decide) ⟨937125759141574962937219378,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨395349929637851939633664562,587537948332709778907201536⟩ true 81 (by decide +kernel)]

theorem c243r163Ok : Holds B 163 243 :=
  leaf (k:=32) (rs:=c243r163) good (by decide) (by decide +kernel)

def c243r166 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨238579842699579091436999218,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨477159685399158175949785138,696341272098026404630757376⟩ true 86 (by decide +kernel)]

theorem c243r166Ok : Holds B 166 243 :=
  leaf (k:=32) (rs:=c243r166) good (by decide) (by decide +kernel)

def c243r191 : List Token := [
  paired .of729_76 0 (by decide) ⟨18399944922775871564,23346660468288651264⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨2143748960816070255577138,2720083094132915643088896⟩ false 78 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨274399866984456992934629938,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨86821832913050845450750258,110163365312383083545100288⟩ true 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨463049775536271172075033138,587537948332709778907201536⟩ false 81 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨14470305485508474126338098,18360560885397180590850048⟩ true 76 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨1172094744326186404238943538,1487205431717171627858853888⟩ false 76 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨232611649394104843852,295147905179352825856⟩
      .of81_64 0 (by decide) true 87 (by decide +kernel)]

theorem c243r191Ok : Holds B 191 243 :=
  leaf (k:=32) (rs:=c243r191) good (by decide) (by decide +kernel)

def c243r214 : List Token := [
  joint .b124416_6322Path 4 (by decide) ⟨64832545404818014668030514,73442243541588722363400192⟩ false 78 (by decide +kernel),
  joint .b124416_6322Path 19 (by decide) ⟨3039025565850844437563698,3442605166011971360784384⟩ true 72 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨20513422569493199948186674,23237584870580806685294592⟩ false 70 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨246161070833918399378240050,278851018446969680223535104⟩ true 72 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨76838572331636165498209330,87042659012253300578844672⟩ true 83 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨12213162157000885944,13835058055282163712⟩
      .of243_27 0 (by decide) false 82 (by decide +kernel)]

theorem c243r214Ok : Holds B 214 243 :=
  leaf (k:=32) (rs:=c243r214) good (by decide) (by decide +kernel)

def c243r217 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨70201033874980416790105906,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨23400344624993472263369266,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1950028718749456021947442,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨257999277976428476,288230376151711744⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel),
  joint .b124416_31410Path 10 (by decide) ⟨525913918156231892736150322,587537948332709778907201536⟩ true 81 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨8255976895245711286,9223372036854775808⟩
      .of81_73 0 (by decide) true 85 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨290249187723482038,324259173170675712⟩
      .of81_73 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨665609802666480993198919474,743602715858585813929426944⟩ true 75 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨103316239184774612,115422332637413376⟩
      .of243_184 13 (by decide) true 64 (by decide +kernel)]

theorem c243r217Ok : Holds B 217 243 :=
  leaf (k:=32) (rs:=c243r217) good (by decide) (by decide +kernel)

def c243r220 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨631902190309830716217755698,696341272098026404630757376⟩ true 86 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨127117031353454510404,140079962809731907584⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

theorem c243r220Ok : Holds B 220 243 :=
  leaf (k:=32) (rs:=c243r220) good (by decide) (by decide +kernel)

def c243r241 : List Token := [
  joint .b124416_106674Path 4 (by decide) ⟨1384159662216851181551165746,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨8110310520801862391942962,8160249282398746929266688⟩ false 78 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨9789096596612794007,9849372385059274752⟩
      .of243_130 7 (by decide) false 74 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨1933648710442033382,1945555039024054272⟩
      .of243_206 11 (by decide) true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1751827072493202276045016882,1762613844998129336721604608⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨14683644894919191009,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c243r241Ok : Holds B 241 243 :=
  leaf (k:=32) (rs:=c243r241) good (by decide) (by decide +kernel)

def c729r1 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨1445121612923293687124530,696341272098026404630757376⟩ false 86 (by decide +kernel),
  joint .b41472_17074Path 4 (by decide) ⟨2438642721808058614880050,1175075896665419557814403072⟩ true 82 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨270960302423117464325938,130563988518379950868267008⟩ true 82 (by decide +kernel)]

theorem c729r1Ok : Holds B 1 729 :=
  leaf (k:=32) (rs:=c729r1) good (by decide) (by decide +kernel)

def c729r52 : List Token := [
  joint .b124416_42162Path 0 (by decide) ⟨293908327970843202573106,4080124641199373464633344⟩ true 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨380905193050212791928213298,5287841534994388010164813824⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨3192710445683370465,44322175732766736384⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c729r52Ok : Holds B 52 729 :=
  leaf (k:=32) (rs:=c729r52) good (by decide) (by decide +kernel)

def c729r58 : List Token := [
  paired .of729_220 0 (by decide) ⟨1665698245940736068,20752587082923245568⟩
      .of81_28 0 (by decide) true 81 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨3331396491881472140,41505174165846491136⟩
      .of81_73 0 (by decide) true 84 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨94317005012519876360442418,1175075896665419557814403072⟩ true 82 (by decide +kernel),
  joint .b124416_23730Path 0 (by decide) ⟨159159945958627291290192178,1982940575622895503811805184⟩ false 78 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨111783117051875408975366194,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨7859750417709990431295538,97922991388784963151200256⟩ true 80 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1405432895012495969,17509995351216488448⟩
      .of81_73 0 (by decide) false 78 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨62878003341679913561360434,783383931110279705209602048⟩ true 83 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨119369959468970460905080882,1487205431717171627858853888⟩ true 76 (by decide +kernel)]

theorem c729r58Ok : Holds B 58 729 :=
  leaf (k:=32) (rs:=c729r58) good (by decide) (by decide +kernel)

def c729r187 : List Token := [
  joint .b41472_17586Path 7 (by decide) ⟨430355248679621313975623986,1673106110681818081341210624⟩ true 73 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨44778110516479421376664114,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1209008983944944381588655922,4700303586661678231257612288⟩ false 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨25187687165519674608846898,97922991388784963151200256⟩ true 80 (by decide +kernel),
  joint .b41472_31204Path 14 (by decide) ⟨3984770821107604772316466,15491723247053871123529728⟩ false 71 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨9224006530341677713714,35860470479291368341504⟩ true 67 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨593107415788431269,2305843009213693952⟩
      .of243_116 6 (by decide) false 80 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨10675933484191756642,41505174165846491136⟩
      .of243_27 0 (by decide) false 82 (by decide +kernel)]

theorem c729r187Ok : Holds B 187 729 :=
  leaf (k:=32) (rs:=c729r187) good (by decide) (by decide +kernel)

def c729r295 : List Token := [
  joint .b124416_6322Path 4 (by decide) ⟨89313293252014255455830578,220326730624766167090200576⟩ false 78 (by decide +kernel),
  joint .b124416_6322Path 19 (by decide) ⟨4186560621188168224491826,10327815498035914082353152⟩ true 72 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨7477710300190343914,18446744073709551616⟩
      .of729_491 12 (by decide) false 86 (by decide +kernel),
  paired .of19683_6061 0 (by decide) ⟨3080721711809375,7599824371187712⟩
      .of729_459 12 (by decide) false 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨564548224012732084436324146,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨17228644531638552119602,42501298345826806923264⟩ false 72 (by decide +kernel)]

theorem c729r295Ok : Holds B 295 729 :=
  leaf (k:=32) (rs:=c729r295) good (by decide) (by decide +kernel)

def c729r301 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨97311549557324691256282930,235280546814630667688607744⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨32437183185774897085428274,78426848938210222562869248⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨2703098598814574757119026,6535570744850851880239104⟩ true 65 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨357634469732575746,864691128455135232⟩
      .of243_38 8 (by decide) true 80 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨1152021263567786024878510642,2785365088392105618523029504⟩ false 88 (by decide +kernel)]

theorem c729r301Ok : Holds B 301 729 :=
  leaf (k:=32) (rs:=c729r301) good (by decide) (by decide +kernel)

def c729r430 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨925258948721834596208775730,1566767862220559410419204096⟩ true 84 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨822452398863852974415581746,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨348600768561406866477,590295810358705651712⟩
      .of243_157 1 (by decide) true 88 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨988057285573560674827407922,1673106110681818081341210624⟩ true 73 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1850517897443669192547225394,3133535724441118820838408192⟩ false 85 (by decide +kernel),
  paired .of19683_6061 0 (by decide) ⟨4488096595362655,7599824371187712⟩
      .of729_459 12 (by decide) true 81 (by decide +kernel),
  joint .b124416_113842Path 2 (by decide) ⟨1644904797727705950046062898,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨24510991539473920354,41505174165846491136⟩
      .of243_27 0 (by decide) false 82 (by decide +kernel)]

theorem c729r430Ok : Holds B 430 729 :=
  leaf (k:=32) (rs:=c729r430) good (by decide) (by decide +kernel)

def c729r538 : List Token := [
  paired .of729_76 15 (by decide) ⟨45989859346065656268,62257761248769736704⟩
      .of81_64 0 (by decide) false 82 (by decide +kernel),
  joint .b124416_8370Path 1 (by decide) ⟨1464799831142426800730233138,1982940575622895503811805184⟩ false 78 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨1028775738744749687263814962,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨2604088588697647645885452082,3525227689996258673443209216⟩ false 82 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1703328123928357637,2305843009213693952⟩
      .of243_27 0 (by decide) false 83 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨3906132883046471465371422514,5287841534994388010164813824⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨32740827600861194721,44322175732766736384⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c729r538Ok : Holds B 538 729 :=
  leaf (k:=32) (rs:=c729r538) good (by decide) (by decide +kernel)

def c729r544 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨175738398495534913819152178,235280546814630667688607744⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨58579466165178304606384690,78426848938210222562869248⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨4881622180431525383865394,6535570744850851880239104⟩ true 65 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨1040238146515910615920428850,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b124416_75954Path 1 (by decide) ⟨1481120329707224294937981490,1982940575622895503811805184⟩ true 78 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨13778450045531466465,18446744073709551616⟩
      .of81_73 0 (by decide) true 86 (by decide +kernel),
  joint .b124416_6322Path 19 (by decide) ⟨3510803744491198332454193458,4700303586661678231257612288⟩ true 84 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨15500756301222899809,20752587082923245568⟩
      .of81_73 0 (by decide) true 83 (by decide +kernel)]

theorem c729r544Ok : Holds B 544 729 :=
  leaf (k:=32) (rs:=c729r544) good (by decide) (by decide +kernel)

def c729r673 : List Token := [
  joint .b41472_19684Path 0 (by decide) ⟨1286679913595870577257760562,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨4342544708386063202427064114,4700303586661678231257612288⟩ false 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨90469681424709650042980402,97922991388784963151200256⟩ true 80 (by decide +kernel),
  joint .b41472_31204Path 14 (by decide) ⟨14312586319143518854669618,15491723247053871123529728⟩ false 71 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨33130986849869256608050,35860470479291368341504⟩ true 67 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨1256523353120967570639154,1360041547066457821544448⟩ false 77 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨4342544708386063956336796978,4700303586661678231257612288⟩ false 84 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨38346049594756084066,41505174165846491136⟩
      .of243_27 0 (by decide) false 82 (by decide +kernel)]

theorem c729r673Ok : Holds B 673 729 :=
  leaf (k:=32) (rs:=c729r673) good (by decide) (by decide +kernel)

def c2187r244 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨631321025611585754617859890,5646733123551136024526585856⟩ true 70 (by decide +kernel),
  joint .b124416_46258Path 0 (by decide) ⟨1051014955405194432112642354,9400607173323356462515224576⟩ true 85 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨43792289808549767753748274,391691965555139852604801024⟩ true 82 (by decide +kernel)]

theorem c2187r244Ok : Holds B 244 2187 :=
  leaf (k:=32) (rs:=c2187r244) good (by decide) (by decide +kernel)

def c2187r487 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨620896848459921196345184050,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨19760066171611072151,88644351465533472768⟩
      .of243_130 7 (by decide) false 74 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨3903222947478730300,17509995351216488448⟩
      .of243_206 11 (by decide) true 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨3536201582244394937911332658,15863524604983164030494441472⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨29640099257416608225,132966527198300209152⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c2187r487Ok : Holds B 487 2187 :=
  leaf (k:=32) (rs:=c2187r487) good (by decide) (by decide +kernel)

def c2187r973 : List Token := [
  joint .b13824_12978Path 1 (by decide) ⟨5958080948453051485404377650,13384848885454544650729684992⟩ true 76 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨5296071954180490209179297074,11897643453737373022870831104⟩ false 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨4959467472410445335344484914,11141460353568422474092118016⟩ true 90 (by decide +kernel),
  paired .of729_222 0 (by decide) ⟨54127312677269713,121597189939003392⟩
      .of243_77 14 (by decide) false 84 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨98535765656042999892,221360928884514619392⟩
      .of81_28 0 (by decide) true 85 (by decide +kernel)]

theorem c2187r973Ok : Holds B 973 2187 :=
  leaf (k:=32) (rs:=c2187r973) good (by decide) (by decide +kernel)

def c2187r1702 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨27134628238553558252914738,34856377305871210027941888⟩ false 69 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨12349270807235041622727315250,15863524604983164030494441472⟩ false 81 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨457380400267964504545518898,587537948332709778907201536⟩ true 81 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨57440913983627068732,73786976294838206464⟩
      .of81_64 0 (by decide) true 86 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨304920266845309669490282290,391691965555139852604801024⟩ true 82 (by decide +kernel)]

theorem c2187r1702Ok : Holds B 1702 2187 :=
  leaf (k:=32) (rs:=c2187r1702) good (by decide) (by decide +kernel)

def c2187r1945 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨1175990387686097579748347698,1321960383748597002541203456⟩ true 79 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨262557867621103033315,295147905179352825856⟩
      .of729_328 0 (by decide) false 87 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨14111884652233170958240960306,15863524604983164030494441472⟩ false 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨118284450722950080993,132966527198300209152⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

theorem c2187r1945Ok : Holds B 1945 2187 :=
  leaf (k:=32) (rs:=c2187r1945) good (by decide) (by decide +kernel)

def c6561r1216 : List Token := [
  paired .of729_76 0 (by decide) ⟨4869944032275446558,26264993026824732672⟩
      .of2187_2109 0 (by decide) false 74 (by decide +kernel),
  joint .b124416_23730Path 0 (by decide) ⟨3309016168964543605987133746,17846465180606059534306246656⟩ false 78 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨2065802503898608536842765362,11141460353568422474092118016⟩ true 90 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨218900310081758344476,1180591620717411303424⟩
      .of81_28 0 (by decide) true 90 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨1307265646998338216541685810,7050455379992517346886418432⟩ false 83 (by decide +kernel)]

theorem c6561r1216Ok : Holds B 1216 6561 :=
  leaf (k:=32) (rs:=c6561r1216) good (by decide) (by decide +kernel)

def c6561r3403 : List Token := [
  paired .of729_76 0 (by decide) ⟨13624941707883690782,26264993026824732672⟩
      .of2187_2109 0 (by decide) false 74 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨1837292550962686335696,3541774862152233910272⟩
      .of27_13 23 (by decide) false 89 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨685765770061720749441419314,1321960383748597002541203456⟩ false 79 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨11559245243509498724504176690,22282920707136844948184236032⟩ true 91 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨2066954119833022127180,3984496719921263149056⟩
      .of81_64 0 (by decide) false 86 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨17338867865264248080242086450,33424381060705267422276354048⟩ true 90 (by decide +kernel)]

theorem c6561r3403Ok : Holds B 3403 6561 :=
  leaf (k:=32) (rs:=c6561r3403) good (by decide) (by decide +kernel)

def c6561r5590 : List Token := [
  joint .b13824_12978Path 1 (by decide) ⟨34214984151079312414722601522,40154546656363633952189054976⟩ true 76 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨4023845562240130185501,4722366482869645213696⟩
      .of243_157 1 (by decide) true 92 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨19893279451992831116,23346660468288651264⟩
      .of81_28 0 (by decide) true 79 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1001261538943336074121039666,1175075896665419557814403072⟩ true 82 (by decide +kernel)]

theorem c6561r5590Ok : Holds B 5590 6561 :=
  leaf (k:=32) (rs:=c6561r5590) good (by decide) (by decide +kernel)

theorem node729r244 : Holds B 244 729 :=
  split (r:=244) (m:=729) c2187r244Ok c2187r973Ok c2187r1702Ok

theorem node2187r1216 : Holds B 1216 2187 :=
  split (r:=1216) (m:=2187) c6561r1216Ok c6561r3403Ok c6561r5590Ok

theorem node729r487 : Holds B 487 729 :=
  split (r:=487) (m:=729) c2187r487Ok node2187r1216 c2187r1945Ok

theorem node243r1 : Holds B 1 243 :=
  split (r:=1) (m:=243) c729r1Ok node729r244 node729r487

theorem node81r1 : Holds B 1 81 :=
  split (r:=1) (m:=81) node243r1 c243r82Ok c243r163Ok

theorem node81r55 : Holds B 55 81 :=
  split (r:=55) (m:=81) c243r55Ok c243r136Ok c243r217Ok

theorem node27r1 : Holds B 1 27 :=
  split (r:=1) (m:=27) node81r1 c81r28Ok node81r55

theorem node27r10 : Holds B 10 27 :=
  split (r:=10) (m:=27) c81r10Ok c81r37Ok c81r64Ok

theorem node9r1 : Holds B 1 9 :=
  split (r:=1) (m:=9) node27r1 node27r10 c27r19Ok

theorem node81r4 : Holds B 4 81 :=
  split (r:=4) (m:=81) c243r4Ok c243r85Ok c243r166Ok

theorem node243r58 : Holds B 58 243 :=
  split (r:=58) (m:=243) c729r58Ok c729r301Ok c729r544Ok

theorem node81r58 : Holds B 58 81 :=
  split (r:=58) (m:=81) node243r58 c243r139Ok c243r220Ok

theorem node27r4 : Holds B 4 27 :=
  split (r:=4) (m:=27) node81r4 c81r31Ok node81r58

theorem node27r13 : Holds B 13 27 :=
  split (r:=13) (m:=27) c81r13Ok c81r40Ok c81r67Ok

theorem node9r4 : Holds B 4 9 :=
  split (r:=4) (m:=9) node27r4 node27r13 c27r22Ok

theorem node27r7 : Holds B 7 27 :=
  split (r:=7) (m:=27) c81r7Ok c81r34Ok c81r61Ok

theorem node27r16 : Holds B 16 27 :=
  split (r:=16) (m:=27) c81r16Ok c81r43Ok c81r70Ok

theorem node243r187 : Holds B 187 243 :=
  split (r:=187) (m:=243) c729r187Ok c729r430Ok c729r673Ok

theorem node81r25 : Holds B 25 81 :=
  split (r:=25) (m:=81) c243r25Ok c243r106Ok node243r187

theorem node243r52 : Holds B 52 243 :=
  split (r:=52) (m:=243) c729r52Ok c729r295Ok c729r538Ok

theorem node81r52 : Holds B 52 81 :=
  split (r:=52) (m:=81) node243r52 c243r133Ok c243r214Ok

theorem node81r79 : Holds B 79 81 :=
  split (r:=79) (m:=81) c243r79Ok c243r160Ok c243r241Ok

theorem node27r25 : Holds B 25 27 :=
  split (r:=25) (m:=27) node81r25 node81r52 node81r79

theorem node9r7 : Holds B 7 9 :=
  split (r:=7) (m:=9) node27r7 node27r16 node27r25

theorem node3r1 : Holds B 1 3 :=
  split (r:=1) (m:=3) node9r1 node9r4 node9r7

theorem node81r29 : Holds B 29 81 :=
  split (r:=29) (m:=81) c243r29Ok c243r110Ok c243r191Ok

theorem node27r2 : Holds B 2 27 :=
  split (r:=2) (m:=27) c81r2Ok node81r29 c81r56Ok

theorem node27r20 : Holds B 20 27 :=
  split (r:=20) (m:=27) c81r20Ok c81r47Ok c81r74Ok

theorem node9r2 : Holds B 2 9 :=
  split (r:=2) (m:=9) node27r2 c27r11Ok node27r20

theorem node27r26 : Holds B 26 27 :=
  split (r:=26) (m:=27) c81r26Ok c81r53Ok c81r80Ok

theorem node9r8 : Holds B 8 9 :=
  split (r:=8) (m:=9) c27r8Ok c27r17Ok node27r26

theorem node3r2 : Holds B 2 3 :=
  split (r:=2) (m:=3) node9r2 c9r5Ok node9r8

theorem complete : Holds B 0 1 :=
  split (r:=0) (m:=1) original node3r1 node3r2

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

#print axioms good
#print axioms original
#print axioms c9r5Ok
#print axioms c27r8Ok
#print axioms c27r11Ok
#print axioms c27r17Ok
#print axioms c27r19Ok
#print axioms c27r22Ok
#print axioms c81r2Ok
#print axioms c81r7Ok
#print axioms c81r10Ok
#print axioms c81r13Ok
#print axioms c81r16Ok
#print axioms c81r20Ok
#print axioms c81r26Ok
#print axioms c81r28Ok
#print axioms c81r31Ok
#print axioms c81r34Ok
#print axioms c81r37Ok
#print axioms c81r40Ok
#print axioms c81r43Ok
#print axioms c81r47Ok
#print axioms c81r53Ok
#print axioms c81r56Ok
#print axioms c81r61Ok
#print axioms c81r64Ok
#print axioms c81r67Ok
#print axioms c81r70Ok
#print axioms c81r74Ok
#print axioms c81r80Ok
#print axioms c243r4Ok
#print axioms c243r25Ok
#print axioms c243r29Ok
#print axioms c243r55Ok
#print axioms c243r79Ok
#print axioms c243r82Ok
#print axioms c243r85Ok
#print axioms c243r106Ok
#print axioms c243r110Ok
#print axioms c243r133Ok
#print axioms c243r136Ok
#print axioms c243r139Ok
#print axioms c243r160Ok
#print axioms c243r163Ok
#print axioms c243r166Ok
#print axioms c243r191Ok
#print axioms c243r214Ok
#print axioms c243r217Ok
#print axioms c243r220Ok
#print axioms c243r241Ok
#print axioms c729r1Ok
#print axioms c729r52Ok
#print axioms c729r58Ok
#print axioms c729r187Ok
#print axioms c729r295Ok
#print axioms c729r301Ok
#print axioms c729r430Ok
#print axioms c729r538Ok
#print axioms c729r544Ok
#print axioms c729r673Ok
#print axioms c2187r244Ok
#print axioms c2187r487Ok
#print axioms c2187r973Ok
#print axioms c2187r1702Ok
#print axioms c2187r1945Ok
#print axioms c6561r1216Ok
#print axioms c6561r3403Ok
#print axioms c6561r5590Ok
#print axioms node729r244
#print axioms node2187r1216
#print axioms node729r487
#print axioms node243r1
#print axioms node81r1
#print axioms node81r55
#print axioms node27r1
#print axioms node27r10
#print axioms node9r1
#print axioms node81r4
#print axioms node243r58
#print axioms node81r58
#print axioms node27r4
#print axioms node27r13
#print axioms node9r4
#print axioms node27r7
#print axioms node27r16
#print axioms node243r187
#print axioms node81r25
#print axioms node243r52
#print axioms node81r52
#print axioms node81r79
#print axioms node27r25
#print axioms node9r7
#print axioms node3r1
#print axioms node81r29
#print axioms node27r2
#print axioms node27r20
#print axioms node9r2
#print axioms node27r26
#print axioms node9r8
#print axioms node3r2
#print axioms complete
#print axioms covered
#print axioms entire
#print axioms joined
#print axioms avoids
end CollatzConjecture.PowerThreadUnwind
