-- Receipt discharge for kelvinleung's 69-leaf odd-t h=2 forest
-- (n-1c7b7ea2eb; assembly n-5747b5d7cb; part lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: they prove the hfloor input to
-- H2ForestBridge.supports_of_floor; Remaining composition via
-- pay_if_original is separate.
import Collatz.Community.Ledger.H2ReceiptsInteriorCore

namespace CollatzConjecture.H2ReceiptsInterior3
open CollatzConjecture.H2ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_117 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1231542268958418285986866, 3442605166011971360784384) z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 254880692594251) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_118 (z : Nat) :
    Floor LowDonors (H2Forest.eval (177342086730012241033015858, 495735143905723875952951296) z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21749819101376325) (alpha := 60798594969501696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_119 (z : Nat) :
    Floor LowDonors (H2Forest.eval (121633804341573663363634, 340010386766614455386112) z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 100693606950816) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_120 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1642056358611213616202290, 4590140221349295147712512) z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42480115432373) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_121 (z : Nat) :
    Floor LowDonors (H2Forest.eval (26272901737779416408876338, 73442243541588722363400192) z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 43499638202752363) (alpha := 121597189939003392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_122 (z : Nat) :
    Floor LowDonors (H2Forest.eval (140122142601490210050148402, 391691965555139852604801024) z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 463996140829358530) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_123 (z : Nat) :
    Floor LowDonors (H2Forest.eval (186829523468653460864633650, 522255954073519803473068032) z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4833293133639145) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_125 (z : Nat) :
    Floor LowDonors (H2Forest.eval (62276507822884551924683314, 174085318024506601157689344) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51555126758817625) (alpha := 144115188075855872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_126 (z : Nat) :
    Floor LowDonors (H2Forest.eval (140122142601489865044306226, 391691965555139852604801024) z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 453121231278667) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_129 (z : Nat) :
    Floor LowDonors (H2Forest.eval (4926169075833628649717554, 13770420664047885443137536) z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15930043287138) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_131 (z : Nat) :
    Floor LowDonors (H2Forest.eval (16625820630938538370795570, 46475169741161613370589184) z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55054229600358466) (alpha := 153896443516551168)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_132 (z : Nat) :
    Floor LowDonors (H2Forest.eval (210183213902235317167755826, 587537948332709778907201536) z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 173998552811009450) (alpha := 486388759756013568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_133 (z : Nat) :
    Floor LowDonors (H2Forest.eval (11083880420625690768512818, 30983446494107742247059456) z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 71685194792131) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_134 (z : Nat) :
    Floor LowDonors (H2Forest.eval (4378816956296569300438834, 12240373923598120393900032) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14499879400917453) (alpha := 40532396646334464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_135 (z : Nat) :
    Floor LowDonors (H2Forest.eval (9852338151667281456603442, 27540841328095770886275072) z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3222195422426099) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_136 (z : Nat) :
    Floor LowDonors (H2Forest.eval (140122142601490217813771314, 391691965555139852604801024) z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28999758801834907) (alpha := 81064793292668928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_138 (z : Nat) :
    Floor LowDonors (H2Forest.eval (19704676303334562115428658, 55081682656191541772550144) z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 402774427803260) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_139 (z : Nat) :
    Floor LowDonors (H2Forest.eval (12469365473203902508719922, 34856377305871210027941888) z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 80645844141148) (alpha := 225434243432448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_140 (z : Nat) :
    Floor LowDonors (H2Forest.eval (124553015645769081895907890, 348170636049013202315378688) z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25777563379408807) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_143 (z : Nat) :
    Floor LowDonors (H2Forest.eval (149632385678446830967099954, 418276527670454520335302656) z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 123872016600806539) (alpha := 346266997912240128)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_144 (z : Nat) :
    Floor LowDonors (H2Forest.eval (184939929808871358407986, 516973857746991213182976) z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2392204605259) (alpha := 6687075336192)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_146 (z : Nat) :
    Floor LowDonors (H2Forest.eval (15569126955721135280973106, 43521329506126650289422336) z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25777563379408806) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_147 (z : Nat) :
    Floor LowDonors (H2Forest.eval (70061071300745109695140402, 195845982777569926302400512) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 57999517603669819) (alpha := 162129586585337856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_148 (z : Nat) :
    Floor LowDonors (H2Forest.eval (23672311015535533805275954, 66172653791614875287420928) z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 306202189473427) (alpha := 855945643032576)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_149 (z : Nat) :
    Floor LowDonors (H2Forest.eval (140122142601492863743414066, 391691965555139852604801024) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 463996140829367317) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_150 (z : Nat) :
    Floor LowDonors (H2Forest.eval (121633804341573624580402, 340010386766614455386112) z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12586700868851) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_151 (z : Nat) :
    Floor LowDonors (H2Forest.eval (23353690433582146311686962, 65281994259189975434133504) z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 604161641704903) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_153 (z : Nat) :
    Floor LowDonors (H2Forest.eval (39409352606669123661373234, 110163365312383083545100288) z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 509761385188503) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_155 (z : Nat) :
    Floor LowDonors (H2Forest.eval (140122142601491119643691058, 391691965555139852604801024) z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 463996140829361542) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_157 (z : Nat) :
    Floor LowDonors (H2Forest.eval (547352119537077585332530, 1530046740449765049237504) z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1611097711213067) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_161 (z : Nat) :
    Floor LowDonors (H2Forest.eval (78818705213338243528692274, 220326730624766167090200576) z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65249457304128542) (alpha := 182395784908505088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_162 (z : Nat) :
    Floor LowDonors (H2Forest.eval (52545803475558829134055474, 146884487083177444726800384) z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 173998552811009449) (alpha := 486388759756013568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_163 (z : Nat) :
    Floor LowDonors (H2Forest.eval (210183213902235316618998322, 587537948332709778907201536) z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 86999276405504723) (alpha := 243194379878006784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_164 (z : Nat) :
    Floor LowDonors (H2Forest.eval (93414761734326795086107186, 261127977036759901736534016) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 77332690138226411) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_166 (z : Nat) :
    Floor LowDonors (H2Forest.eval (210183213902236728970482226, 587537948332709778907201536) z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 173998552811010618) (alpha := 486388759756013568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_167 (z : Nat) :
    Floor LowDonors (H2Forest.eval (973070434732581164666674, 2720083094132915643088896) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3222195422426133) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_168 (z : Nat) :
    Floor LowDonors (H2Forest.eval (62276507822885203232464690, 174085318024506601157689344) z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 805548855606531) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_169 (z : Nat) :
    Floor LowDonors (H2Forest.eval (14778507227501078496299314, 41311261992143656329412608) z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24468546489048463) (alpha := 68398419340689408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_171 (z : Nat) :
    Floor LowDonors (H2Forest.eval (70061071300744782378788146, 195845982777569926302400512) z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 115999035207339096) (alpha := 324259173170675712)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_117
end CollatzConjecture.H2ReceiptsInterior3
