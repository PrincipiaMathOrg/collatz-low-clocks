-- Receipt discharge for kelvinleung's 69-leaf odd-t h=2 forest
-- (n-1c7b7ea2eb; assembly n-5747b5d7cb; part lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: they prove the hfloor input to
-- H2ForestBridge.supports_of_floor; Remaining composition via
-- pay_if_original is separate.
import Collatz.Community.Ledger.H2ReceiptsInteriorCore

namespace CollatzConjecture.H2ReceiptsInterior1
open CollatzConjecture.H2ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_0 (z : Nat) :
    Floor LowDonors (H2Forest.eval (712698072313896313138, 1992248359960631574528) z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18437550098) (alpha := 51539607552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1 (z : Nat) :
    Floor LowDonors (H2Forest.eval (205257044826403816752946, 573767527668661893464064) z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5310014429045) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1202677997029710139954, 3361919107433565782016) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 995627705445) (alpha := 2783138807808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_5 (z : Nat) :
    Floor LowDonors (H2Forest.eval (389667671037625995866674, 1089261790808475313373184) z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5310014429045) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_8 (z : Nat) :
    Floor LowDonors (H2Forest.eval (46707380867163523658846770, 130563988518379950868267008) z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 38666345069113309) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_9 (z : Nat) :
    Floor LowDonors (H2Forest.eval (62276507822884696879829554, 174085318024506601157689344) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51555126758817745) (alpha := 144115188075855872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_10 (z : Nat) :
    Floor LowDonors (H2Forest.eval (52545803475558971883688498, 146884487083177444726800384) z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 43499638202752479) (alpha := 121597189939003392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_11 (z : Nat) :
    Floor LowDonors (H2Forest.eval (3117341368301008731279922, 8714094326467802506985472) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2580667012516829) (alpha := 7213895789838336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_12 (z : Nat) :
    Floor LowDonors (H2Forest.eval (105091606951118779977393202, 293768974166354889453600768) z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2718727387672049) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_13 (z : Nat) :
    Floor LowDonors (H2Forest.eval (15569126955721300813170994, 43521329506126650289422336) z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25777563379409080) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_14 (z : Nat) :
    Floor LowDonors (H2Forest.eval (48708458879703665381938, 136157723851059414171648) z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 40322922070574) (alpha := 112717121716224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_15 (z : Nat) :
    Floor LowDonors (H2Forest.eval (88671043365007206082449970, 247867571952861937976475648) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 73405639467146003) (alpha := 205195258022068224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_17 (z : Nat) :
    Floor LowDonors (H2Forest.eval (56112144629418622444621618, 156853697876420445125738496) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 185808024901213321) (alpha := 519400496868360192)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_19 (z : Nat) :
    Floor LowDonors (H2Forest.eval (243267608683144061309746, 680020773533228910772224) z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6293350434425) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_20 (z : Nat) :
    Floor LowDonors (H2Forest.eval (136838029884268626088498, 382511685112441262309376) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113280307819667) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_21 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1094704239074149397615410, 3060093480899530098475008) z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 786668804301) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_22 (z : Nat) :
    Floor LowDonors (H2Forest.eval (475132048209266231602, 1328165573307087716352) z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 786668804301) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_24 (z : Nat) :
    Floor LowDonors (H2Forest.eval (243267608683145183454514, 680020773533228910772224) z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 402774427803264) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_25 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1385485052578225504162354, 3872930811763467780882432) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1146963116674145) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_26 (z : Nat) :
    Floor LowDonors (H2Forest.eval (923656701718814632842034, 2581953874508978520588288) z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2986883116336) (alpha := 8349416423424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_28 (z : Nat) :
    Floor LowDonors (H2Forest.eval (31138253911442510492504626, 87042659012253300578844672) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25777563379409006) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_29 (z : Nat) :
    Floor LowDonors (H2Forest.eval (46707380867163894702133042, 130563988518379950868267008) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 154665380276454469) (alpha := 432345564227567616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_30 (z : Nat) :
    Floor LowDonors (H2Forest.eval (3694626806875254216836146, 10327815498035914082353152) z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 786668804301) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_31 (z : Nat) :
    Floor LowDonors (H2Forest.eval (19973512419358235706597682, 55833176636675051023761408) z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 408269585964573) (alpha := 1141260857376768)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_32 (z : Nat) :
    Floor LowDonors (H2Forest.eval (53262699784955295217594930, 148888471031133469396697088) z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6532313375433197) (alpha := 18260173718028288)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_33 (z : Nat) :
    Floor LowDonors (H2Forest.eval (19704676303334689355895346, 55081682656191541772550144) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16312364326032241) (alpha := 45598946227126272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_37 (z : Nat) :
    Floor LowDonors (H2Forest.eval (32472305919802164941362, 90771815900706276114432) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 26881948047049) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_38 (z : Nat) :
    Floor LowDonors (H2Forest.eval (6568225434444889655363890, 18360560885397180590850048) z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6293350434425) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_39 (z : Nat) :
    Floor LowDonors (H2Forest.eval (210183213902237525317816882, 587537948332709778907201536) z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 173998552811011278) (alpha := 486388759756013568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_40 (z : Nat) :
    Floor LowDonors (H2Forest.eval (23353690433581947519650098, 65281994259189975434133504) z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 38666345069113616) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_41 (z : Nat) :
    Floor LowDonors (H2Forest.eval (31138253911442583169781554, 87042659012253300578844672) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 103110253517636268) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_42 (z : Nat) :
    Floor LowDonors (H2Forest.eval (15569126955721251899967538, 43521329506126650289422336) z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51555126758818002) (alpha := 144115188075855872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_43 (z : Nat) :
    Floor LowDonors (H2Forest.eval (70061071300745633949585970, 195845982777569926302400512) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 57999517603670253) (alpha := 162129586585337856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_45 (z : Nat) :
    Floor LowDonors (H2Forest.eval (3284112717222451760694322, 9180280442698590295425024) z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 679681846918008) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_46 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1558670684150504407320370, 4357047163233901253492736) z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 40322922070574) (alpha := 112717121716224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_48 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1094704239074145052280626, 3060093480899530098475008) z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28320076954915) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_49 (z : Nat) :
    Floor LowDonors (H2Forest.eval (93414761734327069148596018, 261127977036759901736534016) z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2416646566819581) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_50 (z : Nat) :
    Floor LowDonors (H2Forest.eval (19704676303334616878322226, 55081682656191541772550144) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16312364326032181) (alpha := 45598946227126272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_51 (z : Nat) :
    Floor LowDonors (H2Forest.eval (29557014455001915805254706, 82622523984287312658825216) z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14160038477456) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_53 (z : Nat) :
    Floor LowDonors (H2Forest.eval (6568225434444978639901234, 18360560885397180590850048) z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5437454775344147) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_54 (z : Nat) :
    Floor LowDonors (H2Forest.eval (4156455157734713062608946, 11618792435290403342647296) z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 107527792188201) (alpha := 300578991243264)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_0
end CollatzConjecture.H2ReceiptsInterior1
