-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior11
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_982 (z : Nat) :
    Floor LowDonors (1223249386328914502951218 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652895) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_983 (z : Nat) :
    Floor LowDonors (13047993454174646092056370 + 13770420664047885443137536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 337552523814105) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_984 (z : Nat) :
    Floor LowDonors (235966316806808160562 + 249031044995078946816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791448) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_985 (z : Nat) :
    Floor LowDonors (11326383206747711359282 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18752917989668) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_986 (z : Nat) :
    Floor LowDonors (5154762846093699177662770 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8534661342855456) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_987 (z : Nat) :
    Floor LowDonors (90611065654078287200050 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 586028687175) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_988 (z : Nat) :
    Floor LowDonors (2446498772657836290293554 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15822774553784) (alpha := 16698832846848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_989 (z : Nat) :
    Floor LowDonors (2174665575696143716269874 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14064688492254) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_990 (z : Nat) :
    Floor LowDonors (11598216403710711872175922 + 12240373923598120393900032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 75011671958687) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_991 (z : Nat) :
    Floor LowDonors (3185545276933456863538 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298574) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_992 (z : Nat) :
    Floor LowDonors (407749795442894572429618 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_993 (z : Nat) :
    Floor LowDonors (1223249386328832965681458 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652894) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_994 (z : Nat) :
    Floor LowDonors (966518033642612356524850 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_41138)
    .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326447) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_995 (z : Nat) :
    Floor LowDonors (13047993454174282494369586 + 13770420664047885443137536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_6834)
    .b41472_6834Path
    (r := Row314JointInterior.b41472_6834[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42194065476760) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_996 (z : Nat) :
    Floor LowDonors (114679629968389478097202 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108817) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_997 (z : Nat) :
    Floor LowDonors (483259016821039280900146 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165803) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_998 (z : Nat) :
    Floor LowDonors (22652766413530963522354 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374354) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_999 (z : Nat) :
    Floor LowDonors (10067896183762128614194 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388599) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1000 (z : Nat) :
    Floor LowDonors (20135792367577196540722 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777203) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1001 (z : Nat) :
    Floor LowDonors (644345355761734143587122 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33338520870528) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1018 (z : Nat) :
    Floor LowDonors (229359259936702843789618 + 242058175735216736305152 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5933540457668) (alpha := 6262062317568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1019 (z : Nat) :
    Floor LowDonors (5663191603395295387954 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171792) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1020 (z : Nat) :
    Floor LowDonors (60407377102691621871922 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165804) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1021 (z : Nat) :
    Floor LowDonors (40271584735138795430194 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1022 (z : Nat) :
    Floor LowDonors (1933036067285220445069618 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50007781305793) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1023 (z : Nat) :
    Floor LowDonors (4349331151391384230302514 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14064688492251) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1024 (z : Nat) :
    Floor LowDonors (5799108201854878496461618 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18752917989668) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1025 (z : Nat) :
    Floor LowDonors (5799108201855202783535410 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_115378)
    .b124416_115378Path
    (r := Row314JointInterior.b124416_115378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 37505835979341) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1026 (z : Nat) :
    Floor LowDonors (5375607654770640308530 + 5673238493794142257152 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 659282273073) (alpha := 695784701952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1027 (z : Nat) :
    Floor LowDonors (16989574810106804193586 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554404) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1028 (z : Nat) :
    Floor LowDonors (2123696851268588925490 + 2241279404955710521344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515382) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1029 (z : Nat) :
    Floor LowDonors (5663191603365102613042 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374351) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1030 (z : Nat) :
    Floor LowDonors (2516974045937389400626 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388599) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1031 (z : Nat) :
    Floor LowDonors (15101844275672401441330 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331612) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1032 (z : Nat) :
    Floor LowDonors (8494787405217584466226 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27470094709) (alpha := 28991029248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1033 (z : Nat) :
    Floor LowDonors (917437039746969124292914 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2966770228833) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1034 (z : Nat) :
    Floor LowDonors (5504622238479435436214578 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17800621373005) (alpha := 18786186952704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1035 (z : Nat) :
    Floor LowDonors (271833196961364418054450 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 879043030761) (alpha := 927712935936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1036 (z : Nat) :
    Floor LowDonors (362444262616395814095154 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374353) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1037 (z : Nat) :
    Floor LowDonors (9785995090631427826469170 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31645549107571) (alpha := 33397665693696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1038 (z : Nat) :
    Floor LowDonors (724888525231573595932978 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2344114748705) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1039 (z : Nat) :
    Floor LowDonors (6523996727086787611150642 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21097032738377) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1040 (z : Nat) :
    Floor LowDonors (344038889904943261397554 + 363087263602825104457728 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14064688492250) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1041 (z : Nat) :
    Floor LowDonors (305812346582265037173298 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326448) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1042 (z : Nat) :
    Floor LowDonors (120814754205321791949106 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 200031125223174) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1043 (z : Nat) :
    Floor LowDonors (2687803827418878331186 + 2836619246897071128576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 69533677237) (alpha := 73383542784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1044 (z : Nat) :
    Floor LowDonors (644345355761738857990450 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435263) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1045 (z : Nat) :
    Floor LowDonors (120814754205591257066290 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791450) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1046 (z : Nat) :
    Floor LowDonors (2577381423046572226489138 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1047 (z : Nat) :
    Floor LowDonors (4349331151390743487621426 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663221) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1048 (z : Nat) :
    Floor LowDonors (398193159615052812850 + 420239888429195722752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 329641136537) (alpha := 347892350976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1049 (z : Nat) :
    Floor LowDonors (4778317915348319638066 + 5042878661150348673024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3955693638445) (alpha := 4174708211712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1050 (z : Nat) :
    Floor LowDonors (305812346582372629558834 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3955693638447) (alpha := 4174708211712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1051 (z : Nat) :
    Floor LowDonors (15101844275727229204018 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895725) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1052 (z : Nat) :
    Floor LowDonors (2174665575695825847137842 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28129376984508) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1053 (z : Nat) :
    Floor LowDonors (2577381423046959685383730 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33338520870529) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1054 (z : Nat) :
    Floor LowDonors (597289739417816753458 + 630359832643793584128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 988923409608) (alpha := 1043677052928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1055 (z : Nat) :
    Floor LowDonors (1791869218256248726834 + 1891079497931380752384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2966770228834) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1056 (z : Nat) :
    Floor LowDonors (16126822964296293115186 + 17019715481382426771456 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 26700932059511) (alpha := 28179280429056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1057 (z : Nat) :
    Floor LowDonors (1592772638447830132018 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2637129092293) (alpha := 2783138807808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1058 (z : Nat) :
    Floor LowDonors (3185545276899475416370 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5274258184595) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1059 (z : Nat) :
    Floor LowDonors (11326383206749481559346 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18752917989671) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1060 (z : Nat) :
    Floor LowDonors (7550922137832118641970 + 7968993439842526298112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326445) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1061 (z : Nat) :
    Floor LowDonors (90611065653991151592754 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 150023343917379) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1062 (z : Nat) :
    Floor LowDonors (20135792367554447107378 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33338520870528) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1063 (z : Nat) :
    Floor LowDonors (362444262616370248823602 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374353) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1064 (z : Nat) :
    Floor LowDonors (966518033642800423252786 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331610) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1065 (z : Nat) :
    Floor LowDonors (15101844275891102653234 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298575) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1066 (z : Nat) :
    Floor LowDonors (5225090640433471493581618 + 5514387815967906273951744 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5006424761159) (alpha := 5283615080448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1067 (z : Nat) :
    Floor LowDonors (67958299241509961935666 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298575) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1068 (z : Nat) :
    Floor LowDonors (1223249386329592459766578 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374354) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1069 (z : Nat) :
    Floor LowDonors (2446498772658948504628018 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2344114748709) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1070 (z : Nat) :
    Floor LowDonors (1630999181769928002579250 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165803) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1071 (z : Nat) :
    Floor LowDonors (398193159617634967858 + 420239888429195722752 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597150) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1072 (z : Nat) :
    Floor LowDonors (4778317915344748749106 + 5042878661150348673024 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165803) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1073 (z : Nat) :
    Floor LowDonors (3185545276901861171506 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777203) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1079 (z : Nat) :
    Floor LowDonors (5663191603458979924786 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 73253585896) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1080 (z : Nat) :
    Floor LowDonors (966518033642477877463858 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326445) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1081 (z : Nat) :
    Floor LowDonors (644345355761632654396210 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1082 (z : Nat) :
    Floor LowDonors (10309525692187454157330226 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 133354083482115) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1083 (z : Nat) :
    Floor LowDonors (7732144269140615699668786 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 100015562611587) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1084 (z : Nat) :
    Floor LowDonors (917437039746188031099442 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2966770228831) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1085 (z : Nat) :
    Floor LowDonors (1087332787848134948094514 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123062) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1086 (z : Nat) :
    Floor LowDonors (30203688551300985233458 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554404) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1087 (z : Nat) :
    Floor LowDonors (22652766413375023120690 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171791) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1088 (z : Nat) :
    Floor LowDonors (90611065654348189427506 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_10930)
    .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343587) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1089 (z : Nat) :
    Floor LowDonors (45305532827174094713650 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_10930)
    .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343587) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1090 (z : Nat) :
    Floor LowDonors (543666393924280495321906 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_10930)
    .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123063) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1091 (z : Nat) :
    Floor LowDonors (18142675834798641132082 + 19147179916555230117888 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 312901547569) (alpha := 330225942528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1092 (z : Nat) :
    Floor LowDonors (12742181107554854253106 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757688) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1093 (z : Nat) :
    Floor LowDonors (101937448860682707677746 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1758086061528) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1094 (z : Nat) :
    Floor LowDonors (30203688551261267964466 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388598) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_982
end CollatzConjecture.R969ReceiptsInterior11
