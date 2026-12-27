import Collatz.Community.Ledger.Row314Raw53NativePhases

namespace CollatzConjecture.Row314Raw53Original6696
open Function
open Row314Raw53NativePhases (Row raw rows options accepts original_native)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry buyer)
open Row314SignedCarryBuyer (Sign)
open Row314DirectAffineCoupons (Form val)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4500000

structure Guard where
  nativeRow : Row
  first : ℕ
  stride : ℕ
  offset : ℕ

def guards : List Guard := [
  ⟨(13,1,2),31307,32768,741705157⟩,
  ⟨(14,2,4),47691,65536,661417945⟩,
  ⟨(15,4,8),80459,131072,621274339⟩,
  ⟨(16,0,16),14923,262144,20071803⟩,
  ⟨(17,24,32),408139,524288,881732001⟩,
  ⟨(18,8,64),145995,1048576,150300634⟩,
  ⟨(19,40,128),1718859,2097152,365715683⟩,
  ⟨(20,232,256),670283,4194304,1054553942⟩,
  ⟨(21,104,512),2767435,8388608,236711604⟩,
  ⟨(22,872,1024),6961739,16777216,990051902⟩,
  ⟨(23,360,2048),15350347,33554432,204460584⟩,
  ⟨(24,1384,4096),65681995,67108864,392795658⟩,
  ⟨(25,3432,8192),32127563,134217728,486963196⟩,
  ⟨(26,15720,16384),99236427,268435456,1115177698⟩,
  ⟨(27,23912,32768),501889611,536870912,848154215⟩,
  ⟨(28,7528,65536),233454155,1073741824,133511741⟩,
  ⟨(29,40296,131072),770325067,2147483648,357321237⟩,
  ⟨(30,236904,262144),3991550539,4294967296,1050356718⟩,
  ⟨(31,367976,524288),1844066891,8589934592,815743726⟩,
  ⟨(32,105832,1048576),6139034187,17179869184,117306496⟩,
  ⟨(33,1678696,2097152),14728968779,34359738368,930349348⟩,
  ⟨(34,630120,4194304),31908837963,68719476736,174609307⟩,
  ⟨(35,2727272,8388608),66268576331,137438953472,377870020⟩,
  ⟨(36,6921576,16777216),272427006539,274877906944,479500376⟩,
  ⟨(37,32087400,33554432),409865960011,549755813888,1111446288⟩,
  ⟨(38,48864616,67108864),134988053067,1099511627776,846288511⟩,
  ⟨(39,15310184,134217728),1784255494731,2199023255552,132578888⟩,
  ⟨(40,82419048,268435456),684743866955,4398046511104,356854811⟩,
  ⟨(41,485072232,536870912),7281813633611,8796093022208,1050123505⟩,
  ⟨(42,216636776,1073741824),2883767122507,17592186044416,234496386⟩,
  ⟨(43,753507688,2147483648),29272046189131,35184372088832,407813559⟩,
  ⟨(44,1827249512,4294967296),46864232233547,70368744177664,494472146⟩,
  ⟨(45,3974733160,8589934592),11679860144715,140737488355328,537801440⟩,
  ⟨(46,16859635048,17179869184),82048604322379,281474976710656,1140596820⟩,
  ⟨(47,8269700456,34359738368),222786092677707,562949953421312,279733043⟩,
  ⟨(48,25449569640,68719476736),504261069388363,1125899906842624,430431888⟩,
  ⟨(49,128528784744,137438953472),1067211022809675,2251799813685248,1086912044⟩,
  ⟨(50,197248261480,274877906944),4444910743337547,4503599627370496,834021388⟩,
  ⟨(51,334687214952,549755813888),2193110929652299,9007199254740992,707576061⟩,
  ⟨(52,59809308008,1099511627776),15703909811763787,18014398509481984,63222663⟩,
  ⟨(53,1709076749672,2199023255552),6696710557022795,36028797018963968,903307432⟩,
  ⟨(54,2808588377448,4398046511104),60739906085468747,72057594037927936,742219082⟩,
  ⟨(55,609565121896,8796093022208),96768703104432715,144115188075855872,80544174⟩,
  ⟨(56,5007611633000,17592186044416),24711109066504779,288230376151711744,330837454⟩,
  ⟨(57,31395890699624,35184372088832),168826297142360651,576460752303423488,1037114827⟩,
  ⟨(58,13803704655208,70368744177664),1033517425597495883,1152921504606846976,227992046⟩,
  ⟨(59,48988076744040,140737488355328),457056673294072395,2305843009213693952,404561390⟩,
  ⟨(60,260094309277032,281474976710656),1609978177900919371,4611686018427387904,1073976795⟩,
  ⟨(61,400831797632360,562949953421312),3915821187114613323,9223372036854775808,827553764⟩,
  ⟨(62,682306774343016,1125899906842624),17750879242396777035,18446744073709551616,704342248⟩,
  ⟨(63,1245256727764328,2251799813685248),8527507205542001227,36893488147419103232,642736491⟩,
  ⟨(64,2371156634606952,4503599627370496),26974251279251552843,73786976294838206464,611933612⟩,
  ⟨(65,119356820921704,9007199254740992),63867739426670656075,147573952589676412928,15401439⟩]

def signedBuyer (g : Guard) (i : ℕ) : ℕ :=
  82+576*(g.first+g.stride*(g.offset+1162261467*i))

private def agrees (g : Guard) : Bool :=
  decide ((82+576*(g.first+g.stride*g.offset),576*g.stride*1162261467) =
    ((buyer g.nativeRow.2.1,10968475320188928*g.nativeRow.2.2) : Form))

private theorem guard_table : guards.all agrees = true := by decide +kernel
private theorem guard_rows : guards.map Guard.nativeRow = rows := by rfl

theorem same_buyer (g : Guard) (hg : g ∈ guards) (i : ℕ) :
    signedBuyer g i = buyer (raw g.nativeRow i) := by
  have h := of_decide_eq_true (List.all_eq_true.mp guard_table g hg)
  change ((82+576*(g.first+g.stride*g.offset),576*g.stride*1162261467) : Form) =
    (buyer g.nativeRow.2.1,10968475320188928*g.nativeRow.2.2) at h
  calc
    signedBuyer g i = val (82+576*(g.first+g.stride*g.offset),576*g.stride*1162261467) i := by
      unfold signedBuyer val; ring
    _ = val (buyer g.nativeRow.2.1,10968475320188928*g.nativeRow.2.2) i := congrArg (fun f => val f i) h
    _ = buyer (raw g.nativeRow i) := by unfold raw val buyer; ring

private def foot_b19683_13553_0 : FootEntry :=
  ⟨⟨153152434,90699264⟩, Row314FootRank.b19683_13553[0]'(by decide +kernel),
    ⟨Row314FootRank.b19683_13553, .b19683_13553, .of19683_13553, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b19683_14214_10 : FootEntry :=
  ⟨⟨156198322,90699264⟩, Row314FootRank.b19683_14214[10]'(by decide +kernel),
    ⟨Row314FootRank.b19683_14214, .b19683_14214, .of19683_14214, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b19683_2618_0 : FootEntry :=
  ⟨⟨102763954,90699264⟩, Row314FootRank.b19683_2618[0]'(by decide +kernel),
    ⟨Row314FootRank.b19683_2618, .b19683_2618, .of19683_2618, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b19683_431_0 : FootEntry :=
  ⟨⟨92686258,90699264⟩, Row314FootRank.b19683_431[0]'(by decide +kernel),
    ⟨Row314FootRank.b19683_431, .b19683_431, .of19683_431, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b19683_6992_0 : FootEntry :=
  ⟨⟨122919346,90699264⟩, Row314FootRank.b19683_6992[0]'(by decide +kernel),
    ⟨Row314FootRank.b19683_6992, .b19683_6992, .of19683_6992, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b19683_9179_0 : FootEntry :=
  ⟨⟨132997042,90699264⟩, Row314FootRank.b19683_9179[0]'(by decide +kernel),
    ⟨Row314FootRank.b19683_9179, .b19683_9179, .of19683_9179, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b19683_9840_5 : FootEntry :=
  ⟨⟨136042930,90699264⟩, Row314FootRank.b19683_9840[5]'(by decide +kernel),
    ⟨Row314FootRank.b19683_9840, .b19683_9840, .of19683_9840, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_1961_23 : FootEntry :=
  ⟨⟨19114930,10077696⟩, Row314FootRank.b2187_1961[23]'(by decide +kernel),
    ⟨Row314FootRank.b2187_1961, .b2187_1961, .of2187_1961, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_2104_0 : FootEntry :=
  ⟨⟨19773874,10077696⟩, Row314FootRank.b2187_2104[0]'(by decide +kernel),
    ⟨Row314FootRank.b2187_2104, .b2187_2104, .of2187_2104, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_503_24 : FootEntry :=
  ⟨⟨12396466,10077696⟩, Row314FootRank.b2187_503[24]'(by decide +kernel),
    ⟨Row314FootRank.b2187_503, .b2187_503, .of2187_503, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_646_0 : FootEntry :=
  ⟨⟨13055410,10077696⟩, Row314FootRank.b2187_646[0]'(by decide +kernel),
    ⟨Row314FootRank.b2187_646, .b2187_646, .of2187_646, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_889_0 : FootEntry :=
  ⟨⟨14175154,10077696⟩, Row314FootRank.b2187_889[0]'(by decide +kernel),
    ⟨Row314FootRank.b2187_889, .b2187_889, .of2187_889, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_107_6 : FootEntry :=
  ⟨⟨1613746,1119744⟩, Row314FootRank.b243_107[6]'(by decide +kernel),
    ⟨Row314FootRank.b243_107, .b243_107, .of243_107, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_116_6 : FootEntry :=
  ⟨⟨1655218,1119744⟩, Row314FootRank.b243_116[6]'(by decide +kernel),
    ⟨Row314FootRank.b243_116, .b243_116, .of243_116, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_125_7 : FootEntry :=
  ⟨⟨1696690,1119744⟩, Row314FootRank.b243_125[7]'(by decide +kernel),
    ⟨Row314FootRank.b243_125, .b243_125, .of243_125, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_126_7 : FootEntry :=
  ⟨⟨1701298,1119744⟩, Row314FootRank.b243_126[7]'(by decide +kernel),
    ⟨Row314FootRank.b243_126, .b243_126, .of243_126, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_162_4 : FootEntry :=
  ⟨⟨1867186,1119744⟩, Row314FootRank.b243_162[4]'(by decide +kernel),
    ⟨Row314FootRank.b243_162, .b243_162, .of243_162, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_172_0 : FootEntry :=
  ⟨⟨1913266,1119744⟩, Row314FootRank.b243_172[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_172, .b243_172, .of243_172, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_217_0 : FootEntry :=
  ⟨⟨2120626,1119744⟩, Row314FootRank.b243_217[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_217, .b243_217, .of243_217, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_224_2 : FootEntry :=
  ⟨⟨2152882,1119744⟩, Row314FootRank.b243_224[2]'(by decide +kernel),
    ⟨Row314FootRank.b243_224, .b243_224, .of243_224, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_227_5 : FootEntry :=
  ⟨⟨2166706,1119744⟩, Row314FootRank.b243_227[5]'(by decide +kernel),
    ⟨Row314FootRank.b243_227, .b243_227, .of243_227, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_38_1 : FootEntry :=
  ⟨⟨1295794,1119744⟩, Row314FootRank.b243_38[1]'(by decide +kernel),
    ⟨Row314FootRank.b243_38, .b243_38, .of243_38, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_81_9 : FootEntry :=
  ⟨⟨1493938,1119744⟩, Row314FootRank.b243_81[9]'(by decide +kernel),
    ⟨Row314FootRank.b243_81, .b243_81, .of243_81, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_89_5 : FootEntry :=
  ⟨⟨1530802,1119744⟩, Row314FootRank.b243_89[5]'(by decide +kernel),
    ⟨Row314FootRank.b243_89, .b243_89, .of243_89, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b27_9_10 : FootEntry :=
  ⟨⟨166834,124416⟩, Row314FootRank.b27_9[10]'(by decide +kernel),
    ⟨Row314FootRank.b27_9, .b27_9, .of27_9, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_394_6 : FootEntry :=
  ⟨⟨5175730,3359232⟩, Row314FootRank.b729_394[6]'(by decide +kernel),
    ⟨Row314FootRank.b729_394, .b729_394, .of729_394, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_556_11 : FootEntry :=
  ⟨⟨5922226,3359232⟩, Row314FootRank.b729_556[11]'(by decide +kernel),
    ⟨Row314FootRank.b729_556, .b729_556, .of729_556, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_649_0 : FootEntry :=
  ⟨⟨6350770,3359232⟩, Row314FootRank.b729_649[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_649, .b729_649, .of729_649, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_93_16 : FootEntry :=
  ⟨⟨3788722,3359232⟩, Row314FootRank.b729_93[16]'(by decide +kernel),
    ⟨Row314FootRank.b729_93, .b729_93, .of729_93, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_25_13 : FootEntry :=
  ⟨⟨489394,373248⟩, Row314FootRank.b81_25[13]'(by decide +kernel),
    ⟨Row314FootRank.b81_25, .b81_25, .of81_25, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_80_12 : FootEntry :=
  ⟨⟨742834,373248⟩, Row314FootRank.b81_80[12]'(by decide +kernel),
    ⟨Row314FootRank.b81_80, .b81_80, .of81_80, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_57_9 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_57[9]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_57, .breplace243_57, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_8_10 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_8[10]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_8, .breplace243_8, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_548_21 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_548[21]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_548, .breplace729_548, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_710_19 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_710[19]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_710, .breplace729_710, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_89_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_89[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_89, .breplace729_89, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace81_35_4 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace81_35[4]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace81_35, .breplace81_35, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace81_35_16 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace81_35[16]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace81_35, .breplace81_35, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace81_35_18 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace81_35[18]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace81_35, .breplace81_35, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets81_37_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets81_37[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets81_37, .btickets81_37, List.getElem_mem (by decide +kernel)⟩⟩

abbrev Entry := Chart × Sign × Sign
def entries : List Entry := [
  (⟨foot_b243_38_1,unit_replace81_35_4,(4525784415257432,288230376151711744),(310760953805,19791209299968),675918,43046721,73,false⟩,.zero,.minus),
  (⟨foot_b243_217_0,unit_tickets81_37_0,(561782612915305027278,2361183241434822606848),(33328411850199980865,140079962809731907584),10241856,43046721,84,false⟩,.zero,.minus),
  (⟨foot_b243_172_0,unit_tickets81_37_0,(2048453542707600742701,2361183241434822606848),(121526906952623774529,140079962809731907584),37345347,43046721,84,false⟩,.zero,.minus),
  (⟨foot_b243_227_5,unit_replace81_35_4,(36551381765447625,288230376151711744),(2509784209357,19791209299968),5458887,43046721,89,true⟩,.zero,.minus),
  (⟨foot_b27_9_10,unit_replace729_710_19,(801971729424365,4503599627370496),(1174763275522,6597069766656),22996440,129140163,76,false⟩,.zero,.zero),
  (⟨foot_b243_107_6,unit_replace81_35_18,(262239158021864793,1152921504606846976),(13504900487117,59373627899904),29373732,129140163,88,false⟩,.zero,.zero),
  (⟨foot_b243_125_7,unit_replace81_35_18,(731947919157987635,1152921504606846976),(37694156298189,59373627899904),81986391,129140163,88,false⟩,.zero,.zero),
  (⟨foot_b729_649_0,unit_tickets81_37_0,(1411578107271305990420,2361183241434822606848),(251230576220894059329,420239888429195722752),77203422,129140163,84,false⟩,.zero,.minus),
  (⟨foot_b81_80_12,unit_replace729_548_21,(2546923721193186,4503599627370496),(11192535884147,19791209299968),219098169,387420489,83,true⟩,.zero,.zero),
  (⟨foot_b19683_431_0,unit_replace243_57_9,(604501549460951241457,1180591620717411303424),(945600191596341393,1846757322198614016),198371970,387420489,88,false⟩,.zero,.plus),
  (⟨foot_b19683_2618_0,unit_replace243_57_9,(1129208936446467376312,1180591620717411303424),(1766381223684614289,1846757322198614016),370558854,387420489,88,false⟩,.zero,.plus),
  (⟨foot_b19683_6992_0,unit_replace243_57_9,(998032089700088342598,1180591620717411303424),(1561185965662546065,1846757322198614016),327512133,387420489,88,false⟩,.zero,.plus),
  (⟨foot_b19683_9179_0,unit_replace243_57_9,(342147855968193174029,1180591620717411303424),(535209675552204945,1846757322198614016),112278528,387420489,88,false⟩,.zero,.plus),
  (⟨foot_b19683_13553_0,unit_replace243_57_9,(210971009221814140315,1180591620717411303424),(330014417530136721,1846757322198614016),69231807,387420489,88,false⟩,.zero,.plus),
  (⟨foot_b243_224_2,unit_replace729_548_21,(1015774559929968,4503599627370496),(13391559139699,59373627899904),262144890,1162261467,70,false⟩,.zero,.zero),
  (⟨foot_b243_116_6,unit_replace729_548_21,(2016574477123412,4503599627370496),(26585698673011,59373627899904),520425216,1162261467,70,false⟩,.zero,.zero),
  (⟨foot_b243_89_5,unit_replace729_548_21,(14974642736525,4503599627370496),(197419606387,59373627899904),3864564,1162261467,72,true⟩,.zero,.zero),
  (⟨foot_b2187_503_24,unit_replace81_35_18,(24393151283882725,1152921504606846976),(11305877231565,534362651099136),24590763,1162261467,78,false⟩,.zero,.zero),
  (⟨foot_b2187_1961_23,unit_replace81_35_18,(793007487688447375,1152921504606846976),(367547644630989,534362651099136),799431741,1162261467,78,false⟩,.zero,.zero),
  (⟨foot_b2187_646_0,unit_replace243_8_10,(191530450256022543,288230376151711744),(118362170949842,178120883699712),772328250,1162261467,79,false⟩,.zero,.zero),
  (⟨foot_b243_126_7,unit_replace729_710_19,(1256707873328390,4503599627370496),(16567926064386,59373627899904),324323487,1162261467,81,true⟩,.zero,.zero),
  (⟨foot_b243_162_4,unit_replace729_710_19,(3925507652510906,4503599627370496),(51752298153218,59373627899904),1013071023,1162261467,81,true⟩,.zero,.zero),
  (⟨foot_b19683_9840_5,unit_replace81_35_16,(89127614284426738,288230376151711744),(165237505120205,534362651099136),359398593,1162261467,82,true⟩,.zero,.zero),
  (⟨foot_b243_81_9,unit_replace729_710_19,(2424307776720741,4503599627370496),(31961088853250,59373627899904),625650534,1162261467,83,false⟩,.zero,.zero),
  (⟨foot_b2187_889_0,unit_replace243_8_10,(31402463505071574,288230376151711744),(19406124450002,178120883699712),126627435,1162261467,84,true⟩,.zero,.zero),
  (⟨foot_b2187_2104_0,unit_replace243_8_10,(95453658205451961,288230376151711744),(58988543049938,178120883699712),384907761,1162261467,86,false⟩,.zero,.zero),
  (⟨foot_b19683_14214_10,unit_replace81_35_16,(57102016934236544,288230376151711744),(105863877220301,534362651099136),230258430,1162261467,88,false⟩,.zero,.zero),
  (⟨foot_b81_25_13,unit_replace729_89_0,(2253572967591842514,2305843009213693952),(174083147406519,178120883699712),3407744169,3486784401,92,false⟩,.zero,.minus),
  (⟨foot_b729_93_16,unit_replace729_89_0,(2293709182890240790,2305843009213693952),(1594652170493111,1603087953297408),31215925935,31381059609,83,false⟩,.zero,.minus),
  (⟨foot_b729_394_6,unit_replace729_89_0,(1218281716315952801,2305843009213693952),(846984263605431,1603087953297408),16580040795,31381059609,92,false⟩,.zero,.minus),
  (⟨foot_b729_556_11,unit_replace729_89_0,(1474486495117474351,2305843009213693952),(1025105147305143,1603087953297408),20066825196,31381059609,92,false⟩,.zero,.minus)]

private def ok (e : Entry) : Bool := Row314SignedCarryBuyer.check e.1 e.2.1 e.2.2
theorem verified : entries.all ok = true := by decide +kernel

theorem original_selected (g : Guard) (hg : g ∈ guards) (i : ℕ)
    (hit : ∀ z ∈ options g.nativeRow.1, ∃ e ∈ entries, ∃ k : ℕ,
      raw g.nativeRow i=e.1.residue+e.1.modulus*k ∧ accepts e.2.1 z.1 ∧ accepts e.2.2 z.2)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  have hr : g.nativeRow ∈ rows := by
    rw [← guard_rows]; exact List.mem_map_of_mem hg
  rw [same_buyer g hg i] at prior ⊢
  apply original_native g.nativeRow hr i _ inv prior
  intro z hz
  obtain ⟨e,he,k,hk,hl,hu⟩ := hit z hz
  exact ⟨e.1,e.2.1,e.2.2,k,List.all_eq_true.mp verified e he,hk,hl,hu⟩

/-- Literal signed run 15, first guarded lift included, on one complete sixteen-trit address. -/
theorem signed15 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer (guards[2]'(by decide +kernel)) (32369530+43046721*j))) :
    ThreeLowPairRank.Q P (signedBuyer (guards[2]'(by decide +kernel)) (32369530+43046721*j)) := by
  apply original_selected (guards[2]'(by decide +kernel)) (List.getElem_mem (by decide +kernel)) _ _ inv prior
  intro z hz
  change z ∈ [(.minus,.minus)] at hz
  have h : z=(.minus,.minus) := by simpa using hz
  subst z
  refine ⟨entries[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),6+8*j,?_,Or.inl rfl,Or.inr rfl⟩
  change 4+8*(32369530+43046721*j) = 675918 + 43046721*(6+8*j)
  omega

/-- The same original registration buys the entire native run-14 quarter, including
its least raw lift s=675918, by the actual upper contraction. -/
theorem signed14_quarter (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer (guards[1]'(by decide +kernel)) (168979+172186884*j))) :
    ThreeLowPairRank.Q P (signedBuyer (guards[1]'(by decide +kernel)) (168979+172186884*j)) := by
  have member : (guards[1]'(by decide +kernel)) ∈ guards := List.getElem_mem (by decide +kernel)
  rw [same_buyer _ member] at prior ⊢
  change Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (2+4*(168979+172186884*j))) at prior
  change ThreeLowPairRank.Q P (buyer (2+4*(168979+172186884*j)))
  have seen := (Row314Raw53NativePhases.quarter14 (168979+172186884*j)).2.2.2 (by omega)
  have certified : Row314SignedCarryBuyer.check (entries[0]'(by decide +kernel)).1 .zero .minus = true :=
    List.all_eq_true.mp verified _ (List.getElem_mem (by decide +kernel : 0 < entries.length))
  let witness := (entries[0]'(by decide +kernel)).1
  have address : 2+4*(168979+172186884*j) = witness.residue + witness.modulus*(16*j) := by
    change 2+4*(168979+172186884*j) = 675918+43046721*(16*j)
    omega
  rw [address] at seen prior ⊢
  exact Row314SignedCarryBuyer.original witness .zero .minus certified (16*j) trivial seen inv prior

/-- The upper contraction also funds one complete run-13 binary half on the same trit. -/
theorem signed13_half (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer (guards[0]'(by decide +kernel)) (64908040+86093442*j))) :
    ThreeLowPairRank.Q P (signedBuyer (guards[0]'(by decide +kernel)) (64908040+86093442*j)) := by
  have member : (guards[0]'(by decide +kernel)) ∈ guards := List.getElem_mem (by decide +kernel)
  rw [same_buyer _ member] at prior ⊢
  let s := 1+2*(64908040+86093442*j)
  change Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s) at prior
  change ThreeLowPairRank.Q P (buyer s)
  let w := (entries[0]'(by decide +kernel)).1
  have certified : Row314SignedCarryBuyer.check w .zero .minus = true :=
    List.all_eq_true.mp verified _ (List.getElem_mem (by decide +kernel : 0 < entries.length))
  have address : s = w.residue+w.modulus*(3+4*j) := by
    change 1+2*(64908040+86093442*j) = 675918+43046721*(3+4*j)
    omega
  have rawUpper : 9*val Row314RegisteredCarryCharts.source s-1=2463641338049+8916100448256*s := by
    unfold val Row314RegisteredCarryCharts.source; omega
  have hd := Row314AffineWordReplay.sound 24 2463641338049 8916100448256 234117510857 847288609443 (by decide +kernel) s
  have seen : Row314SignedCarryBuyer.Crest
      (shortcutStep^[24] (9*val Row314RegisteredCarryCharts.source s-1)) 1 := by
    rw [rawUpper,hd]
    refine ⟨0,234117510857+847288609443*s+1,by simp,?_,?_⟩
    · dsimp [s]; omega
    · simp only [pow_zero,one_mul]; dsimp [s]; omega
  rw [address] at seen prior ⊢
  exact Row314SignedCarryBuyer.original w .zero .minus certified (3+4*j) trivial seen inv prior

#print axioms signed13_half
#print axioms signed14_quarter
#print axioms verified
#print axioms same_buyer
#print axioms original_selected
#print axioms signed15
end CollatzConjecture.Row314Raw53Original6696
