import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C57
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C69
import Collatz.Community.Ledger.Row314Common34C71
import Collatz.Community.Ledger.Row314Common34C72
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34C85
import Collatz.Community.Ledger.Row314Common34C86
import Collatz.Community.Ledger.Row314Common34C87
import Collatz.Community.Ledger.Row314Common34C89
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34C91
import Collatz.Community.Ledger.Row314Common34F24
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet119
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0926
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p1 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p2 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p3 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p4 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p5 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p6 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p7 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p8 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p9 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p10 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p11 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p12 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p13 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p14 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p15 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p16 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p17 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p18 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p19 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p20 : Price := ⟨(117480674098,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet106 k⟩
private def p21 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p22 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p23 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p24 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p25 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p26 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p27 : Price := ⟨(454059730,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1785 k⟩
private def p28 : Price := ⟨(41927526802,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2861 k⟩
private def p29 : Price := ⟨(14949574354,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2778 k⟩
private def p30 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p31 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p32 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p33 : Price := ⟨(82695318994,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry173 k⟩
private def p34 : Price := ⟨(5285897938,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry474 k⟩
private def p35 : Price := ⟨(85767058,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry404 k⟩
private def p36 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p37 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p38 : Price := ⟨(896099986,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry584 k⟩
private def p39 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p40 : Price := ⟨(36642306898,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2234 k⟩
private def p41 : Price := ⟨(6391318834,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet392 k⟩
private def p42 : Price := ⟨(565503634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry281 k⟩
private def p43 : Price := ⟨(1018488466,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry310 k⟩
private def p44 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p45 : Price := ⟨(281282194,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry298 k⟩
private def p46 : Price := ⟨(507774610,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry214 k⟩
private def p47 : Price := ⟨(1773463186,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1269 k⟩
private def p48 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p49 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p50 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p51 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p52 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p53 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p54 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p55 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p56 : Price := ⟨(2869978834,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry770 k⟩
private def p57 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p58 : Price := ⟨(1058039506,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2692 k⟩
private def p59 : Price := ⟨(44544583378,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2691 k⟩
private def p60 : Price := ⟨(15553554130,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2315 k⟩
private def p61 : Price := ⟨(141279326866,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1102 k⟩
private def p62 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p63 : Price := ⟨(1011609298,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k⟩
private def p64 : Price := ⟨(36194732434,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry430 k⟩
private def p65 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p66 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p67 : Price := ⟨(304993583506,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry326 k⟩
private def p68 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p69 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p70 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p71 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p72 : Price := ⟨(17907931666,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2929 k⟩
private def p73 : Price := ⟨(21334695058,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry155 k⟩
private def p74 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p75 : Price := ⟨(1297148626,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry114 k⟩
private def p76 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p77 : Price := ⟨(324320936338,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry105 k⟩
private def p78 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p79 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p80 : Price := ⟨(430621376914,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry207 k⟩
private def p81 : Price := ⟨(99655338898,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1323 k⟩
private def p82 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p83 : Price := ⟨(73764357778,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2288 k⟩
private def p84 : Price := ⟨(44773328530,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2289 k⟩
private def p85 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p86 : Price := ⟨(11433045394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry96 k⟩
private def p87 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p88 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p89 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p90 : Price := ⟨(3029483314,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 k⟩
private def p91 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p92 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p93 : Price := ⟨(54437004946,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2750 k⟩
private def p94 : Price := ⟨(83428034194,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1855 k⟩
private def p95 : Price := ⟨(1454613778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry147 k⟩
private def p96 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p97 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p98 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p99 : Price := ⟨(536207413042,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet776 k⟩
private def p100 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p101 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p102 : Price := ⟨(7385782735666,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2865 k⟩
private def p103 : Price := ⟨(2437980410674,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet21 k⟩
private def p104 : Price := ⟨(4911881573170,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet3 k⟩
private def p105 : Price := ⟨(387791115058,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet807 k⟩
private def p106 : Price := ⟨(26984031634,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2788 k⟩
private def p107 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p108 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p109 : Price := ⟨(28760910130,695784701952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet283 k⟩
private def p110 : Price := ⟨(33736246930,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry272 k⟩
private def p111 : Price := ⟨(4043730322,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry413 k⟩
private def p112 : Price := ⟨(115877496466,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2083 k⟩
private def p113 : Price := ⟨(654015538,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet242 k⟩
private def p114 : Price := ⟨(453546514,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry271 k⟩
private def p115 : Price := ⟨(7536119698,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry143 k⟩
private def p116 : Price := ⟨(2869465618,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry461 k⟩
private def p117 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p118 : Price := ⟨(594635820850,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet45 k⟩
private def p119 : Price := ⟨(903873466162,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet364 k⟩
private def p120 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120]
private def entries : Array Entry := #[
  ⟨1086,531441,0,39534397164418238405821,19342813113834066795298816,false,113⟩,
  ⟨178233,531441,1,12974277536884881007011125,38685626227668133590597632,false,117⟩,
  ⟨355380,531441,2,103477945117763702148841508,154742504910672534362390528,false,113⟩,
  ⟨60135,1594323,3,2918314472342789769028210,77371252455336267181195264,false,113⟩,
  ⟨591576,4782969,4,149524645611744160569939,1208925819614629174706176,false,114⟩,
  ⟨2185899,4782969,3,282879958434109722694996202,618970019642690137449562112,false,116⟩,
  ⟨3780222,4782969,5,1956813193260025740712734094,2475880078570760549798248448,true,116⟩,
  ⟨1123017,4782969,6,4650594085765714593265214784,19807040628566084398385987584,false,123⟩,
  ⟨2717340,4782969,7,703308810122150587045450791,1237940039285380274899124224,true,125⟩,
  ⟨4311663,4782969,8,17855287838143104192189206507,19807040628566084398385987584,false,123⟩,
  ⟨237282,531441,3,8636340225535114591872095,19342813113834066795298816,false,111⟩,
  ⟨414429,1594323,9,19640552860433771949181,75557863725914323419136,false,108⟩,
  ⟨945870,4782969,10,244812499275713448193923840,1237940039285380274899124224,false,122⟩,
  ⟨2540193,4782969,11,41091198689844179572518650,77371252455336267181195264,false,112⟩,
  ⟨4134516,4782969,12,2090050505467383394778658,2417851639229258349412352,false,108⟩,
  ⟨1477311,1594323,13,1120199392176693134324361,1208925819614629174706176,false,114⟩,
  ⟨119184,4782969,14,246780433712342267172350452,9903520314283042199192993792,false,125⟩,
  ⟨1713507,4782969,3,1773976935903344833451671412,4951760157141521099596496896,false,119⟩,
  ⟨3307830,4782969,3,6849127309901037066634346314,9903520314283042199192993792,false,120⟩,
  ⟨650625,4782969,15,164449655730443286183596,1208925819614629174706176,false,109⟩,
  ⟨2244948,4782969,16,18157597725930229688074291,38685626227668133590597632,false,112⟩,
  ⟨3839271,4782969,3,3974759227966243099939003252,4951760157141521099596496896,false,119⟩,
  ⟨1182066,1594323,17,7170593923169650000956109,9671406556917033397649408,true,113⟩,
  ⟨296331,1594323,8,28087348131843199688121,151115727451828646838272,false,106⟩,
  ⟨827772,4782969,12,1673797488692325304196450,9671406556917033397649408,false,110⟩,
  ⟨2422095,4782969,3,1253785516628822127807059914,2475880078570760549798248448,false,118⟩,
  ⟨4016418,4782969,18,259884859519051122217476004,309485009821345068724781056,false,119⟩,
  ⟨1359213,1594323,6,128831166433062297580302,151115727451828646838272,false,106⟩,
  ⟨473478,531441,11,17233146053905810945338235,19342813113834066795298816,false,110⟩,
  ⟨20769,177147,16,8858611908538784389001,75557863725914323419136,false,103⟩,
  ⟨79818,1594323,11,7565459218631901969343,151115727451828646838272,false,103⟩,
  ⟨611259,1594323,7,3796983373446607727193901220,9903520314283042199192993792,true,128⟩,
  ⟨1142700,1594323,5,221817400360654847716401622,309485009821345068724781056,true,113⟩,
  ⟨256965,531441,5,2338185177808168155331597,4835703278458516698824704,true,107⟩,
  ⟨434112,531441,6,1011222085280684472731343084,1237940039285380274899124224,false,119⟩,
  ⟨138867,4782969,14,4600570581490186872235262105,158456325028528675187087900672,false,129⟩,
  ⟨1733190,4782969,7,1752299364959709023069193,4835703278458516698824704,true,117⟩,
  ⟨3327513,4782969,7,220476241201018607327254501491,316912650057057350374175801344,true,133⟩,
  ⟨670308,1594323,7,260236276382734839892195731,618970019642690137449562112,true,124⟩,
  ⟨1201749,4782969,1,38879968021969296031281863,154742504910672534362390528,false,119⟩,
  ⟨2796072,4782969,19,22615200748048368538019663,38685626227668133590597632,false,112⟩,
  ⟨4390395,4782969,12,1109700296581387908381835,1208925819614629174706176,false,107⟩,
  ⟨316014,531441,20,11501942168325346709694009,19342813113834066795298816,true,117⟩,
  ⟨493161,4782969,21,498598514988982471522014,4835703278458516698824704,true,110⟩,
  ⟨2087484,4782969,7,8441998431233952151187663,19342813113834066795298816,true,119⟩,
  ⟨3681807,14348907,22,4733277258082063807,18446744073709551616,true,94⟩,
  ⟨8464776,14348907,0,365145769774357772923586197,618970019642690137449562112,false,118⟩,
  ⟨13247745,43046721,0,190489703218418161802257917,618970019642690137449562112,false,118⟩,
  ⟨27596652,43046721,23,793626086198629748570890557,1237940039285380274899124224,false,121⟩,
  ⟨41945559,43046721,24,37696023936263224173039540,38685626227668133590597632,true,110⟩,
  ⟨1024602,1594323,14,397785169636665981547639705,618970019642690137449562112,false,121⟩,
  ⟨1556043,1594323,25,4608982158794881393667,4722366482869645213696,false,99⟩,
  ⟨40452,59049,26,828188644814738042240813,1208925819614629174706176,false,114⟩,
  ⟨7647,19683,27,14333788098749761013,36893488147419103232,true,91⟩,
  ⟨14208,59049,28,8877205827074265141,36893488147419103232,false,99⟩,
  ⟨33891,59049,29,21175035209547299551,36893488147419103232,true,91⟩,
  ⟨53574,177147,30,1428175555926200915737,4722366482869645213696,true,98⟩,
  ⟨112623,1594323,0,22386754352199436453590089893,316912650057057350374175801344,false,127⟩,
  ⟨644064,1594323,16,244186981909215075006443,604462909807314587353088,false,106⟩,
  ⟨1175505,1594323,5,58415463597559417509093584854,79228162514264337593543950336,true,121⟩,
  ⟨289770,1594323,13,3515580506909534223473377,19342813113834066795298816,false,118⟩,
  ⟨821211,1594323,31,155674763721680570133952,302231454903657293676544,false,113⟩,
  ⟨1352652,4782969,32,22406197588603670191680975956,79228162514264337593543950336,false,123⟩,
  ⟨2946975,4782969,3,47671469817732860731961723,77371252455336267181195264,false,113⟩,
  ⟨4541298,4782969,24,1175390196845519196677764287,1237940039285380274899124224,true,115⟩,
  ⟨466917,1594323,6,5532013636720906554530,18889465931478580854784,false,103⟩,
  ⟨998358,1594323,15,11828502280547100172792,18889465931478580854784,false,103⟩,
  ⟨1529799,4782969,0,395946468406576060630158557,1237940039285380274899124224,false,119⟩,
  ⟨3124122,4782969,7,202148287042092371399135673,309485009821345068724781056,true,123⟩,
  ⟨4718445,4782969,17,2442479655860325821125830128,2475880078570760549798248448,true,121⟩,
  ⟨171672,177147,33,35753280295619513475,36893488147419103232,false,99⟩,
  ⟨3273,19683,34,6135235177101071405,36893488147419103232,true,91⟩,
  ⟨9834,59049,3,393238710604247590756,2361183241434822606848,false,98⟩,
  ⟨29517,177147,35,1536848686305366918,9223372036854775808,true,92⟩,
  ⟨88566,531441,36,51576584893123707242440654,309485009821345068724781056,false,125⟩,
  ⟨265713,1594323,37,3148157853873129546794,18889465931478580854784,true,106⟩,
  ⟨797154,1594323,38,151114343963189170640891,302231454903657293676544,false,105⟩,
  ⟨1328595,1594323,39,251858162264408268533072,302231454903657293676544,false,104⟩,
  ⟨442860,1594323,3,335807193716172421517722,1208925819614629174706176,false,107⟩,
  ⟨974301,1594323,3,1477564933842097626172916,2417851639229258349412352,false,108⟩,
  ⟨1505742,1594323,40,142719717515740650581899,151115727451828646838272,true,106⟩,
  ⟨147615,177147,10,251847094355292458954026,302231454903657293676544,false,110⟩,
  ⟨49200,531441,41,54648913098910999870,590295810358705651712,false,103⟩,
  ⟨226347,531441,42,502828366436959100881,1180591620717411303424,false,94⟩,
  ⟨403494,531441,43,896358906676096202022,1180591620717411303424,false,94⟩,
  ⟨108249,177147,44,11542784301321649605785,18889465931478580854784,true,111⟩,
  ⟨167298,531441,3,380571156163153988779670,1208925819614629174706176,false,107⟩,
  ⟨344445,531441,41,195886607342007595087099,302231454903657293676544,false,112⟩,
  ⟨521592,1594323,45,1582028936763875695889495,4835703278458516698824704,true,105⟩,
  ⟨1053033,1594323,46,3193930029583381262164396,4835703278458516698824704,true,105⟩,
  ⟨1584474,1594323,47,1173298613867892292099,1180591620717411303424,false,94⟩,
  ⟨16395,531441,48,18210900113805712727,590295810358705651712,false,104⟩,
  ⟨193542,531441,49,214976170233374263297,590295810358705651712,false,102⟩,
  ⟨370689,531441,50,26351452182588340087594,37778931862957161709568,false,107⟩,
  ⟨75444,177147,7,16089470109503084080169,37778931862957161709568,true,110⟩,
  ⟨134493,177147,51,448163240580554239323,590295810358705651712,false,98⟩,
  ⟨36078,531441,14,20517738447292869126615,302231454903657293676544,false,110⟩,
  ⟨213225,531441,0,7578847296781997938674,18889465931478580854784,false,103⟩,
  ⟨390372,531441,3,888021500198924259643986,1208925819614629174706176,false,107⟩,
  ⟨95127,531441,0,3381188200897868859833,18889465931478580854784,false,103⟩,
  ⟨272274,4782969,24,70470692188426239840502979,1237940039285380274899124224,true,115⟩,
  ⟨1866597,4782969,7,483117371950219664806877572,1237940039285380274899124224,true,125⟩,
  ⟨3460920,4782969,5,13996313308000204527706926,19342813113834066795298816,true,109⟩,
  ⟨803715,1594323,24,2437729516902625564405795,4835703278458516698824704,true,107⟩,
  ⟨1335156,1594323,13,15818869569227074729221,18889465931478580854784,false,108⟩,
  ⟨449421,1594323,7,681564394178144260111251,2417851639229258349412352,true,116⟩,
  ⟨980862,4782969,52,495838313529299014416231,2417851639229258349412352,false,107⟩,
  ⟨2575185,4782969,50,10664254340620712325559826908,19807040628566084398385987584,false,126⟩,
  ⟨4169508,4782969,14,35361999292025665792044669740697,40564819207303340847894502572032,false,137⟩,
  ⟨1512303,4782969,7,1528976991331766550924111,4835703278458516698824704,true,117⟩,
  ⟨3106626,4782969,32,12563512336605088468796052,19342813113834066795298816,false,111⟩,
  ⟨4700949,4782969,50,2376389588485388841736952,2417851639229258349412352,false,113⟩,
  ⟨154176,4782969,6,19952135732665215291866939,618970019642690137449562112,false,118⟩,
  ⟨1748499,4782969,8,226275475613561927775054310,618970019642690137449562112,false,118⟩,
  ⟨3342822,4782969,15,432598815494458640258241681,618970019642690137449562112,false,118⟩,
  ⟨685617,1594323,50,8123161226772838084679,18889465931478580854784,false,106⟩,
  ⟨1217058,4782969,3,2580496858916394712224984524751,10141204801825835211973625643008,false,130⟩,
  ⟨2811381,4782969,14,5960898459525006449549526405753,10141204801825835211973625643008,false,135⟩,
  ⟨4405704,4782969,7,1113569743649198792800186,1208925819614629174706176,true,115⟩,
  ⟨331323,1594323,14,1004928545507509505494776,4835703278458516698824704,false,114⟩,
  ⟨862764,1594323,53,20443981549429805248200,37778931862957161709568,false,104⟩,
  ⟨1394205,4782969,7,1443406756231345711119216275,4951760157141521099596496896,true,127⟩,
  ⟨2988528,4782969,54,12085912012806716449159044,19342813113834066795298816,false,119⟩,
  ⟨4582851,4782969,55,2316689548010592339282326,2417851639229258349412352,false,115⟩,
  ⟨508470,531441,1,9253373458684068165518461,9671406556917033397649408,false,115⟩,
  ⟨55761,177147,14,6088607238972904960680244,19342813113834066795298816,false,116⟩,
  ⟨114810,177147,3,12536211610250927225779850,19342813113834066795298816,false,111⟩,
  ⟨173859,177147,14,1158680174653866546073,1180591620717411303424,false,102⟩,
  ⟨5460,19683,56,10234511637925416209,36893488147419103232,true,91⟩,
  ⟨12021,177147,17,164075500123648095538800,2417851639229258349412352,true,111⟩,
  ⟨71070,177147,57,62081666978137656235266622,154742504910672534362390528,false,126⟩,
  ⟨130119,177147,24,887988296471576830906850,1208925819614629174706176,true,105⟩,
  ⟨31704,59049,58,19808609722605851284,36893488147419103232,true,91⟩,
  ⟨51387,177147,59,10702146368359628564,36893488147419103232,true,91⟩,
  ⟨110436,177147,13,188415801350821175095979,302231454903657293676544,false,112⟩,
  ⟨169485,177147,7,74024862630922309884970659,77371252455336267181195264,true,121⟩,
  ⟨18582,59049,60,11610056800957161676,36893488147419103232,true,91⟩,
  ⟨38265,59049,14,3060209431479065099217,4722366482869645213696,false,104⟩,
  ⟨57948,59049,3,4634331592435613503783,4722366482869645213696,false,99⟩,
  ⟨1821,19683,12,27964461084854023881058,302231454903657293676544,false,105⟩,
  ⟨8382,19683,49,16088534923259140221654,37778931862957161709568,false,108⟩,
  ⟨14943,177147,61,49794292032832512947,590295810358705651712,false,101⟩,
  ⟨73992,1594323,62,1795391940579972899863398,38685626227668133590597632,false,107⟩,
  ⟨605433,1594323,19,7345300341568008715031491,19342813113834066795298816,false,111⟩,
  ⟨1136874,1594323,7,882745901622145982728378483,1237940039285380274899124224,true,125⟩,
  ⟨251139,531441,52,36562769128591926459581055,77371252455336267181195264,false,112⟩,
  ⟨428286,531441,63,15222945950611331914057,18889465931478580854784,false,102⟩,
  ⟨133041,177147,14,907929256492993769655409,1208925819614629174706176,false,112⟩,
  ⟨34626,177147,12,3780860818424529872653919,19342813113834066795298816,false,111⟩,
  ⟨93675,177147,3,81827721517620417102028079,154742504910672534362390528,false,114⟩,
  ⟨152724,177147,0,33352139121961148805705420,38685626227668133590597632,false,114⟩,
  ⟨54309,59049,64,67864177042204329997,73786976294838206464,false,96⟩,
  ⟨4008,531441,65,17808372063636301073,2361183241434822606848,false,100⟩,
  ⟨181155,531441,66,25755822481341136107413,75557863725914323419136,false,102⟩,
  ⟨358302,531441,1,104328759412010824868769438,154742504910672534362390528,false,119⟩,
  ⟨63057,177147,67,210121549167295776375,590295810358705651712,false,99⟩,
  ⟨122106,177147,24,52081512868718633849195,75557863725914323419136,true,101⟩,
  ⟨23691,531441,50,107785833705358325981724,2417851639229258349412352,false,113⟩,
  ⟨200838,531441,68,3654945520460444436476700,9671406556917033397649408,false,118⟩,
  ⟨377985,531441,2,13757495412198911138052955,19342813113834066795298816,false,110⟩,
  ⟨82740,177147,69,4411359560647764691728,9444732965739290427392,false,100⟩,
  ⟨141789,177147,0,3779801941280430750429,4722366482869645213696,false,101⟩,
  ⟨43374,59049,16,227330950369021147772541035,309485009821345068724781056,false,115⟩,
  ⟨10569,177147,70,18032172461460683822659,302231454903657293676544,false,102⟩,
  ⟨69618,177147,71,118775990762679781714840,302231454903657293676544,false,102⟩,
  ⟨128667,177147,72,107187406769481874808,147573952589676412928,false,101⟩,
  ⟨30252,177147,73,403230040847919659791,2361183241434822606848,false,102⟩,
  ⟨89301,177147,74,152357263529752814345567,302231454903657293676544,false,102⟩,
  ⟨148350,177147,75,506202163661943824475505,604462909807314587353088,true,107⟩,
  ⟨49935,177147,76,85194717995606749084089,302231454903657293676544,false,101⟩,
  ⟨108984,177147,6,12185667914748778707438471185,19807040628566084398385987584,false,123⟩,
  ⟨168033,177147,77,559926473824306532945,590295810358705651712,false,99⟩,
  ⟨17130,177147,78,1826620628155314252056,18889465931478580854784,false,100⟩,
  ⟨76179,177147,79,4159031947254532029602748,9671406556917033397649408,true,116⟩,
  ⟨135228,531441,6,9843778843858057549536064,38685626227668133590597632,false,114⟩,
  ⟨312375,531441,8,22738987586414102079735275,38685626227668133590597632,false,114⟩,
  ⟨489522,531441,15,35634196328970146609934486,38685626227668133590597632,false,114⟩,
  ⟨36813,177147,80,122670318003043087232,590295810358705651712,false,99⟩,
  ⟨95862,177147,81,1277742352490446551216,2361183241434822606848,false,104⟩,
  ⟨154911,531441,64,43016738186848349030,147573952589676412928,false,97⟩,
  ⟨332058,531441,82,47210524526971129177044,75557863725914323419136,false,111⟩,
  ⟨509205,531441,16,37066997300365262668846214,38685626227668133590597632,false,112⟩,
  ⟨56496,531441,83,62752913792077534696,590295810358705651712,false,99⟩,
  ⟨233643,531441,84,259518183911646085267,590295810358705651712,false,99⟩,
  ⟨410790,531441,85,1868937027711855148393191,2417851639229258349412352,false,114⟩,
  ⟨115545,531441,78,131421529257233460791024,604462909807314587353088,false,105⟩,
  ⟨292692,531441,86,10403411433114739267980,18889465931478580854784,false,105⟩,
  ⟨469839,4782969,50,59377422495789983595523,604462909807314587353088,false,111⟩,
  ⟨2064162,14348907,87,173910039398818786253260,1208925819614629174706176,true,112⟩,
  ⟨6847131,14348907,88,18460330003318245690303489,38685626227668133590597632,true,113⟩,
  ⟨11630100,14348907,89,62711077491748580441005513,77371252455336267181195264,false,108⟩,
  ⟨3658485,4782969,90,30300746265438871562764505190,39614081257132168796771975168,false,127⟩,
  ⟨1001280,4782969,24,1086970048650921757624394244188707,5192296858534827628530496329220096,true,137⟩,
  ⟨2595603,4782969,24,343961873554996455949038057155,633825300114114700748351602688,true,124⟩,
  ⟨4189926,4782969,25,271111803512223969497962266,309485009821345068724781056,true,115⟩,
  ⟨1532721,43046721,91,5509760385822780134924372,154742504910672534362390528,true,117⟩,
  ⟨15881628,43046721,48,456724762848375666045770048,1237940039285380274899124224,false,125⟩,
  ⟨30230535,129140163,21,2318323846960450909365719343,9903520314283042199192993792,true,121⟩,
  ⟨73277256,129140163,92,44955978280438386472773735269,79228162514264337593543950336,false,130⟩,
  ⟨116323977,129140163,88,8920670723149145708827715205,9903520314283042199192993792,true,121⟩,
  ⟨6315690,14348907,25,34055058063846259262785034,77371252455336267181195264,false,113⟩,
  ⟨11098659,129140163,41,1662374320804398564532874,19342813113834066795298816,false,118⟩,
  ⟨54145380,129140163,8,4152309090346199464771829471,9903520314283042199192993792,false,122⟩,
  ⟨97192101,129140163,15,7453482528440546864502827402,9903520314283042199192993792,false,122⟩,
  ⟨25447566,43046721,3,91477818669529743669585813,154742504910672534362390528,true,114⟩,
  ⟨39796473,43046721,24,2343872981233728254613629528515,2535301200456458802993406410752,true,126⟩,
  ⟨3127044,4782969,2,3161521201332162479222392,4835703278458516698824704,false,108⟩,
  ⟨4721367,4782969,50,1193355573537917011374322,1208925819614629174706176,false,112⟩,
  ⟨174594,531441,93,193929760538456568410,590295810358705651712,false,99⟩,
  ⟨351741,531441,25,50008963924227215229604,75557863725914323419136,false,103⟩,
  ⟨528888,531441,94,587460300777593669551,590295810358705651712,false,99⟩,
  ⟨6195,59049,95,30965822467122424851,295147905179352825856,false,99⟩,
  ⟨25878,59049,96,264905641015104921879363,604462909807314587353088,false,99⟩,
  ⟨45561,177147,97,4974861627920459921746438,19342813113834066795298816,false,118⟩,
  ⟨104610,177147,98,356952062474952568338937,604462909807314587353088,false,99⟩,
  ⟨163659,531441,99,186146566359130254707767,604462909807314587353088,false,117⟩,
  ⟨340806,1594323,100,258422801974378966994725,1208925819614629174706176,false,108⟩,
  ⟨872247,1594323,12,2583586231168966244388,4722366482869645213696,false,99⟩,
  ⟨1403688,4782969,51,11353315716097405334743510,38685626227668133590597632,false,114⟩,
  ⟨2998011,4782969,3,1551905565353820791356333940,2475880078570760549798248448,false,118⟩,
  ⟨4592334,4782969,101,297149865609675955161135426,309485009821345068724781056,false,106⟩,
  ⟨517953,531441,3,18851898866048212680846434,19342813113834066795298816,false,111⟩,
  ⟨12756,59049,5,133714483145536298348990398,618970019642690137449562112,false,114⟩,
  ⟨32439,531441,102,1153014536629343705349,18889465931478580854784,false,112⟩,
  ⟨209586,531441,103,7449503180455537323611,18889465931478580854784,false,112⟩,
  ⟨386733,531441,104,13745991824281730941872,18889465931478580854784,false,112⟩,
  ⟨91488,531441,105,812961021142852061192,4722366482869645213696,false,108⟩,
  ⟨268635,1594323,106,3182777576132533954343,18889465931478580854784,false,104⟩,
  ⟨800076,1594323,31,2426692152309434258586953,4835703278458516698824704,false,117⟩,
  ⟨1331517,1594323,1,16154372980515759299447414,19342813113834066795298816,true,116⟩,
  ⟨445782,531441,26,495150667881993608790,590295810358705651712,false,103⟩,
  ⟨150537,177147,3,4109317349770347098258614,4835703278458516698824704,false,109⟩,
  ⟨52122,177147,14,11115746315660191310940,37778931862957161709568,false,107⟩,
  ⟨111171,531441,107,493931741735678719738,2361183241434822606848,false,96⟩,
  ⟨288318,531441,108,1280992822213952922021,2361183241434822606848,false,96⟩,
  ⟨465465,531441,109,517013475673056781076,590295810358705651712,false,102⟩,
  ⟨170220,177147,3,36301700890964965783986,37778931862957161709568,false,102⟩,
  ⟨19317,531441,110,5364124768906218983,147573952589676412928,false,96⟩,
  ⟨196464,531441,111,223459091655878068741908,604462909807314587353088,false,109⟩,
  ⟨373611,531441,57,26559170516144766532890,37778931862957161709568,false,114⟩,
  ⟨78366,531441,65,21761230612203598197,147573952589676412928,false,96⟩,
  ⟨255513,1594323,100,774991032506731024008966,4835703278458516698824704,false,110⟩,
  ⟨786954,1594323,1,596723031331559147570967,1208925819614629174706176,false,112⟩,
  ⟨1318395,1594323,112,122033484440482853898,147573952589676412928,false,96⟩,
  ⟨432660,531441,48,480575462687951493933,590295810358705651712,false,104⟩,
  ⟨137415,177147,113,29305602397824750652585,37778931862957161709568,true,103⟩,
  ⟨39000,531441,114,22179485115744280689015,302231454903657293676544,false,105⟩,
  ⟨216147,531441,115,3841353231780105580662,9444732965739290427392,false,104⟩,
  ⟨393294,1594323,116,74555707239394158824459,302231454903657293676544,false,105⟩,
  ⟨924735,1594323,117,43824881385153314179159,75557863725914323419136,false,94⟩,
  ⟨1456176,1594323,26,70667096023509082779858436,77371252455336267181195264,false,120⟩,
  ⟨98049,177147,3,20910284206056492494895,37778931862957161709568,false,102⟩,
  ⟨157098,531441,30,44671015324945172975234,151115727451828646838272,false,103⟩,
  ⟨334245,531441,118,760343395804437775370599,1208925819614629174706176,true,115⟩,
  ⟨511392,531441,119,1163318669009314166939324,1208925819614629174706176,true,115⟩,
  ⟨58683,59049,120,586639031919760984557,590295810358705651712,true,91⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1086_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.split (.leaf 3) (.split (.leaf 4) (.leaf 5) (.leaf 6)) (.split (.leaf 7) (.leaf 8) (.leaf 9))) (.leaf 10) (.split (.leaf 11) (.split (.leaf 12) (.leaf 13) (.leaf 14)) (.leaf 15))) (.split (.split (.split (.leaf 16) (.leaf 17) (.leaf 18)) (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.leaf 22)) (.split (.leaf 23) (.split (.leaf 24) (.leaf 25) (.leaf 26)) (.leaf 27)) (.leaf 28))) (.split (.leaf 29) (.split (.split (.leaf 30) (.leaf 31) (.leaf 32)) (.leaf 33) (.leaf 34)) (.split (.split (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.leaf 38) (.split (.leaf 39) (.leaf 40) (.leaf 41))) (.leaf 42) (.split (.split (.leaf 43) (.leaf 44) (.split (.leaf 45) (.leaf 46) (.split (.leaf 47) (.leaf 48) (.leaf 49)))) (.leaf 50) (.leaf 51)))) (.leaf 52)) (.leaf 53) (.split (.leaf 54) (.leaf 55) (.split (.leaf 56) (.split (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.split (.leaf 60) (.leaf 61) (.split (.leaf 62) (.leaf 63) (.leaf 64))) (.split (.leaf 65) (.leaf 66) (.split (.leaf 67) (.leaf 68) (.leaf 69)))) (.leaf 70)))) (.split (.leaf 71) (.split (.leaf 72) (.split (.leaf 73) (.split (.leaf 74) (.split (.leaf 75) (.leaf 76) (.leaf 77)) (.split (.leaf 78) (.leaf 79) (.leaf 80))) (.leaf 81)) (.split (.split (.leaf 82) (.leaf 83) (.leaf 84)) (.leaf 85) (.split (.leaf 86) (.leaf 87) (.split (.leaf 88) (.leaf 89) (.leaf 90))))) (.split (.split (.split (.leaf 91) (.leaf 92) (.leaf 93)) (.leaf 94) (.leaf 95)) (.split (.split (.leaf 96) (.leaf 97) (.leaf 98)) (.split (.leaf 99) (.split (.split (.leaf 100) (.leaf 101) (.leaf 102)) (.leaf 103) (.leaf 104)) (.split (.leaf 105) (.split (.leaf 106) (.leaf 107) (.leaf 108)) (.split (.leaf 109) (.leaf 110) (.leaf 111)))) (.split (.split (.split (.leaf 112) (.leaf 113) (.leaf 114)) (.leaf 115) (.split (.leaf 116) (.leaf 117) (.leaf 118))) (.split (.leaf 119) (.leaf 120) (.split (.leaf 121) (.leaf 122) (.leaf 123))) (.leaf 124))) (.split (.leaf 125) (.leaf 126) (.leaf 127)))) (.split (.leaf 128) (.split (.split (.leaf 129) (.leaf 130) (.leaf 131)) (.leaf 132) (.split (.leaf 133) (.leaf 134) (.leaf 135))) (.split (.leaf 136) (.leaf 137) (.leaf 138))))
theorem sector1086_2187 : Span 1086 2187 := section_paid cover1086_2187 paths (by decide +kernel)
private def cover1821_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 139) (.leaf 140) (.split (.split (.leaf 141) (.split (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.leaf 145) (.leaf 146)) (.leaf 147)) (.split (.leaf 148) (.leaf 149) (.leaf 150)) (.leaf 151))) (.split (.split (.split (.split (.leaf 152) (.leaf 153) (.leaf 154)) (.leaf 155) (.leaf 156)) (.split (.split (.leaf 157) (.leaf 158) (.leaf 159)) (.leaf 160) (.leaf 161)) (.leaf 162)) (.split (.split (.leaf 163) (.leaf 164) (.leaf 165)) (.split (.leaf 166) (.leaf 167) (.leaf 168)) (.split (.leaf 169) (.leaf 170) (.leaf 171))) (.split (.split (.leaf 172) (.leaf 173) (.split (.leaf 174) (.leaf 175) (.leaf 176))) (.split (.leaf 177) (.leaf 178) (.split (.leaf 179) (.leaf 180) (.leaf 181))) (.split (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.split (.leaf 185) (.leaf 186) (.split (.split (.leaf 187) (.split (.leaf 188) (.leaf 189) (.leaf 190)) (.leaf 191)) (.split (.leaf 192) (.leaf 193) (.leaf 194)) (.split (.split (.split (.leaf 195) (.leaf 196) (.split (.leaf 197) (.leaf 198) (.leaf 199))) (.leaf 200) (.split (.split (.leaf 201) (.leaf 202) (.leaf 203)) (.leaf 204) (.leaf 205))) (.leaf 206) (.leaf 207)))) (.split (.leaf 208) (.leaf 209) (.leaf 210))))) (.split (.split (.leaf 211) (.leaf 212) (.split (.leaf 213) (.leaf 214) (.split (.leaf 215) (.split (.leaf 216) (.leaf 217) (.split (.leaf 218) (.leaf 219) (.leaf 220))) (.leaf 221)))) (.split (.leaf 222) (.split (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.split (.leaf 226) (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.leaf 230)) (.leaf 231)) (.split (.leaf 232) (.split (.leaf 233) (.leaf 234) (.leaf 235)) (.leaf 236))) (.split (.split (.split (.leaf 237) (.leaf 238) (.leaf 239)) (.split (.leaf 240) (.split (.leaf 241) (.leaf 242) (.leaf 243)) (.leaf 244)) (.leaf 245)) (.split (.split (.leaf 246) (.leaf 247) (.split (.leaf 248) (.leaf 249) (.leaf 250))) (.leaf 251) (.split (.leaf 252) (.leaf 253) (.leaf 254))) (.leaf 255))))
theorem sector1821_2187 : Span 1821 2187 := section_paid cover1821_2187 paths (by decide +kernel)
#print axioms sector1086_2187
end CollatzConjecture.Row314Shared32DirectPage0926
