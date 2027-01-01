import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C64
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C78
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C83
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34C85
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F23
import Collatz.Community.Ledger.Row314Common34F34
import Collatz.Community.Ledger.Row314Common34F46
import Collatz.Community.Ledger.Row314Exact30ComplementWallet009
import Collatz.Community.Ledger.Row314Exact30ComplementWallet060
import Collatz.Community.Ledger.Row314Exact30ComplementWallet062
import Collatz.Community.Ledger.Row314Exact30ComplementWallet080
import Collatz.Community.Ledger.Row314Exact30ComplementWallet086
import Collatz.Community.Ledger.Row314Exact30ComplementWallet160
import Collatz.Community.Ledger.Row314Exact30PositiveWallet021
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314Shared32DirectPage0295
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(12143404306,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry956 k⟩
private def p1 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p2 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p3 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p4 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p5 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p6 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p7 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p8 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p9 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p10 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p11 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p12 : Price := ⟨(392316562,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry227 k⟩
private def p13 : Price := ⟨(2204255890,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry307 k⟩
private def p14 : Price := ⟨(54784605606706,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1104 k⟩
private def p15 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p16 : Price := ⟨(6509607634,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1817 k⟩
private def p17 : Price := ⟨(4818878002,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet106 k⟩
private def p18 : Price := ⟨(5762536210,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry34 k⟩
private def p19 : Price := ⟨(64896054994,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray518 k⟩
private def p20 : Price := ⟨(17282917389106,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1930 k⟩
private def p21 : Price := ⟨(21409511122,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3843 k⟩
private def p22 : Price := ⟨(13602260242,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2096 k⟩
private def p23 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p24 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p25 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p26 : Price := ⟨(28970190226,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry41 k⟩
private def p27 : Price := ⟨(35365765570354,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet131 k⟩
private def p28 : Price := ⟨(83484000658,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry472 k⟩
private def p29 : Price := ⟨(42931149202,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry462 k⟩
private def p30 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p31 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p32 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p33 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p34 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p35 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p36 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p37 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p38 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p39 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p40 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p41 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p42 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p43 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p44 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p45 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p46 : Price := ⟨(32997606706,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet262 k⟩
private def p47 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p48 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p49 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p50 : Price := ⟨(1926209419570,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1498 k⟩
private def p51 : Price := ⟨(54437004946,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2750 k⟩
private def p52 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p53 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p54 : Price := ⟨(26857713226546,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray231 k⟩
private def p55 : Price := ⟨(16962108576562,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1485 k⟩
private def p56 : Price := ⟨(7066503926578,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1486 k⟩
private def p57 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p58 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p59 : Price := ⟨(2703173266,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry468 k⟩
private def p60 : Price := ⟨(71521441426,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1177 k⟩
private def p61 : Price := ⟨(994498716466,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet282 k⟩
private def p62 : Price := ⟨(35222155282,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry232 k⟩
private def p63 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p64 : Price := ⟨(34680407698,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry916 k⟩
private def p65 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p66 : Price := ⟨(20184893074,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry1 k⟩
private def p67 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p68 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p69 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p70 : Price := ⟨(17597563282,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry258 k⟩
private def p71 : Price := ⟨(9375378130,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry311 k⟩
private def p72 : Price := ⟨(4175917714,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry141 k⟩
private def p73 : Price := ⟨(27426055864114,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet391 k⟩
private def p74 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p75 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p76 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p77 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p78 : Price := ⟨(12243140775730,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet550 k⟩
private def p79 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p80 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p81 : Price := ⟨(1675193388850,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet270 k⟩
private def p82 : Price := ⟨(73332703954,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry116 k⟩
private def p83 : Price := ⟨(42216800050,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet372 k⟩
private def p84 : Price := ⟨(98697727378,220150628352),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1462 k⟩
private def p85 : Price := ⟨(294156082,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet216 k⟩
private def p86 : Price := ⟨(23751140626,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2074 k⟩
private def p87 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p88 : Price := ⟨(2334888612658,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet614 k⟩
private def p89 : Price := ⟨(22126097912626,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet615 k⟩
private def p90 : Price := ⟨(4562328277810,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet608 k⟩
private def p91 : Price := ⟨(2088427115314,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet606 k⟩
private def p92 : Price := ⟨(15731157394,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry499 k⟩
private def p93 : Price := ⟨(66082819474,73383542784),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2658 k⟩
private def p94 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p95 : Price := ⟨(41621638546,73383542784),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry183 k⟩
private def p96 : Price := ⟨(138206532754,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry18 k⟩
private def p97 : Price := ⟨(215515944082,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry320 k⟩
private def p98 : Price := ⟨(33684735250,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry339 k⟩
private def p99 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p100 : Price := ⟨(3791472274,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry106 k⟩
private def p101 : Price := ⟨(7415350930,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry255 k⟩
private def p102 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p103 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p104 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p105 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p106 : Price := ⟨(99603697042,220150628352),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2085 k⟩
private def p107 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p108 : Price := ⟨(2666778418,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet225 k⟩
private def p109 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p110 : Price := ⟨(214237057330,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet190 k⟩
private def p111 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p112 : Price := ⟨(3577456018,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2702 k⟩
private def p113 : Price := ⟨(719350354,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry940 k⟩
private def p114 : Price := ⟨(27198932626,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2497 k⟩
private def p115 : Price := ⟨(446905810,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry475 k⟩
private def p116 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p117 : Price := ⟨(4972708882,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry92 k⟩
private def p118 : Price := ⟨(20789905042,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry130 k⟩
private def p119 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p120 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p121 : Price := ⟨(34894095634,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1166 k⟩
private def p122 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p123 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p124 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p125 : Price := ⟨(37945820818,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1665 k⟩
private def p126 : Price := ⟨(5539488300082,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet739 k⟩
private def p127 : Price := ⟨(485582482,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry99 k⟩
private def p128 : Price := ⟨(938567314,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry201 k⟩
private def p129 : Price := ⟨(787572370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry98 k⟩
private def p130 : Price := ⟨(1622501074,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1545 k⟩
private def p131 : Price := ⟨(4642399954,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry234 k⟩
private def p132 : Price := ⟨(2830460626,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2079 k⟩
private def p133 : Price := ⟨(36936512146,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry757 k⟩
private def p134 : Price := ⟨(39270972466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet267 k⟩
private def p135 : Price := ⟨(4038420178,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2348 k⟩
private def p136 : Price := ⟨(48775982482,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry339 k⟩
private def p137 : Price := ⟨(10181292562,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry103 k⟩
private def p138 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138]
private def entries : Array Entry := #[
  ⟨1874,19683,0,112415130331987706042,1180591620717411303424,false,103⟩,
  ⟨8435,59049,1,21587015277701325106500,151115727451828646838272,false,95⟩,
  ⟨28118,59049,2,4497432776769429628286,9444732965739290427392,false,98⟩,
  ⟨47801,59049,3,122330833578920422998681,151115727451828646838272,false,95⟩,
  ⟨14996,59049,4,38377651661237841421859,151115727451828646838272,false,99⟩,
  ⟨34679,177147,5,115559323973759622874,590295810358705651712,true,104⟩,
  ⟨93728,531441,6,6662924673991001033506,37778931862957161709568,false,101⟩,
  ⟨270875,531441,5,19718043608722829588507183,38685626227668133590597632,true,120⟩,
  ⟨448022,1594323,7,21742168234185916079139230,77371252455336267181195264,false,113⟩,
  ⟨979463,1594323,8,362644849542984048000,590295810358705651712,false,103⟩,
  ⟨1510904,1594323,5,143208990633613465234249,151115727451828646838272,true,112⟩,
  ⟨152777,177147,9,32581751309625390337040,37778931862957161709568,false,103⟩,
  ⟨54362,177147,3,23186911660409489885673,75557863725914323419136,false,94⟩,
  ⟨113411,177147,10,386982929885714114869749,604462909807314587353088,false,113⟩,
  ⟨172460,177147,1,73558820811019038831764,75557863725914323419136,false,94⟩,
  ⟨4061,177147,11,108263100923718551002,4722366482869645213696,true,98⟩,
  ⟨63110,177147,7,430690627041348340625412,1208925819614629174706176,false,107⟩,
  ⟨122159,1594323,12,185259088943605496043139,2417851639229258349412352,false,106⟩,
  ⟨653600,1594323,13,991209635353358279180589,2417851639229258349412352,false,106⟩,
  ⟨1185041,1594323,14,3510078480006076293589,4722366482869645213696,false,113⟩,
  ⟨299306,531441,15,85107988327535579454178,151115727451828646838272,true,103⟩,
  ⟨476453,1594323,16,22050764563500183658,73786976294838206464,false,94⟩,
  ⟨1007894,1594323,17,191063749953315850159028,302231454903657293676544,true,107⟩,
  ⟨1539335,1594323,18,2279746626988554281650,2361183241434822606848,false,104⟩,
  ⟨23744,1594323,19,17170423391635055,1152921504606846976,true,89⟩,
  ⟨555185,1594323,20,26311235442698969470125,75557863725914323419136,true,117⟩,
  ⟨1086626,1594323,21,785784759796199706,1152921504606846976,true,89⟩,
  ⟨200891,531441,7,58494560619494112182855062,154742504910672534362390528,false,114⟩,
  ⟨378038,531441,22,52488038821086068298,73786976294838206464,false,99⟩,
  ⟨82793,177147,23,70626964763705058893540,151115727451828646838272,false,101⟩,
  ⟨141842,177147,24,241997747828629215679260,302231454903657293676544,false,113⟩,
  ⟨43427,531441,25,1580616191856299787213255,19342813113834066795298816,false,116⟩,
  ⟨220574,531441,26,31360236574743445516847,75557863725914323419136,false,107⟩,
  ⟨397721,1594323,27,18848730383349406663297,75557863725914323419136,false,117⟩,
  ⟨929162,1594323,28,43002622029935723765,73786976294838206464,false,96⟩,
  ⟨1460603,1594323,29,69220639533958955609388,75557863725914323419136,false,110⟩,
  ⟨102476,177147,30,1432249977196405968222682168,2475880078570760549798248448,false,123⟩,
  ⟨161525,531441,31,1435307398935949209947,4722366482869645213696,true,104⟩,
  ⟨338672,4782969,32,5350096995364440203578,75557863725914323419136,false,105⟩,
  ⟨1932995,4782969,33,30536051570669214676623,75557863725914323419136,false,105⟩,
  ⟨3527318,4782969,34,55722006145973989149669,75557863725914323419136,false,105⟩,
  ⟨870113,1594323,35,2639119715929478085362044,4835703278458516698824704,false,125⟩,
  ⟨1401554,1594323,36,265688800546811478227303,302231454903657293676544,false,113⟩,
  ⟨515819,531441,7,4693556962149423123536404,4835703278458516698824704,false,109⟩,
  ⟨10622,4782969,30,85914529413415497360171,38685626227668133590597632,false,117⟩,
  ⟨1604945,4782969,37,103848986175755680220474986,309485009821345068724781056,true,120⟩,
  ⟨3199268,4782969,38,105989455931496466668579179512,158456325028528675187087900672,false,131⟩,
  ⟨542063,43046721,15,31925625331520952905041720070,2535301200456458802993406410752,false,127⟩,
  ⟨14890970,43046721,2,836397195323633086429762,2417851639229258349412352,true,106⟩,
  ⟨29239877,43046721,11,26908225400559794086989229421,39614081257132168796771975168,false,121⟩,
  ⟨5325032,14348907,39,7178323945211149544115142,19342813113834066795298816,false,113⟩,
  ⟨10108001,14348907,7,3406482079122292952303688,4835703278458516698824704,false,109⟩,
  ⟨2136386,4782969,40,17279526186154808204292463,38685626227668133590597632,false,114⟩,
  ⟨3730709,4782969,2,965591517718747287503733590,1237940039285380274899124224,true,115⟩,
  ⟨1073504,4782969,36,2119804774849636682330,9444732965739290427392,false,108⟩,
  ⟨2667827,4782969,41,5268049096762733491461,9444732965739290427392,false,102⟩,
  ⟨4262150,4782969,42,275785102743169607289797966,309485009821345068724781056,false,122⟩,
  ⟨187769,531441,43,6674042728162492190644,18889465931478580854784,false,111⟩,
  ⟨364916,4782969,44,23612131777629180921457846,309485009821345068724781056,false,115⟩,
  ⟨1959239,4782969,45,3868829398134690465180,9444732965739290427392,false,105⟩,
  ⟨3553562,4782969,25,459870943317051786809289943,618970019642690137449562112,false,121⟩,
  ⟨896357,1594323,46,5437439539791746843936473,9671406556917033397649408,false,115⟩,
  ⟨1427798,1594323,47,138579867606892127623776963,154742504910672534362390528,true,112⟩,
  ⟨69671,4782969,25,1127029706423575033994358,77371252455336267181195264,true,118⟩,
  ⟨1663994,4782969,48,26286569522984046967180,75557863725914323419136,false,111⟩,
  ⟨3258317,4782969,49,6588483084580969144348898,9671406556917033397649408,false,109⟩,
  ⟨601112,1594323,50,28487799418342591955450,75557863725914323419136,true,114⟩,
  ⟨1132553,1594323,51,419326203075370050222,590295810358705651712,false,99⟩,
  ⟨246818,4782969,52,998157912303451787954092,19342813113834066795298816,false,119⟩,
  ⟨1841141,4782969,53,116340035680960532078961,302231454903657293676544,false,112⟩,
  ⟨3435464,4782969,6,3556701863644031057447249480,4951760157141521099596496896,false,118⟩,
  ⟨778259,1594323,9,75536624865507021031695274,154742504910672534362390528,false,115⟩,
  ⟨1309700,1594323,11,62069072185415624586177,75557863725914323419136,false,102⟩,
  ⟨423965,1594323,54,642959399250378681528604,2417851639229258349412352,false,121⟩,
  ⟨955406,1594323,55,1448909945660131464666055,2417851639229258349412352,false,121⟩,
  ⟨1486847,1594323,56,2254860492069884247803506,2417851639229258349412352,false,121⟩,
  ⟨128720,531441,57,2287606590110213825612,9444732965739290427392,false,106⟩,
  ⟨305867,531441,58,43486807296186485077942,75557863725914323419136,false,99⟩,
  ⟨483014,1594323,59,366254729981286717605257,1208925819614629174706176,false,106⟩,
  ⟨1014455,1594323,60,3004804699945949645210,4722366482869645213696,false,105⟩,
  ⟨1545896,1594323,61,2344410552782079001485445,2417851639229258349412352,false,120⟩,
  ⟨30305,59049,2,1270674280002732788247943630,2475880078570760549798248448,true,116⟩,
  ⟨49988,59049,2,1023421698987460760830413,1208925819614629174706176,true,105⟩,
  ⟨17183,59049,45,180119676746752055406526233,618970019642690137449562112,false,121⟩,
  ⟨36866,177147,62,491387706283122721213,2361183241434822606848,false,103⟩,
  ⟨95915,177147,7,10227590294091175387972,18889465931478580854784,false,101⟩,
  ⟨154964,531441,63,88128421002225968033247,302231454903657293676544,false,105⟩,
  ⟨332111,1594323,64,3934838318821772206779,18889465931478580854784,true,103⟩,
  ⟨863552,1594323,65,1309609851218939625605263,2417851639229258349412352,true,108⟩,
  ⟨1394993,1594323,66,16527815606474159443302,18889465931478580854784,true,103⟩,
  ⟨509258,531441,67,289616057604664163817610,302231454903657293676544,false,105⟩,
  ⟨56549,4782969,68,1786646280950235943446,151115727451828646838272,false,104⟩,
  ⟨1650872,4782969,45,53410360761917219726885550,154742504910672534362390528,false,119⟩,
  ⟨3245195,4782969,69,205060929164338667671255,302231454903657293676544,true,110⟩,
  ⟨587990,1594323,34,445854783947682054211441,1208925819614629174706176,false,109⟩,
  ⟨1119431,4782969,30,1158935971365626464638518922,4951760157141521099596496896,false,124⟩,
  ⟨2713754,4782969,5,175595168150800010281501055,309485009821345068724781056,true,123⟩,
  ⟨4308077,4782969,25,1141788008821753309278596692734,1267650600228229401496703205376,false,132⟩,
  ⟨233696,531441,70,16612931419790418109277,37778931862957161709568,false,106⟩,
  ⟨410843,531441,71,29205908707442805345799,37778931862957161709568,false,105⟩,
  ⟨115598,531441,72,501563307374399411,2305843009213693952,false,93⟩,
  ⟨292745,1594323,38,931050059117395370339331049165,5070602400912917605986812821504,false,136⟩,
  ⟨824186,1594323,7,9764920396438618149614,18889465931478580854784,false,101⟩,
  ⟨1355627,1594323,73,4015352260066202941968,4722366482869645213696,false,112⟩,
  ⟨469892,1594323,74,356304723235487300529502,1208925819614629174706176,false,105⟩,
  ⟨1001333,1594323,75,759279996440363692098227,1208925819614629174706176,false,105⟩,
  ⟨1532774,1594323,52,37192168628647682677342484,38685626227668133590597632,false,120⟩,
  ⟨174647,4782969,7,90405254113280284210964116,2475880078570760549798248448,false,118⟩,
  ⟨1768970,4782969,76,111779615922469132585902,302231454903657293676544,false,111⟩,
  ⟨3363293,4782969,77,27202999580632093501194736,38685626227668133590597632,false,112⟩,
  ⟨706088,4782969,38,5710985009705352617529385,38685626227668133590597632,false,119⟩,
  ⟨2300411,4782969,78,36340222172385541304157,75557863725914323419136,false,116⟩,
  ⟨3894734,4782969,33,31501402494817441677927795,38685626227668133590597632,false,114⟩,
  ⟨1237529,4782969,79,78198343155396099955175,302231454903657293676544,false,110⟩,
  ⟨2831852,4782969,80,183236773331573962595693332,309485009821345068724781056,false,120⟩,
  ⟨4426175,4782969,5,146636002955275427244690959251,158456325028528675187087900672,true,132⟩,
  ⟨351794,4782969,7,1456836130260541695850071742,19807040628566084398385987584,false,121⟩,
  ⟨1946117,4782969,7,1007397875806154561914018478,2475880078570760549798248448,false,118⟩,
  ⟨3540440,4782969,7,114543202208108838240422996,154742504910672534362390528,false,114⟩,
  ⟨883235,1594323,49,85725431773205624117284975,154742504910672534362390528,false,113⟩,
  ⟨1414676,4782969,45,45768755581143267412693625,154742504910672534362390528,false,119⟩,
  ⟨3008999,4782969,7,389398362205469782133962718,618970019642690137449562112,false,116⟩,
  ⟨4603322,4782969,7,148930425521591623654287311,154742504910672534362390528,false,114⟩,
  ⟨528941,1594323,81,3208638028732677418963774,9671406556917033397649408,false,123⟩,
  ⟨1060382,1594323,82,6281679896847352101087,9444732965739290427392,false,107⟩,
  ⟨1591823,1594323,38,38624969600042798736253005,38685626227668133590597632,false,119⟩,
  ⟨6248,59049,47,31980272966378306002755,302231454903657293676544,true,103⟩,
  ⟨25931,531441,11,1843390156494408387429,37778931862957161709568,false,101⟩,
  ⟨203078,531441,83,3609091861036698905988,9444732965739290427392,false,107⟩,
  ⟨380225,1594323,2,590465045447730415981363670,2475880078570760549798248448,true,116⟩,
  ⟨911666,1594323,84,2700344858114847690418,4722366482869645213696,false,97⟩,
  ⟨1443107,1594323,85,267154188691962255936,295147905179352825856,false,94⟩,
  ⟨84980,1594323,43,64437858692037732973552,1208925819614629174706176,false,117⟩,
  ⟨616421,1594323,86,456458136618080199748,1180591620717411303424,false,103⟩,
  ⟨1147862,1594323,31,27199637659430953628468,37778931862957161709568,false,107⟩,
  ⟨262127,1594323,87,6211342180010308234264,37778931862957161709568,true,110⟩,
  ⟨793568,1594323,88,18804319467662695470787,37778931862957161709568,true,115⟩,
  ⟨1325009,1594323,89,31397296755315082707309,37778931862957161709568,true,115⟩,
  ⟨439274,1594323,90,2664704326628975952154959,9671406556917033397649408,false,121⟩,
  ⟨970715,1594323,91,5888506512267987084704762,9671406556917033397649408,false,121⟩,
  ⟨1502156,1594323,92,284759646809593694289204,302231454903657293676544,false,107⟩,
  ⟨144029,531441,93,1279838543532833318138,4722366482869645213696,false,97⟩,
  ⟨321176,531441,94,365306970174640860506146,604462909807314587353088,false,113⟩,
  ⟨498323,531441,95,4428082865445930127269,4722366482869645213696,false,97⟩,
  ⟨45614,177147,5,9727829565367354241129,37778931862957161709568,true,110⟩,
  ⟨104663,1594323,96,4960179300671053661700,75557863725914323419136,false,109⟩,
  ⟨636104,1594323,97,30146133875975828134745,75557863725914323419136,false,109⟩,
  ⟨1167545,1594323,8,27666044225640301303895,37778931862957161709568,false,109⟩,
  ⟨281810,531441,98,20033246238658967729073,37778931862957161709568,false,108⟩,
  ⟨458957,531441,99,254892371299307460668,295147905179352825856,false,100⟩,
  ⟨163712,1594323,100,15517237395854279428522,151115727451828646838272,false,104⟩,
  ⟨695153,1594323,57,16472286636615957093653,37778931862957161709568,false,108⟩,
  ⟨1226594,1594323,101,116261055697073377320703,151115727451828646838272,false,104⟩,
  ⟨340859,531441,30,24230905334543096807914,37778931862957161709568,false,107⟩,
  ⟨518006,4782969,40,16366170054309104019749,151115727451828646838272,false,106⟩,
  ⟨2112329,4782969,9,4271237069114793789813716,9671406556917033397649408,false,111⟩,
  ⟨3706652,4782969,5,1873759813688451230590879,2417851639229258349412352,true,116⟩,
  ⟨1049447,1594323,102,97139081360875840825,147573952589676412928,false,101⟩,
  ⟨1580888,4782969,5,49947442821382136650476,151115727451828646838272,true,112⟩,
  ⟨3175211,4782969,40,410908065677277944203540876,618970019642690137449562112,false,118⟩,
  ⟨4769534,4782969,7,1234462811116349313373456495,1237940039285380274899124224,false,117⟩,
  ⟨12809,4782969,2,103603430294836683272669,38685626227668133590597632,true,110⟩,
  ⟨1607132,4782969,103,3249703043212720303367968,9671406556917033397649408,false,118⟩,
  ⟨3201455,4782969,77,6473505228851731435917771,9671406556917033397649408,false,110⟩,
  ⟨544250,1594323,65,52824076133762218320068685,154742504910672534362390528,false,114⟩,
  ⟨1075691,1594323,25,104404911103986396440865528,154742504910672534362390528,false,119⟩,
  ⟨189956,531441,104,884968935373412779497807380,2475880078570760549798248448,false,126⟩,
  ⟨367103,531441,104,104386126397521950038484,151115727451828646838272,false,112⟩,
  ⟨71858,531441,68,5230833786838878326186908,38685626227668133590597632,false,112⟩,
  ⟨249005,1594323,30,188812943014530446420688,1208925819614629174706176,false,112⟩,
  ⟨780446,4782969,47,206844973536826914850524392803,1267650600228229401496703205376,true,125⟩,
  ⟨2374769,4782969,45,19207616382229717468752900,38685626227668133590597632,false,117⟩,
  ⟨3969092,4782969,105,15675207580461797851050,18889465931478580854784,false,108⟩,
  ⟨1311887,1594323,47,16298205010727456433080589795,19807040628566084398385987584,true,119⟩,
  ⟨426152,1594323,7,5170208545325161231097582,19342813113834066795298816,false,111⟩,
  ⟨957593,1594323,65,92942503332825467969577336,154742504910672534362390528,false,114⟩,
  ⟨1489034,4782969,7,49330632807440945865514438046,158456325028528675187087900672,false,124⟩,
  ⟨3083357,4782969,7,25537351954237626065302600306,39614081257132168796771975168,false,122⟩,
  ⟨4677680,4782969,32,75668058020732452469192539,77371252455336267181195264,false,115⟩,
  ⟨130907,531441,7,4764618350512113251460066,19342813113834066795298816,false,111⟩,
  ⟨308054,531441,69,87595490013985433723121,151115727451828646838272,true,109⟩,
  ⟨485201,531441,15,2207478386633519722707256,2417851639229258349412352,false,107⟩,
  ⟨32492,531441,77,9022643448061547120,147573952589676412928,false,94⟩,
  ⟨209639,4782969,11,6782418038490973661584050,154742504910672534362390528,false,113⟩,
  ⟨1803962,4782969,7,911925828261174246599702,2417851639229258349412352,false,108⟩,
  ⟨3398285,4782969,5,13743010997367416237897216,19342813113834066795298816,true,119⟩,
  ⟨741080,1594323,106,2195071078054721042039,4722366482869645213696,false,97⟩,
  ⟨1272521,4782969,7,658714261631580145207159522,2475880078570760549798248448,false,118⟩,
  ⟨2866844,4782969,40,11593809540274742149530681,19342813113834066795298816,false,113⟩,
  ⟨4461167,4782969,107,18041413911552764414630209,19342813113834066795298816,false,116⟩,
  ⟨386786,531441,103,107405278507845822405,147573952589676412928,false,102⟩,
  ⟨91541,531441,108,426472624526975640646277508,2475880078570760549798248448,true,120⟩,
  ⟨268688,531441,109,4889710875197509728824324,9671406556917033397649408,true,113⟩,
  ⟨445835,1594323,110,41267461450381067206,147573952589676412928,false,102⟩,
  ⟨977276,4782969,2,126470539504025274730833822,618970019642690137449562112,false,114⟩,
  ⟨2571599,4782969,111,42597616561270014363394748635,79228162514264337593543950336,false,123⟩,
  ⟨4165922,4782969,7,269558609632909349848601972,309485009821345068724781056,false,115⟩,
  ⟨1508717,1594323,112,143001698826409310711838,151115727451828646838272,false,106⟩,
  ⟨150590,531441,68,171281838631552227528570,604462909807314587353088,true,106⟩,
  ⟨327737,531441,113,5824523050531100364265,9444732965739290427392,false,102⟩,
  ⟨504884,531441,69,143564277959107154774334,151115727451828646838272,false,109⟩,
  ⟨52175,59049,45,17091147669496930202742133,19342813113834066795298816,false,116⟩,
  ⟨19370,19683,30,76141684608402717130908088,77371252455336267181195264,false,118⟩,
  ⟨229,59049,7,75080166046839028486514,19342813113834066795298816,false,111⟩,
  ⟨19912,1594323,114,1887350849920388105783,151115727451828646838272,false,108⟩,
  ⟨551353,1594323,2,3266203750033121065741,9444732965739290427392,true,98⟩,
  ⟨1082794,1594323,115,6568394825672927103869701,9671406556917033397649408,false,109⟩,
  ⟨197059,531441,8,437765325784146197370,1180591620717411303424,false,104⟩,
  ⟨374206,531441,116,425623483403921048838123,604462909807314587353088,true,112⟩,
  ⟨78961,177147,117,33679033399946520949069,75557863725914323419136,false,106⟩,
  ⟨138010,177147,118,459882718556650745484,590295810358705651712,false,95⟩,
  ⟨39595,59049,5,791643610144218967204,1180591620717411303424,true,105⟩,
  ⟨6790,59049,119,4344300045194361556354,37778931862957161709568,false,107⟩,
  ⟨26473,59049,120,270996437325547980686038,604462909807314587353088,false,110⟩,
  ⟨46156,177147,121,4806356546305197921,18446744073709551616,false,97⟩,
  ⟨105205,177147,41,358982327911766921274496,604462909807314587353088,false,108⟩,
  ⟨164254,177147,122,17514686391068909908085,18889465931478580854784,false,99⟩,
  ⟨13351,19683,45,205007019385883775244633,302231454903657293676544,false,110⟩,
  ⟨2416,1594323,6,28627049035893990811,18889465931478580854784,false,100⟩,
  ⟨533857,1594323,6,13264729025517112753541224040,39614081257132168796771975168,false,121⟩,
  ⟨1065298,4782969,45,17646281851929668234976811332,79228162514264337593543950336,false,128⟩,
  ⟨2659621,4782969,30,10755778651534288924029496,19342813113834066795298816,false,116⟩,
  ⟨4253944,4782969,36,8808132107679903328834097199,9903520314283042199192993792,false,128⟩,
  ⟨179563,4782969,7,5809374814147812093218543,154742504910672534362390528,false,114⟩,
  ⟨1773886,4782969,123,448361013940406173546986,1208925819614629174706176,false,119⟩,
  ⟨3368209,4782969,124,53208517946580160319732,75557863725914323419136,false,107⟩,
  ⟨711004,4782969,45,736095567068454553604830148,4951760157141521099596496896,false,124⟩,
  ⟨2305327,4782969,2,1165372210017396608139790,2417851639229258349412352,true,106⟩,
  ⟨3899650,4782969,25,2067081730643354600107944361799,2535301200456458802993406410752,false,133⟩,
  ⟨1242445,1594323,125,117763471077042766134032,151115727451828646838272,false,106⟩,
  ⟨356710,531441,111,3245787759298577717492655,4835703278458516698824704,false,109⟩,
  ⟨61465,531441,126,1092355347524873255926,9444732965739290427392,false,113⟩,
  ⟨238612,531441,38,542796757688060168327269,1208925819614629174706176,false,114⟩,
  ⟨415759,531441,2,1983427706131183692459164876118,2535301200456458802993406410752,true,126⟩,
  ⟨120514,531441,7,1096586302205903629125780,4835703278458516698824704,false,109⟩,
  ⟨297661,1594323,127,1805658263350272796933996,9671406556917033397649408,false,107⟩,
  ⟨829102,1594323,45,40235683591914271435870503,77371252455336267181195264,false,118⟩,
  ⟨1360543,1594323,128,8253262634628295062033601,9671406556917033397649408,false,107⟩,
  ⟨474808,1594323,79,1474692603851064238652046861,4951760157141521099596496896,false,124⟩,
  ⟨1006249,1594323,129,6104061177535620973667066,9671406556917033397649408,false,107⟩,
  ⟨1537690,1594323,7,9327863363174632106216662,9671406556917033397649408,false,110⟩,
  ⟨22099,531441,3,12869484485373189907629577,309485009821345068724781056,false,106⟩,
  ⟨199246,531441,130,226623348487932707322703,604462909807314587353088,false,105⟩,
  ⟨376393,531441,1,219192824366269902390816948,309485009821345068724781056,false,106⟩,
  ⟨81148,531441,131,92298257419640576799794,604462909807314587353088,false,105⟩,
  ⟨258295,1594323,132,97928631340692924194719,604462909807314587353088,false,105⟩,
  ⟨789736,1594323,7,38325282296720783357320650,77371252455336267181195264,false,113⟩,
  ⟨1321177,1594323,133,978327938565565069850,1180591620717411303424,true,103⟩,
  ⟨435442,531441,7,253580047679752687804682270,309485009821345068724781056,false,115⟩,
  ⟨140197,531441,134,1245787523076458141103,4722366482869645213696,false,105⟩,
  ⟨317344,531441,135,360948439556224837845611,604462909807314587353088,false,105⟩,
  ⟨494491,531441,136,274626990311847184389,295147905179352825856,false,101⟩,
  ⟨41782,59049,109,855418087143777599258541,1208925819614629174706176,true,110⟩,
  ⟨8977,19683,137,538454975983350429621,1180591620717411303424,false,100⟩,
  ⟨15538,19683,5,15269650697789235704023119,19342813113834066795298816,true,119⟩,
  ⟨4603,6561,138,6626430779774216692664,9444732965739290427392,false,100⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1874_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 0) (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.split (.leaf 4) (.split (.leaf 5) (.split (.leaf 6) (.leaf 7) (.split (.leaf 8) (.leaf 9) (.leaf 10))) (.leaf 11)) (.split (.leaf 12) (.leaf 13) (.leaf 14)))) (.split (.split (.split (.leaf 15) (.leaf 16) (.split (.split (.leaf 17) (.leaf 18) (.leaf 19)) (.leaf 20) (.split (.leaf 21) (.leaf 22) (.leaf 23)))) (.split (.split (.split (.leaf 24) (.leaf 25) (.leaf 26)) (.leaf 27) (.leaf 28)) (.leaf 29) (.leaf 30)) (.split (.split (.leaf 31) (.leaf 32) (.split (.leaf 33) (.leaf 34) (.leaf 35))) (.leaf 36) (.split (.leaf 37) (.split (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.leaf 41) (.leaf 42)) (.leaf 43)))) (.split (.split (.split (.split (.split (.leaf 44) (.leaf 45) (.leaf 46)) (.split (.split (.split (.leaf 47) (.leaf 48) (.leaf 49)) (.leaf 50) (.leaf 51)) (.leaf 52) (.leaf 53)) (.split (.leaf 54) (.leaf 55) (.leaf 56))) (.leaf 57) (.split (.split (.leaf 58) (.leaf 59) (.leaf 60)) (.leaf 61) (.leaf 62))) (.split (.split (.split (.leaf 63) (.leaf 64) (.leaf 65)) (.leaf 66) (.leaf 67)) (.split (.split (.leaf 68) (.leaf 69) (.leaf 70)) (.leaf 71) (.leaf 72)) (.split (.leaf 73) (.leaf 74) (.leaf 75))) (.split (.leaf 76) (.leaf 77) (.split (.leaf 78) (.leaf 79) (.leaf 80)))) (.leaf 81) (.leaf 82)) (.split (.leaf 83) (.split (.leaf 84) (.leaf 85) (.split (.leaf 86) (.split (.leaf 87) (.leaf 88) (.leaf 89)) (.leaf 90))) (.split (.split (.split (.split (.leaf 91) (.leaf 92) (.leaf 93)) (.leaf 94) (.split (.leaf 95) (.leaf 96) (.leaf 97))) (.leaf 98) (.leaf 99)) (.split (.leaf 100) (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.split (.leaf 104) (.leaf 105) (.leaf 106))) (.split (.split (.split (.leaf 107) (.leaf 108) (.leaf 109)) (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.split (.leaf 113) (.leaf 114) (.leaf 115))) (.split (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.leaf 119) (.split (.leaf 120) (.leaf 121) (.leaf 122))) (.split (.leaf 123) (.leaf 124) (.leaf 125)))))) (.split (.split (.leaf 126) (.split (.split (.leaf 127) (.leaf 128) (.split (.leaf 129) (.leaf 130) (.leaf 131))) (.split (.split (.leaf 132) (.leaf 133) (.leaf 134)) (.split (.leaf 135) (.leaf 136) (.leaf 137)) (.split (.leaf 138) (.leaf 139) (.leaf 140))) (.split (.leaf 141) (.leaf 142) (.leaf 143))) (.split (.leaf 144) (.split (.split (.leaf 145) (.leaf 146) (.leaf 147)) (.leaf 148) (.leaf 149)) (.split (.split (.leaf 150) (.leaf 151) (.leaf 152)) (.leaf 153) (.split (.split (.leaf 154) (.leaf 155) (.leaf 156)) (.leaf 157) (.split (.leaf 158) (.leaf 159) (.leaf 160)))))) (.split (.split (.split (.split (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.leaf 164) (.leaf 165)) (.leaf 166) (.leaf 167)) (.split (.leaf 168) (.split (.leaf 169) (.split (.leaf 170) (.leaf 171) (.leaf 172)) (.leaf 173)) (.split (.leaf 174) (.leaf 175) (.split (.leaf 176) (.leaf 177) (.leaf 178)))) (.split (.leaf 179) (.leaf 180) (.leaf 181))) (.split (.split (.leaf 182) (.split (.split (.leaf 183) (.leaf 184) (.leaf 185)) (.leaf 186) (.split (.leaf 187) (.leaf 188) (.leaf 189))) (.leaf 190)) (.split (.leaf 191) (.leaf 192) (.split (.leaf 193) (.split (.leaf 194) (.leaf 195) (.leaf 196)) (.leaf 197))) (.split (.leaf 198) (.leaf 199) (.leaf 200))) (.leaf 201)) (.leaf 202)))
theorem sector1874_2187 : Span 1874 2187 := section_paid cover1874_2187 paths (by decide +kernel)
private def cover229_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 203) (.split (.split (.split (.leaf 204) (.leaf 205) (.leaf 206)) (.leaf 207) (.leaf 208)) (.leaf 209) (.leaf 210)) (.leaf 211)) (.split (.leaf 212) (.leaf 213) (.split (.leaf 214) (.leaf 215) (.leaf 216))) (.leaf 217)) (.split (.split (.split (.split (.split (.leaf 218) (.leaf 219) (.split (.leaf 220) (.leaf 221) (.leaf 222))) (.split (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.split (.leaf 226) (.leaf 227) (.leaf 228)) (.leaf 229)) (.leaf 230)) (.split (.leaf 231) (.leaf 232) (.leaf 233)) (.split (.leaf 234) (.split (.leaf 235) (.leaf 236) (.leaf 237)) (.split (.leaf 238) (.leaf 239) (.leaf 240)))) (.split (.split (.leaf 241) (.leaf 242) (.leaf 243)) (.split (.leaf 244) (.split (.leaf 245) (.leaf 246) (.leaf 247)) (.leaf 248)) (.split (.leaf 249) (.leaf 250) (.leaf 251))) (.leaf 252)) (.leaf 253) (.leaf 254)) (.leaf 255))
theorem sector229_2187 : Span 229 2187 := section_paid cover229_2187 paths (by decide +kernel)
#print axioms sector1874_2187
end CollatzConjecture.Row314Shared32DirectPage0295
