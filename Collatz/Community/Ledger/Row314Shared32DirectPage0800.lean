import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13Last32And33Prices
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C25
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C47
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C80
import Collatz.Community.Ledger.Row314Common34C89
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F30
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Common34F44
import Collatz.Community.Ledger.Row314Exact30ComplementWallet012
import Collatz.Community.Ledger.Row314Exact30ComplementWallet019
import Collatz.Community.Ledger.Row314Exact30ComplementWallet020
import Collatz.Community.Ledger.Row314Exact30ComplementWallet027
import Collatz.Community.Ledger.Row314Exact30PositiveWallet012
import Collatz.Community.Ledger.Row314Exact30PositiveWallet013
import Collatz.Community.Ledger.Row314Exact62Wallet05
import Collatz.Community.Ledger.Row314Exact62Wallet10
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry022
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
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314Shared32DirectPage0800
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(3598055230463794,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet82 k⟩
private def p1 : Price := ⟨(1625682723051826,2533274790395904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray330 k⟩
private def p2 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p3 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p4 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p5 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p6 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p7 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p8 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p9 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p10 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p11 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p12 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p13 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p14 : Price := ⟨(25319354713138,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet985 k⟩
private def p15 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p16 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p17 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p18 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p19 : Price := ⟨(116718659218,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1258 k⟩
private def p20 : Price := ⟨(58736600722,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1520 k⟩
private def p21 : Price := ⟨(20081895058,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1326 k⟩
private def p22 : Price := ⟨(106126380946,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry362 k⟩
private def p23 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p24 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p25 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p26 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p27 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p28 : Price := ⟨(20750233618,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray487 k⟩
private def p29 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p30 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p31 : Price := ⟨(3029483314,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 k⟩
private def p32 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p33 : Price := ⟨(106480311058,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry43 k⟩
private def p34 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p35 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p36 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p37 : Price := ⟨(628798426930,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet123 k⟩
private def p38 : Price := ⟨(319560781618,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet262 k⟩
private def p39 : Price := ⟨(10323136306,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet261 k⟩
private def p40 : Price := ⟨(6988763026,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2855 k⟩
private def p41 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p42 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p43 : Price := ⟨(28760910130,695784701952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet283 k⟩
private def p44 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p45 : Price := ⟨(2021832690305842,2533274790395904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray334 k⟩
private def p46 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p47 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p48 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p49 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p50 : Price := ⟨(12412746802,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet338 k⟩
private def p51 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p52 : Price := ⟨(91759883986,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2395 k⟩
private def p53 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p54 : Price := ⟨(579024061682482,1266637395197952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray291 k⟩
private def p55 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p56 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p57 : Price := ⟨(135769113298,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry809 k⟩
private def p58 : Price := ⟨(1468362619954,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet354 k⟩
private def p59 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p60 : Price := ⟨(57515983570,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2580 k⟩
private def p61 : Price := ⟨(17597563282,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry258 k⟩
private def p62 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p63 : Price := ⟨(115821130258,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray457 k⟩
private def p64 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p65 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p66 : Price := ⟨(152455474,339738624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet401 k⟩
private def p67 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p68 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p69 : Price := ⟨(22787216146,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1227 k⟩
private def p70 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p71 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p72 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p73 : Price := ⟨(4525026706,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry234 k⟩
private def p74 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p75 : Price := ⟨(3503201589301042,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray298 k⟩
private def p76 : Price := ⟨(2236564194103090,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray288 k⟩
private def p77 : Price := ⟨(969926798905138,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray294 k⟩
private def p78 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p79 : Price := ⟨(123826578706,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry46 k⟩
private def p80 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p81 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p82 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p83 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p84 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p85 : Price := ⟨(9594160786,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry137 k⟩
private def p86 : Price := ⟨(5970282130,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry367 k⟩
private def p87 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p88 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p89 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p90 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p91 : Price := ⟨(687961663282,4174708211712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet185 k⟩
private def p92 : Price := ⟨(344234665497394,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1346 k⟩
private def p93 : Price := ⟨(185904991097650,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray654 k⟩
private def p94 : Price := ⟨(27575316697906,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1347 k⟩
private def p95 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p96 : Price := ⟨(9531049618,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry464 k⟩
private def p97 : Price := ⟨(160858433170,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2090 k⟩
private def p98 : Price := ⟨(102876374674,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2107 k⟩
private def p99 : Price := ⟨(33616273291570,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1433 k⟩
private def p100 : Price := ⟨(903873466162,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet364 k⟩
private def p101 : Price := ⟨(594635820850,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet45 k⟩
private def p102 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p103 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p104 : Price := ⟨(79824317842,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry80 k⟩
private def p105 : Price := ⟨(9324701074,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry203 k⟩
private def p106 : Price := ⟨(12243140775730,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet550 k⟩
private def p107 : Price := ⟨(58714438546,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1788 k⟩
private def p108 : Price := ⟨(18988377490,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry258 k⟩
private def p109 : Price := ⟨(276931334962,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet154 k⟩
private def p110 : Price := ⟨(122312512306,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet156 k⟩
private def p111 : Price := ⟨(431550157618,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet155 k⟩
private def p112 : Price := ⟨(71521441426,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1177 k⟩
private def p113 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p114 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p115 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p116 : Price := ⟨(822095506,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry147 k⟩
private def p117 : Price := ⟨(9412230610,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry65 k⟩
private def p118 : Price := ⟨(117847833490,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1277 k⟩
private def p119 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p120 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p121 : Price := ⟨(2444166802,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry416 k⟩
private def p122 : Price := ⟨(6068045458,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry443 k⟩
private def p123 : Price := ⟨(3959426962,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry170 k⟩
private def p124 : Price := ⟨(184374798130,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13Last32And33Prices.wallet132 k⟩
private def p125 : Price := ⟨(55578919474,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet645 k⟩
private def p126 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p127 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p128 : Price := ⟨(16048424242,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet260 k⟩
private def p129 : Price := ⟨(220604050,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry122 k⟩
private def p130 : Price := ⟨(447096466,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry216 k⟩
private def p131 : Price := ⟨(1353066130,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry979 k⟩
private def p132 : Price := ⟨(69609106,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry261 k⟩
private def p133 : Price := ⟨(296101522,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry287 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133]
private def entries : Array Entry := #[
  ⟨1542,1594323,0,36543874078140170397,37778931862957161709568,false,122⟩,
  ⟨532983,1594323,1,24667033519004936341,73786976294838206464,true,114⟩,
  ⟨1064424,1594323,2,403559975190126634295092,604462909807314587353088,false,106⟩,
  ⟨178689,1594323,3,138746362919723638759058125,1237940039285380274899124224,false,119⟩,
  ⟨710130,1594323,4,2153879072974676030177466,4835703278458516698824704,false,108⟩,
  ⟨1241571,4782969,5,627630027632363599408712,2417851639229258349412352,false,107⟩,
  ⟨2835894,4782969,6,1433580574042116382546177,2417851639229258349412352,false,106⟩,
  ⟨4430217,4782969,7,8958124481807476662734448,9671406556917033397649408,false,126⟩,
  ⟨355836,531441,8,3237835033285016957982580,4835703278458516698824704,true,109⟩,
  ⟨60591,1594323,9,735110949225565796699262,19342813113834066795298816,false,113⟩,
  ⟨592032,1594323,10,114923445128057408988781859,309485009821345068724781056,true,113⟩,
  ⟨1123473,1594323,11,872340460274023060921502640,1237940039285380274899124224,false,116⟩,
  ⟨237738,1594323,12,721078101579559971266421,4835703278458516698824704,false,114⟩,
  ⟨769179,1594323,13,2332979194399065537541322,4835703278458516698824704,false,109⟩,
  ⟨1300620,1594323,14,240776384717930365223,295147905179352825856,false,112⟩,
  ⟨414885,1594323,15,1258378465852728493358055,4835703278458516698824704,false,108⟩,
  ⟨946326,1594323,16,376213282314287062664214487510,633825300114114700748351602688,true,124⟩,
  ⟨1477767,1594323,17,1147438246781885344232419134,1237940039285380274899124224,false,122⟩,
  ⟨119640,4782969,15,3779977695112301630611,151115727451828646838272,false,103⟩,
  ⟨1713963,4782969,18,110903064260038349981085821,309485009821345068724781056,false,123⟩,
  ⟨3308286,4782969,8,53516183550121676555669874,77371252455336267181195264,false,113⟩,
  ⟨651081,4782969,13,20570614078648817945974,151115727451828646838272,false,104⟩,
  ⟨2245404,4782969,8,36322571893380283848737007,77371252455336267181195264,false,113⟩,
  ⟨3839727,4782969,15,124225978756984745818272025,154742504910672534362390528,false,113⟩,
  ⟨1182522,1594323,10,56041875693278001392007,75557863725914323419136,true,101⟩,
  ⟨296787,1594323,19,3516321183609177650899,18889465931478580854784,false,105⟩,
  ⟨828228,1594323,17,160773076212701122873933892,309485009821345068724781056,false,120⟩,
  ⟨1359669,1594323,20,16109298471261564887422,18889465931478580854784,false,105⟩,
  ⟨473934,1594323,21,5615150731551242190320,18889465931478580854784,false,105⟩,
  ⟨1005375,1594323,22,1488954921922179476072,2361183241434822606848,false,105⟩,
  ⟨1536816,1594323,23,2330640386458064566635826,2417851639229258349412352,false,115⟩,
  ⟨21225,177147,24,4635191257689487987120116,38685626227668133590597632,false,116⟩,
  ⟨80274,4782969,8,5194192592665342968094740,309485009821345068724781056,false,115⟩,
  ⟨1674597,4782969,16,13544482816639212401211054,38685626227668133590597632,true,110⟩,
  ⟨3268920,4782969,25,206560090306212944776640,302231454903657293676544,true,110⟩,
  ⟨611715,1594323,26,14843030964805548143234373,38685626227668133590597632,false,119⟩,
  ⟨1143156,1594323,27,108352498856881221380597,151115727451828646838272,false,112⟩,
  ⟨257421,531441,28,8935296730663564381,18446744073709551616,false,97⟩,
  ⟨434568,531441,29,31633884151860599899504863,38685626227668133590597632,false,120⟩,
  ⟨139323,531441,30,633866848808366188489826,2417851639229258349412352,false,113⟩,
  ⟨316470,4782969,15,83875442500457462155177330648,1267650600228229401496703205376,false,126⟩,
  ⟨1910793,4782969,31,965930256989543779984942,2417851639229258349412352,false,113⟩,
  ⟨3505116,4782969,32,113400371417554980039833182,154742504910672534362390528,false,114⟩,
  ⟨847911,4782969,15,3511336081132546112661987313,19807040628566084398385987584,false,120⟩,
  ⟨2442234,4782969,8,1264210369665155114015496030,2475880078570760549798248448,false,118⟩,
  ⟨4036557,4782969,8,1044751864594370981974123802,1237940039285380274899124224,false,117⟩,
  ⟨1379352,1594323,3,267755548743536455272624349,309485009821345068724781056,false,117⟩,
  ⟨493617,1594323,2,191638864352245056406603328,618970019642690137449562112,false,116⟩,
  ⟨1025058,1594323,8,6520212754155794741490228759006,10141204801825835211973625643008,false,130⟩,
  ⟨1556499,1594323,13,9441961626781851271452766,9671406556917033397649408,false,110⟩,
  ⟨40908,177147,33,17448426116943039382523,75557863725914323419136,false,108⟩,
  ⟨99957,1594323,34,19403380368383005061380277,309485009821345068724781056,false,114⟩,
  ⟨631398,4782969,15,5106877096201306720957249,38685626227668133590597632,false,111⟩,
  ⟨2225721,4782969,13,18434135898887527681184203034,39614081257132168796771975168,false,122⟩,
  ⟨3820044,4782969,35,494356713301014332501690809,618970019642690137449562112,false,124⟩,
  ⟨1162839,1594323,36,112863360124639858772283837,154742504910672534362390528,false,118⟩,
  ⟨277104,1594323,37,6566235801009007626372,37778931862957161709568,false,110⟩,
  ⟨808545,1594323,38,19159213088661394862895,37778931862957161709568,false,110⟩,
  ⟨1339986,1594323,39,31752190376313782099418,37778931862957161709568,false,110⟩,
  ⟨454251,531441,3,529066961972091455334657245,618970019642690137449562112,false,118⟩,
  ⟨159006,177147,17,17362005828493462612126033,19342813113834066795298816,false,116⟩,
  ⟨8103,59049,8,84940287115164281726329415,618970019642690137449562112,false,116⟩,
  ⟨27786,177147,40,23147553364122787651,147573952589676412928,false,99⟩,
  ⟨86835,177147,41,296300015181885134003607,604462909807314587353088,false,97⟩,
  ⟨145884,177147,42,497787651784323329787970,604462909807314587353088,false,97⟩,
  ⟨47469,59049,43,29658494405565125149,36893488147419103232,false,98⟩,
  ⟨14664,531441,44,66716464297799415171034,2417851639229258349412352,false,109⟩,
  ⟨191811,1594323,45,8877227892125978579,73786976294838206464,false,114⟩,
  ⟨723252,4782969,46,2924905466610498264640741,19342813113834066795298816,false,118⟩,
  ⟨2317575,4782969,47,149960157406216328475843216,309485009821345068724781056,true,110⟩,
  ⟨3911898,4782969,10,506243654693329369434878291,618970019642690137449562112,true,114⟩,
  ⟨1254693,1594323,8,121778566168876136472174706,154742504910672534362390528,false,114⟩,
  ⟨368958,1594323,48,69942398213221040893579,302231454903657293676544,false,116⟩,
  ⟨900399,1594323,10,1398261485686293616932958242,2475880078570760549798248448,true,116⟩,
  ⟨1431840,1594323,8,17371522228202191147388314,19342813113834066795298816,false,111⟩,
  ⟨73713,177147,49,8241970702771413226705344019,19807040628566084398385987584,true,129⟩,
  ⟨132762,531441,50,18875525892842748039458,75557863725914323419136,false,108⟩,
  ⟨309909,531441,17,1409967374980720720400117,2417851639229258349412352,false,113⟩,
  ⟨487056,1594323,51,5770619586954358082129,18889465931478580854784,false,99⟩,
  ⟨1018497,1594323,52,188548566105946120318,295147905179352825856,false,102⟩,
  ⟨1549938,1594323,53,18363596874606745318651,18889465931478580854784,false,99⟩,
  ⟨34347,177147,11,240025382415351043358163054,1237940039285380274899124224,false,116⟩,
  ⟨93396,177147,54,1215696450652823724,2305843009213693952,false,108⟩,
  ⟨152445,177147,16,65021895870296502276054,75557863725914323419136,true,101⟩,
  ⟨54030,177147,55,188787137834641092506802382,618970019642690137449562112,false,122⟩,
  ⟨113079,4782969,56,1829215174608971319398144,77371252455336267181195264,true,115⟩,
  ⟨1707402,4782969,24,6904908164930265094949134,19342813113834066795298816,false,115⟩,
  ⟨3301725,4782969,8,1750140523145892640856291396798,2535301200456458802993406410752,false,128⟩,
  ⟨644520,1594323,57,238632682868492149494,590295810358705651712,false,103⟩,
  ⟨1175961,1594323,58,27865468991235884804194,37778931862957161709568,false,113⟩,
  ⟨290226,531441,16,676053664905485294959707058,1237940039285380274899124224,true,115⟩,
  ⟨467373,1594323,56,1417578573785519166570419,4835703278458516698824704,false,111⟩,
  ⟨998814,1594323,59,3029479666605024732845320,4835703278458516698824704,false,111⟩,
  ⟨1530255,1594323,60,18130393591502071480938,18889465931478580854784,false,108⟩,
  ⟨172128,177147,61,9177151757758095054217,9444732965739290427392,false,104⟩,
  ⟨3729,19683,25,1832374501430651617555156,9671406556917033397649408,false,115⟩,
  ⟨10290,19683,10,158005521470926960940227,302231454903657293676544,true,103⟩,
  ⟨16851,59049,8,44159887321112927374158814,154742504910672534362390528,false,114⟩,
  ⟨36534,59049,35,2991897571604284546717052,4835703278458516698824704,false,117⟩,
  ⟨56217,59049,62,287737416526486882062004,302231454903657293676544,false,98⟩,
  ⟨5916,531441,34,1642848957190048026,147573952589676412928,false,93⟩,
  ⟨183063,531441,8,53303486958358689920345498,154742504910672534362390528,false,114⟩,
  ⟨360210,531441,63,1562898187765223801,2305843009213693952,false,95⟩,
  ⟨64965,177147,64,110837482294194752967600,302231454903657293676544,true,108⟩,
  ⟨124014,1594323,65,2938629174936303484164,37778931862957161709568,false,108⟩,
  ⟨655455,1594323,66,485362701955896585021,1180591620717411303424,false,92⟩,
  ⟨1186896,4782969,8,153597726721316607083640730,618970019642690137449562112,false,116⟩,
  ⟨2781219,4782969,8,11247533331319166236463414,19342813113834066795298816,true,111⟩,
  ⟨4375542,4782969,67,70780550810388754006251480,77371252455336267181195264,true,116⟩,
  ⟨301161,531441,68,685083673998761526048511,1208925819614629174706176,false,111⟩,
  ⟨478308,531441,10,17826757790984403642240896483,19807040628566084398385987584,true,119⟩,
  ⟨25599,59049,23,511815665156820559056,1180591620717411303424,false,104⟩,
  ⟨45282,59049,69,14146034459311838440,18446744073709551616,true,96⟩,
  ⟨12477,1594323,47,18922152517333332698420,2417851639229258349412352,true,103⟩,
  ⟨543918,4782969,10,35194568487555674275663843,309485009821345068724781056,true,113⟩,
  ⟨2138241,4782969,3,276712476856008061034510346,618970019642690137449562112,false,118⟩,
  ⟨3732564,4782969,70,943429329564267135776761,1208925819614629174706176,false,114⟩,
  ⟨1075359,4782969,71,543607748445612966324440,2417851639229258349412352,true,107⟩,
  ⟨2669682,4782969,10,1381947693931894527448976586,2475880078570760549798248448,true,116⟩,
  ⟨4264005,4782969,8,8828964213821925509526895070,9903520314283042199192993792,false,120⟩,
  ⟨189624,4782969,16,12269752945233817333087446,309485009821345068724781056,true,113⟩,
  ⟨1783947,4782969,10,901807991294391981052196,2417851639229258349412352,true,106⟩,
  ⟨3378270,4782969,72,853879268852072382094823,1208925819614629174706176,false,107⟩,
  ⟨721065,4782969,59,729015254042446917921123,4835703278458516698824704,false,111⟩,
  ⟨2315388,4782969,9,2340916346861952484196025,4835703278458516698824704,false,111⟩,
  ⟨3909711,4782969,56,3952817439681458050470926,4835703278458516698824704,false,111⟩,
  ⟨1252506,1594323,49,1899473427473423160019138,2417851639229258349412352,true,116⟩,
  ⟨366771,531441,32,13036465237277387221641,18889465931478580854784,false,101⟩,
  ⟨71526,177147,8,15994878673973293505301930399,39614081257132168796771975168,false,122⟩,
  ⟨130575,177147,17,29199572426350683104225922121,39614081257132168796771975168,false,127⟩,
  ⟨32160,59049,73,41151520761804773937337,75557863725914323419136,false,103⟩,
  ⟨51843,177147,74,10797115126482673894,36893488147419103232,true,100⟩,
  ⟨110892,531441,2,15766148784780430203274,75557863725914323419136,false,103⟩,
  ⟨288039,1594323,16,27956635893818166392368086,154742504910672534362390528,true,112⟩,
  ⟨819480,1594323,8,39768735432021172256584018,77371252455336267181195264,false,113⟩,
  ⟨1350921,4782969,24,699297631116088120714480088,2475880078570760549798248448,false,122⟩,
  ⟨2945244,4782969,8,762295495319837485323613850,1237940039285380274899124224,false,117⟩,
  ⟨4539567,4782969,8,150392598410448756517118680970,158456325028528675187087900672,false,124⟩,
  ⟨465186,1594323,32,2821890471909972443706475,9671406556917033397649408,true,110⟩,
  ⟨996627,4782969,46,128974776694378316293467269,618970019642690137449562112,false,123⟩,
  ⟨2590950,4782969,13,5239033071488672324635228,9671406556917033397649408,false,110⟩,
  ⟨4185273,4782969,49,528927203570480216074063,604462909807314587353088,true,114⟩,
  ⟨1528068,4782969,47,24718652915167985890149554,77371252455336267181195264,true,108⟩,
  ⟨3122391,4782969,16,103442576179773593498722244438,158456325028528675187087900672,true,122⟩,
  ⟨4716714,4782969,24,1192179498209252562671036,1208925819614629174706176,false,111⟩,
  ⟨169941,531441,75,737349456071432139,2305843009213693952,false,108⟩,
  ⟨347088,531441,76,1505963792475996790,2305843009213693952,false,108⟩,
  ⟨524235,531441,77,2274578128880561441,2305843009213693952,false,108⟩,
  ⟨19038,19683,78,570958227615662288013,590295810358705651712,false,89⟩,
  ⟨1098,177147,79,117103008249447326486,18889465931478580854784,false,108⟩,
  ⟨60147,177147,80,410469865732841020463870,1208925819614629174706176,false,103⟩,
  ⟨119196,177147,65,416483911136111314960689684,618970019642690137449562112,false,122⟩,
  ⟨20781,177147,81,70909841798128379709034,604462909807314587353088,false,103⟩,
  ⟨79830,177147,71,2179179827204532603947162,4835703278458516698824704,true,108⟩,
  ⟨138879,177147,82,473885115003004771277759,604462909807314587353088,false,103⟩,
  ⟨40464,177147,83,138072387332274444970488,604462909807314587353088,false,103⟩,
  ⟨99513,177147,84,339560023934712640754851,604462909807314587353088,false,103⟩,
  ⟨158562,531441,85,352244570662207575871,1180591620717411303424,false,97⟩,
  ⟨335709,531441,84,381836856781488474630766,604462909807314587353088,false,103⟩,
  ⟨512856,531441,86,1139305651140481778154,1180591620717411303424,false,97⟩,
  ⟨7659,531441,87,2230170576386645578074277,154742504910672534362390528,false,121⟩,
  ⟨184806,1594323,10,18367489893243161155881282531,158456325028528675187087900672,true,122⟩,
  ⟨716247,1594323,26,8689729602386806585885923,19342813113834066795298816,false,118⟩,
  ⟨1247688,1594323,70,7568666986832414425492761,9671406556917033397649408,false,117⟩,
  ⟨361953,531441,8,3293495016151093806864623,4835703278458516698824704,false,109⟩,
  ⟨66708,1594323,88,25898376310837384380009307,618970019642690137449562112,false,121⟩,
  ⟨598149,1594323,89,453558039436980657935930,1208925819614629174706176,false,119⟩,
  ⟨1129590,1594323,90,1713066625283714099009300,2417851639229258349412352,false,116⟩,
  ⟨243855,531441,8,17751154300838054101450845,38685626227668133590597632,false,112⟩,
  ⟨421002,1594323,8,41842501008580742665078186474,158456325028528675187087900672,false,124⟩,
  ⟨952443,1594323,46,23110663090354077407415931,38685626227668133590597632,false,119⟩,
  ⟨1483884,4782969,9,93765291231536775879206,302231454903657293676544,false,107⟩,
  ⟨3078207,4782969,56,194509109532755873771387,302231454903657293676544,false,107⟩,
  ⟨4672530,4782969,49,295252927833974971663567,302231454903657293676544,true,113⟩,
  ⟨125757,177147,91,3432880677175259155494308,4835703278458516698824704,false,116⟩,
  ⟨27342,59049,70,69973017732132801097137,151115727451828646838272,false,111⟩,
  ⟨47025,177147,10,10028743906895195836931,37778931862957161709568,false,100⟩,
  ⟨106074,531441,92,7363841534683458031,36893488147419103232,false,109⟩,
  ⟨283221,531441,93,19661670917156492442,36893488147419103232,false,109⟩,
  ⟨460368,531441,94,31959500299629526853,36893488147419103232,false,109⟩,
  ⟨165123,177147,17,281717587857599762479841,302231454903657293676544,false,110⟩,
  ⟨14220,59049,95,2329071677763825181850042,9671406556917033397649408,true,113⟩,
  ⟨33903,59049,8,347054616462677269649990,604462909807314587353088,true,106⟩,
  ⟨53586,59049,23,4388338024520923723474952,4835703278458516698824704,false,116⟩,
  ⟨3285,177147,96,5604900661665938627203,302231454903657293676544,false,103⟩,
  ⟨62334,177147,16,13293589870360629564918,37778931862957161709568,false,100⟩,
  ⟨121383,1594323,97,5617744608943797048,73786976294838206464,false,97⟩,
  ⟨652824,1594323,90,7920262414044984998692523,19342813113834066795298816,false,119⟩,
  ⟨1184265,1594323,98,54809062138835934691,73786976294838206464,false,97⟩,
  ⟨298530,1594323,99,56591554685306825343123,302231454903657293676544,true,121⟩,
  ⟨829971,1594323,100,19666921623315740404412,37778931862957161709568,true,110⟩,
  ⟨1361412,1594323,101,32259898910968127640935,37778931862957161709568,true,110⟩,
  ⟨475677,531441,26,8453702573660611685048,9444732965739290427392,false,107⟩,
  ⟨22968,177147,17,4898271678592371407240,37778931862957161709568,false,107⟩,
  ⟨82017,531441,8,23881385255246177134951950,154742504910672534362390528,false,114⟩,
  ⟨259164,531441,8,2414791047215051368183890460,4951760157141521099596496896,false,119⟩,
  ⟨436311,1594323,25,10586921266307877781378836,38685626227668133590597632,false,117⟩,
  ⟨967752,1594323,49,3005712641134582055881886099,4951760157141521099596496896,true,127⟩,
  ⟨1499193,1594323,5,284197958995468490951384,302231454903657293676544,false,104⟩,
  ⟨141066,177147,17,492899962943850838102607513,618970019642690137449562112,false,121⟩,
  ⟨42651,531441,102,97023261594416005184876,1208925819614629174706176,false,105⟩,
  ⟨219798,531441,8,499998534799292396753519,1208925819614629174706176,false,107⟩,
  ⟨396945,531441,103,902973808004168788322327,1208925819614629174706176,false,105⟩,
  ⟨101700,177147,8,710702139379839392894317140,1237940039285380274899124224,false,117⟩,
  ⟨160749,177147,8,17973581106266125085771050916,19807040628566084398385987584,false,121⟩,
  ⟨9846,19683,32,4838013576198801457183611,9671406556917033397649408,false,110⟩,
  ⟨16407,177147,104,109345374373885261904,1180591620717411303424,false,103⟩,
  ⟨75456,531441,105,21456039023488954156641,151115727451828646838272,false,105⟩,
  ⟨252603,1594323,106,766164780523717366429179,4835703278458516698824704,false,122⟩,
  ⟨784044,1594323,8,38962231268855364529423582618,79228162514264337593543950336,false,123⟩,
  ⟨1315485,1594323,70,498745870770341062372358,604462909807314587353088,false,113⟩,
  ⟨429750,1594323,32,162933143099610736065101,604462909807314587353088,false,106⟩,
  ⟨961191,1594323,107,11388149365689029120295,18889465931478580854784,false,107⟩,
  ⟨1492632,1594323,108,141477104076121781908455,151115727451828646838272,false,105⟩,
  ⟨134505,531441,109,38246675407025470472002,151115727451828646838272,false,111⟩,
  ⟨311652,531441,110,88618584557635019418093,151115727451828646838272,false,111⟩,
  ⟨488799,531441,111,138990493708244568364183,151115727451828646838272,false,111⟩,
  ⟨36090,59049,112,180391665840198221713,295147905179352825856,true,101⟩,
  ⟨55773,1594323,113,21145546971969042735364,604462909807314587353088,false,106⟩,
  ⟨587214,1594323,90,227976379980193012244201308,618970019642690137449562112,false,124⟩,
  ⟨1118655,4782969,10,1130988853804921158144203,4835703278458516698824704,false,107⟩,
  ⟨2712978,4782969,114,175544956583963310362825093,309485009821345068724781056,true,116⟩,
  ⟨4307301,4782969,115,278706626524411666604418778,309485009821345068724781056,true,116⟩,
  ⟨232920,1594323,116,689906972704024281225,4722366482869645213696,false,98⟩,
  ⟨764361,1594323,117,579591458217106607562362,1208925819614629174706176,false,111⟩,
  ⟨1295802,1594323,10,31442135405503455972194851,38685626227668133590597632,true,110⟩,
  ⟨410067,531441,118,56935048110447207003,73786976294838206464,false,100⟩,
  ⟨114822,531441,119,2040612288282081147930,9444732965739290427392,false,107⟩,
  ⟨291969,531441,17,2656694584419931114015294,4835703278458516698824704,false,114⟩,
  ⟨469116,531441,120,8337100932108274766191,9444732965739290427392,false,105⟩,
  ⟨173871,177147,3,9270081186759340252921,9444732965739290427392,false,102⟩,
  ⟨5472,177147,121,2279334275229667976,73786976294838206464,false,93⟩,
  ⟨64521,177147,122,26874993040175736797,73786976294838206464,false,93⟩,
  ⟨123570,177147,123,411765214440974444951,590295810358705651712,true,101⟩,
  ⟨25155,59049,49,32960583136061762043912595,77371252455336267181195264,true,121⟩,
  ⟨44838,531441,124,12450960079018031460,147573952589676412928,false,103⟩,
  ⟨221985,531441,125,2019894152688768421165950,4835703278458516698824704,false,116⟩,
  ⟨399132,1594323,126,19369574642710794599684464,77371252455336267181195264,false,123⟩,
  ⟨930573,1594323,127,23121915969445316433962476621,39614081257132168796771975168,true,127⟩,
  ⟨1462014,1594323,128,283801638451739890881925049,309485009821345068724781056,false,119⟩,
  ⟨103887,531441,129,236323356035607844245670,1208925819614629174706176,false,103⟩,
  ⟨281034,531441,130,639298629240484235814395,1208925819614629174706176,false,103⟩,
  ⟨458181,1594323,17,21205116830349947659,73786976294838206464,false,98⟩,
  ⟨989622,1594323,131,750399907353329934029765,1208925819614629174706176,false,103⟩,
  ⟨1521063,4782969,17,768916787038804217065652,2417851639229258349412352,false,113⟩,
  ⟨3115386,4782969,8,201583018681415296025998158,309485009821345068724781056,false,115⟩,
  ⟨4709709,4782969,16,609489377243727304535179198,618970019642690137449562112,false,114⟩,
  ⟨162936,4782969,9,337372453186127621478244154,9903520314283042199192993792,false,122⟩,
  ⟨1757259,4782969,59,3638545891280475021209242084,9903520314283042199192993792,false,122⟩,
  ⟨3351582,4782969,31,3309116043746386728735,4722366482869645213696,false,104⟩,
  ⟨694377,1594323,10,1053049511145686099649779,2417851639229258349412352,true,106⟩,
  ⟨1225818,1594323,59,59488001841774044249193120,77371252455336267181195264,false,115⟩,
  ⟨340083,531441,132,773623720308776366337304,1208925819614629174706176,false,103⟩,
  ⟨517230,531441,133,1176598993513652757906029,1208925819614629174706176,false,103⟩,
  ⟨12033,19683,5,94601828875922216021862334,154742504910672534362390528,false,113⟩,
  ⟨18594,19683,4,285513015324504676059896,302231454903657293676544,false,104⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1542_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.leaf 3) (.leaf 4) (.split (.leaf 5) (.leaf 6) (.leaf 7))) (.leaf 8)) (.split (.split (.leaf 9) (.leaf 10) (.leaf 11)) (.split (.leaf 12) (.leaf 13) (.leaf 14)) (.split (.leaf 15) (.leaf 16) (.leaf 17))) (.split (.split (.split (.leaf 18) (.leaf 19) (.leaf 20)) (.split (.leaf 21) (.leaf 22) (.leaf 23)) (.leaf 24)) (.split (.leaf 25) (.leaf 26) (.leaf 27)) (.split (.leaf 28) (.leaf 29) (.leaf 30)))) (.split (.leaf 31) (.split (.split (.split (.leaf 32) (.leaf 33) (.leaf 34)) (.leaf 35) (.leaf 36)) (.leaf 37) (.leaf 38)) (.split (.leaf 39) (.split (.split (.leaf 40) (.leaf 41) (.leaf 42)) (.split (.leaf 43) (.leaf 44) (.leaf 45)) (.leaf 46)) (.split (.leaf 47) (.leaf 48) (.leaf 49)))) (.split (.leaf 50) (.split (.split (.leaf 51) (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55)) (.split (.leaf 56) (.leaf 57) (.leaf 58)) (.leaf 59)) (.leaf 60))) (.split (.leaf 61) (.split (.leaf 62) (.leaf 63) (.leaf 64)) (.leaf 65)) (.split (.split (.split (.leaf 66) (.split (.leaf 67) (.split (.leaf 68) (.leaf 69) (.leaf 70)) (.leaf 71)) (.split (.leaf 72) (.leaf 73) (.leaf 74))) (.leaf 75) (.split (.leaf 76) (.leaf 77) (.split (.leaf 78) (.leaf 79) (.leaf 80)))) (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.split (.leaf 84) (.split (.split (.split (.leaf 85) (.leaf 86) (.leaf 87)) (.leaf 88) (.leaf 89)) (.leaf 90) (.split (.leaf 91) (.leaf 92) (.leaf 93))) (.leaf 94)))) (.split (.leaf 95) (.leaf 96) (.split (.leaf 97) (.leaf 98) (.leaf 99))) (.split (.split (.split (.split (.leaf 100) (.leaf 101) (.leaf 102)) (.leaf 103) (.split (.split (.leaf 104) (.leaf 105) (.split (.leaf 106) (.leaf 107) (.leaf 108))) (.leaf 109) (.leaf 110))) (.leaf 111) (.leaf 112)) (.split (.split (.split (.split (.leaf 113) (.split (.leaf 114) (.leaf 115) (.leaf 116)) (.split (.leaf 117) (.leaf 118) (.leaf 119))) (.split (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.split (.leaf 123) (.leaf 124) (.leaf 125)) (.leaf 126)) (.leaf 127)) (.leaf 128) (.leaf 129)) (.leaf 130) (.split (.leaf 131) (.split (.leaf 132) (.split (.leaf 133) (.leaf 134) (.split (.leaf 135) (.leaf 136) (.leaf 137))) (.split (.leaf 138) (.split (.leaf 139) (.leaf 140) (.leaf 141)) (.split (.leaf 142) (.leaf 143) (.leaf 144)))) (.split (.leaf 145) (.leaf 146) (.leaf 147)))) (.leaf 148)))
theorem sector1542_2187 : Span 1542 2187 := section_paid cover1542_2187 paths (by decide +kernel)
private def cover1098_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 149) (.leaf 150) (.leaf 151)) (.split (.leaf 152) (.leaf 153) (.leaf 154)) (.split (.leaf 155) (.leaf 156) (.split (.leaf 157) (.leaf 158) (.leaf 159)))) (.split (.split (.split (.leaf 160) (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.leaf 164)) (.split (.split (.leaf 165) (.leaf 166) (.leaf 167)) (.leaf 168) (.split (.leaf 169) (.leaf 170) (.split (.leaf 171) (.leaf 172) (.leaf 173)))) (.leaf 174)) (.leaf 175) (.split (.leaf 176) (.split (.leaf 177) (.leaf 178) (.leaf 179)) (.leaf 180))) (.split (.leaf 181) (.leaf 182) (.leaf 183))) (.split (.split (.split (.leaf 184) (.leaf 185) (.split (.split (.leaf 186) (.leaf 187) (.leaf 188)) (.split (.leaf 189) (.leaf 190) (.leaf 191)) (.leaf 192))) (.split (.leaf 193) (.split (.leaf 194) (.leaf 195) (.split (.leaf 196) (.leaf 197) (.leaf 198))) (.leaf 199)) (.split (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203) (.leaf 204))) (.leaf 205) (.split (.split (.leaf 206) (.split (.leaf 207) (.split (.leaf 208) (.leaf 209) (.leaf 210)) (.split (.leaf 211) (.leaf 212) (.leaf 213))) (.split (.leaf 214) (.leaf 215) (.leaf 216))) (.leaf 217) (.split (.split (.split (.leaf 218) (.leaf 219) (.split (.leaf 220) (.leaf 221) (.leaf 222))) (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.leaf 226)) (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.leaf 230)))) (.split (.split (.split (.leaf 231) (.leaf 232) (.leaf 233)) (.leaf 234) (.split (.split (.leaf 235) (.leaf 236) (.split (.leaf 237) (.leaf 238) (.leaf 239))) (.split (.leaf 240) (.leaf 241) (.split (.leaf 242) (.leaf 243) (.split (.leaf 244) (.leaf 245) (.leaf 246)))) (.split (.split (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.leaf 250) (.leaf 251)) (.leaf 252) (.leaf 253)))) (.leaf 254) (.leaf 255)))
theorem sector1098_2187 : Span 1098 2187 := section_paid cover1098_2187 paths (by decide +kernel)
#print axioms sector1542_2187
end CollatzConjecture.Row314Shared32DirectPage0800
