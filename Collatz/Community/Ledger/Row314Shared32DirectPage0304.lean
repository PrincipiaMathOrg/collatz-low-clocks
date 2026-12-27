import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13Last32And33Prices
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C45
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C72
import Collatz.Community.Ledger.Row314Common34C81
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F45
import Collatz.Community.Ledger.Row314Exact30ComplementWallet004
import Collatz.Community.Ledger.Row314Exact30ComplementWallet005
import Collatz.Community.Ledger.Row314Exact30ComplementWallet045
import Collatz.Community.Ledger.Row314Exact30ComplementWallet065
import Collatz.Community.Ledger.Row314Exact30ComplementWallet203
import Collatz.Community.Ledger.Row314Exact62Wallet07
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry022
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
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0304
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(45689011605298,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1467 k⟩
private def p1 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p2 : Price := ⟨(25897802305330,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1466 k⟩
private def p3 : Price := ⟨(859970962,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry337 k⟩
private def p4 : Price := ⟨(477765010,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry215 k⟩
private def p5 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p6 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p7 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p8 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p9 : Price := ⟨(33684735250,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry339 k⟩
private def p10 : Price := ⟨(104015127250,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry31 k⟩
private def p11 : Price := ⟨(35165618578,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry403 k⟩
private def p12 : Price := ⟨(64156647826,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry445 k⟩
private def p13 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p14 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p15 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p16 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p17 : Price := ⟨(83484000658,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry472 k⟩
private def p18 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p19 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p20 : Price := ⟨(123826578706,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry46 k⟩
private def p21 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p22 : Price := ⟨(494380306,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry84 k⟩
private def p23 : Price := ⟨(31052215954,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1549 k⟩
private def p24 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p25 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p26 : Price := ⟨(51664178962,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry705 k⟩
private def p27 : Price := ⟨(90318884626,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1108 k⟩
private def p28 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p29 : Price := ⟨(1756107297586,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1089 k⟩
private def p30 : Price := ⟨(119566291762,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet257 k⟩
private def p31 : Price := ⟨(42256880434,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet256 k⟩
private def p32 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p33 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p34 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p35 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p36 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p37 : Price := ⟨(25117380370,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2085 k⟩
private def p38 : Price := ⟨(25012418194,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1548 k⟩
private def p39 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p40 : Price := ⟨(29206162,191102976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry230 k⟩
private def p41 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p42 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p43 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p44 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p45 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p46 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def p47 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p48 : Price := ⟨(6391318834,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet392 k⟩
private def p49 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p50 : Price := ⟨(110936277298,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet436 k⟩
private def p51 : Price := ⟨(206332646194,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet120 k⟩
private def p52 : Price := ⟨(38665594162,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet227 k⟩
private def p53 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p54 : Price := ⟨(57921209650,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet348 k⟩
private def p55 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p56 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p57 : Price := ⟨(5914101394,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry316 k⟩
private def p58 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p59 : Price := ⟨(5145389650,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry487 k⟩
private def p60 : Price := ⟨(654015538,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet242 k⟩
private def p61 : Price := ⟨(7122060946,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry707 k⟩
private def p62 : Price := ⟨(3240576658,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry280 k⟩
private def p63 : Price := ⟨(18988377490,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry258 k⟩
private def p64 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p65 : Price := ⟨(93135358448434,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4872 k⟩
private def p66 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p67 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p68 : Price := ⟨(92517054206770,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet525 k⟩
private def p69 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p70 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p71 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p72 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p73 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p74 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p75 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p76 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p77 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p78 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p79 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p80 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p81 : Price := ⟨(259970723218,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry233 k⟩
private def p82 : Price := ⟨(414589545874,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray129 k⟩
private def p83 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p84 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p85 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p86 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p87 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p88 : Price := ⟨(155315745298,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13Last32And33Prices.carry116 k⟩
private def p89 : Price := ⟨(1791894322,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1569 k⟩
private def p90 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p91 : Price := ⟨(8603882290,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet172 k⟩
private def p92 : Price := ⟨(47258587954,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet170 k⟩
private def p93 : Price := ⟨(27931235122,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet171 k⟩
private def p94 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p95 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p96 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p97 : Price := ⟨(21630623122,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2325 k⟩
private def p98 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p99 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p100 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p101 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p102 : Price := ⟨(117480674098,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet106 k⟩
private def p103 : Price := ⟨(26421285682,115964116992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet325 k⟩
private def p104 : Price := ⟨(65075991346,115964116992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet285 k⟩
private def p105 : Price := ⟨(103730697010,115964116992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet284 k⟩
private def p106 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p107 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p108 : Price := ⟨(10852246830898,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet854 k⟩
private def p109 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p110 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p111 : Price := ⟨(29235552274,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1343 k⟩
private def p112 : Price := ⟨(18833036050,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry904 k⟩
private def p113 : Price := ⟨(51412092562,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2600 k⟩
private def p114 : Price := ⟨(16716800818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet111 k⟩
private def p115 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p116 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p117 : Price := ⟨(12283493266,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry871 k⟩
private def p118 : Price := ⟨(29342349010,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry789 k⟩
private def p119 : Price := ⟨(3471492754,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1550 k⟩
private def p120 : Price := ⟨(107677643410,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1467 k⟩
private def p121 : Price := ⟨(8565434002,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry685 k⟩
private def p122 : Price := ⟨(895361842,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet254 k⟩
private def p123 : Price := ⟨(21304821394,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray111 k⟩
private def p124 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p125 : Price := ⟨(6809306770,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry369 k⟩
private def p126 : Price := ⟨(14358211282,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry310 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126]
private def entries : Array Entry := #[
  ⟨1393,59049,0,7130847683016078686453,302231454903657293676544,false,119⟩,
  ⟨21076,59049,1,441854631871427283266152298,1237940039285380274899124224,false,117⟩,
  ⟨40759,59049,2,208618484285454274470816,302231454903657293676544,false,119⟩,
  ⟨7954,1594323,1,1507856312966263382118,302231454903657293676544,false,105⟩,
  ⟨539395,1594323,3,204503349228370722548595,604462909807314587353088,true,98⟩,
  ⟨1070836,1594323,4,405990985830808918332958,604462909807314587353088,true,98⟩,
  ⟨185101,531441,5,3289605851253684001204,9444732965739290427392,false,106⟩,
  ⟨362248,1594323,6,70318491491443024531017835,309485009821345068724781056,false,117⟩,
  ⟨893689,1594323,7,173480161431891380772611520,309485009821345068724781056,false,117⟩,
  ⟨1425130,1594323,8,276641831372339737014205205,309485009821345068724781056,false,117⟩,
  ⟨67003,177147,9,109018826597133129,288230376151711744,false,91⟩,
  ⟨126052,1594323,10,373365179547108621915,4722366482869645213696,false,106⟩,
  ⟨657493,1594323,11,124639189792234049694784,302231454903657293676544,false,108⟩,
  ⟨1188934,1594323,12,225383008093453147586965,302231454903657293676544,false,108⟩,
  ⟨303199,1594323,13,57476644258087984433330,302231454903657293676544,false,103⟩,
  ⟨834640,1594323,14,158220462559307082325511,302231454903657293676544,false,103⟩,
  ⟨1366081,1594323,15,66294855900294702135728342,77371252455336267181195264,true,111⟩,
  ⟨480346,1594323,1,44461873547441902863,147573952589676412928,false,94⟩,
  ⟨1011787,1594323,16,24550622121776654714398550,38685626227668133590597632,false,117⟩,
  ⟨1543228,1594323,17,292545553627599212848419,302231454903657293676544,false,108⟩,
  ⟨27637,59049,18,1158807050250716849843113363,2475880078570760549798248448,true,126⟩,
  ⟨47320,59049,19,3784371203945739173461,4722366482869645213696,true,99⟩,
  ⟨14515,1594323,20,21496930907743675910,2361183241434822606848,false,105⟩,
  ⟨545956,1594323,21,3311853614637129229080671,9671406556917033397649408,true,108⟩,
  ⟨1077397,1594323,22,26142623201104561446521909,38685626227668133590597632,true,111⟩,
  ⟨191662,531441,19,435994559079170677767800,1208925819614629174706176,false,107⟩,
  ⟨368809,531441,23,1638612953679779432296,2361183241434822606848,false,97⟩,
  ⟨73564,531441,24,5355020062162765335103481,38685626227668133590597632,true,115⟩,
  ⟨250711,531441,1,570319650147462808290709,1208925819614629174706176,true,107⟩,
  ⟨427858,531441,25,31145437547274854395501902,38685626227668133590597632,true,115⟩,
  ⟨132613,531441,26,4713585437669977300701,18889465931478580854784,true,106⟩,
  ⟨309760,531441,27,11010074081496170918962,18889465931478580854784,true,106⟩,
  ⟨486907,531441,28,69226250901289458148896,75557863725914323419136,false,111⟩,
  ⟨34198,531441,29,607768095549934867500,9444732965739290427392,false,112⟩,
  ⟨211345,1594323,30,5128208953976192582493566,38685626227668133590597632,false,118⟩,
  ⟨742786,1594323,31,18023417696532237112692777,38685626227668133590597632,false,118⟩,
  ⟨1274227,1594323,1,3957584184203300050290174430,4951760157141521099596496896,false,119⟩,
  ⟨388492,1594323,32,36822702610006018590729,151115727451828646838272,false,104⟩,
  ⟨919933,1594323,33,87194611760615567536819,151115727451828646838272,false,109⟩,
  ⟨1451374,1594323,34,68783260455612558241455,75557863725914323419136,true,108⟩,
  ⟨93247,177147,35,4971548608562901411631,9444732965739290427392,false,105⟩,
  ⟨152296,531441,36,22172447895486459141494957,77371252455336267181195264,false,120⟩,
  ⟨329443,531441,37,1463710491351274054012,2361183241434822606848,true,101⟩,
  ⟨506590,531441,38,2250771571829548256294,2361183241434822606848,false,97⟩,
  ⟨53881,59049,39,17649985908454421742866136,19342813113834066795298816,false,110⟩,
  ⟨3580,59049,15,293193684352646766347341,4835703278458516698824704,true,107⟩,
  ⟨23263,177147,40,39689474524419840262959,302231454903657293676544,false,96⟩,
  ⟨82312,177147,18,575214767413817090683458047,1237940039285380274899124224,true,125⟩,
  ⟨141361,1594323,41,13398728395936557558184,151115727451828646838272,false,109⟩,
  ⟨672802,4782969,1,42513758364364071002850,302231454903657293676544,false,105⟩,
  ⟨2267125,4782969,21,9168484906597322809282026,19342813113834066795298816,true,109⟩,
  ⟨3861448,4782969,42,62464357111501380297526493,77371252455336267181195264,false,115⟩,
  ⟨1204243,4782969,42,623370495028732752966266077,2475880078570760549798248448,false,120⟩,
  ⟨2798566,4782969,35,90541490909519975181188492,154742504910672534362390528,false,119⟩,
  ⟨4392889,4782969,21,4547914428151812905663530395,4951760157141521099596496896,true,117⟩,
  ⟨318508,531441,18,90568094338419221620643,151115727451828646838272,true,112⟩,
  ⟨495655,1594323,43,6013440148865227544180724,19342813113834066795298816,false,116⟩,
  ⟨1027096,1594323,1,3115261130035812452320074,4835703278458516698824704,false,109⟩,
  ⟨1558537,4782969,43,100846127420913451063359048,309485009821345068724781056,false,120⟩,
  ⟨3152860,4782969,44,99613182305352444973121,151115727451828646838272,false,111⟩,
  ⟨4747183,4782969,45,38396183412726270443318376,38685626227668133590597632,false,114⟩,
  ⟨42946,531441,46,6105895607624406074474,75557863725914323419136,false,109⟩,
  ⟨220093,531441,7,500669602926866888760312,1208925819614629174706176,false,109⟩,
  ⟨397240,531441,47,56477804758233955020564,75557863725914323419136,false,111⟩,
  ⟨101995,4782969,5,1649915881175343130414190,77371252455336267181195264,false,119⟩,
  ⟨1696318,4782969,1,54880666732574864381624037,154742504910672534362390528,false,114⟩,
  ⟨3290641,4782969,21,212923003405598085004844003,309485009821345068724781056,true,113⟩,
  ⟨633436,4782969,6,20493443419092078967760682,154742504910672534362390528,false,116⟩,
  ⟨2227759,4782969,8,72074278389316257088557524,154742504910672534362390528,false,116⟩,
  ⟨3822082,4782969,7,123655113359540435209354367,154742504910672534362390528,false,116⟩,
  ⟨1164877,1594323,15,226122330455000830048157374,309485009821345068724781056,false,113⟩,
  ⟨279142,531441,18,10159915103922544308531535,19342813113834066795298816,true,119⟩,
  ⟨456289,531441,48,1037969967200035410851947,1208925819614629174706176,false,114⟩,
  ⟨161044,531441,49,2930756094868598065899205,9671406556917033397649408,true,116⟩,
  ⟨338191,1594323,8,2051519426835869732816344,9671406556917033397649408,false,112⟩,
  ⟨869632,1594323,50,659415201559360108170768,1208925819614629174706176,true,114⟩,
  ⟨1401073,1594323,6,8499123798113891997915950,9671406556917033397649408,false,112⟩,
  ⟨515338,4782969,15,33345281657410205621329238,309485009821345068724781056,true,113⟩,
  ⟨2109661,4782969,51,1066460559358270014554077,2417851639229258349412352,false,117⟩,
  ⟨3703984,4782969,52,1872411105768022797691527,2417851639229258349412352,false,113⟩,
  ⟨1046779,4782969,18,4334880318137151426252400679,19807040628566084398385987584,true,129⟩,
  ⟨2641102,4782969,8,651909541745534314257,1180591620717411303424,false,99⟩,
  ⟨4235425,4782969,53,8564245151618428234949336,9671406556917033397649408,false,109⟩,
  ⟨1578220,1594323,1,612718369706254658694349956,618970019642690137449562112,false,116⟩,
  ⟨10141,531441,54,5767319782123717280826,302231454903657293676544,false,113⟩,
  ⟨187288,531441,55,426044552333371260692030,1208925819614629174706176,false,104⟩,
  ⟨364435,531441,56,829019825538247652260755,1208925819614629174706176,false,104⟩,
  ⟨69190,1594323,57,52464790065595666548737,1208925819614629174706176,false,107⟩,
  ⟨600631,1594323,21,14574082024655105859758819,38685626227668133590597632,true,110⟩,
  ⟨1132072,1594323,58,13734645383605575194979010,19342813113834066795298816,false,107⟩,
  ⟨246337,1594323,59,46697470283471949267911,302231454903657293676544,false,108⟩,
  ⟨777778,1594323,60,1179530308677528377280736,2417851639229258349412352,true,109⟩,
  ⟨1309219,1594323,61,992740427543640580209096,1208925819614629174706176,false,107⟩,
  ⟨423484,1594323,62,321114972202179927594554,1208925819614629174706176,false,104⟩,
  ⟨954925,1594323,63,724090245407056319163279,1208925819614629174706176,false,108⟩,
  ⟨1486366,1594323,64,1127065518611932710732005,1208925819614629174706176,false,114⟩,
  ⟨128239,531441,65,284882286391678838055,1180591620717411303424,false,112⟩,
  ⟨305386,531441,66,694694734469955521737847,1208925819614629174706176,false,104⟩,
  ⟨482533,531441,67,1097670007674831913306572,1208925819614629174706176,false,104⟩,
  ⟨29824,59049,68,152649696340332553419604,302231454903657293676544,false,122⟩,
  ⟨49507,59049,69,253393514641551651311785,302231454903657293676544,false,96⟩,
  ⟨16702,4782969,8,33772701553061328655008,9671406556917033397649408,false,112⟩,
  ⟨1611025,4782969,7,3257574887192072461204811,9671406556917033397649408,false,112⟩,
  ⟨3205348,4782969,6,6481377072831083593754614,9671406556917033397649408,false,112⟩,
  ⟨548143,43046721,70,252216531649285318619205337,19807040628566084398385987584,false,120⟩,
  ⟨14897050,43046721,71,3427281703918990059040605151,9903520314283042199192993792,false,125⟩,
  ⟨29245957,43046721,36,420528446375833591173225192,618970019642690137449562112,false,123⟩,
  ⟨5331112,14348907,53,28746079965377151387967326,77371252455336267181195264,false,112⟩,
  ⟨10114081,14348907,70,852132772663894382005714,1208925819614629174706176,true,106⟩,
  ⟨2142466,4782969,1,2271307689224259242760902672298,5070602400912917605986812821504,false,129⟩,
  ⟨3736789,4782969,18,495188561191070638927901138839,633825300114114700748351602688,true,134⟩,
  ⟨1079584,1594323,72,12790864210814855959109,18889465931478580854784,false,105⟩,
  ⟨193849,531441,73,440969562452070386305651,1208925819614629174706176,false,114⟩,
  ⟨370996,531441,1,54012469482044593783957490,77371252455336267181195264,false,113⟩,
  ⟨75751,4782969,18,78424464641359018784936831,4951760157141521099596496896,true,127⟩,
  ⟨1670074,4782969,8,844243742035416366528532,2417851639229258349412352,false,110⟩,
  ⟨3264397,4782969,7,1650194288445169149665983,2417851639229258349412352,false,110⟩,
  ⟨607192,1594323,7,1841660266573487066621394,4835703278458516698824704,false,111⟩,
  ⟨1138633,1594323,74,863390339848248158224066,1208925819614629174706176,false,114⟩,
  ⟨252898,4782969,18,33513342589431535913669725223,633825300114114700748351602688,true,134⟩,
  ⟨1847221,4782969,1,14940700843961777923367250,38685626227668133590597632,false,112⟩,
  ⟨3441544,4782969,43,27835909586517822453566460,38685626227668133590597632,false,117⟩,
  ⟨784339,4782969,18,6343895015591081569901395,38685626227668133590597632,true,120⟩,
  ⟨2378662,4782969,36,76956415032588504400402493,154742504910672534362390528,false,121⟩,
  ⟨3972985,4782969,53,257074500005625365042398506,309485009821345068724781056,false,114⟩,
  ⟨1315780,1594323,75,63853787578658578479806797,77371252455336267181195264,false,114⟩,
  ⟨430045,1594323,76,10434879218402548356238047,38685626227668133590597632,false,118⟩,
  ⟨961486,1594323,77,729065248779956027701153,1208925819614629174706176,false,115⟩,
  ⟨1492927,1594323,1,18112648351757318708318234,19342813113834066795298816,false,111⟩,
  ⟨134800,1594323,19,3270874361426968061682595,38685626227668133590597632,false,112⟩,
  ⟨666241,1594323,1,505190096999469143496306,1208925819614629174706176,false,107⟩,
  ⟨1197682,1594323,1,1859922678178499655813209327,2475880078570760549798248448,false,118⟩,
  ⟨311947,4782969,18,1261546212602052706402635,19342813113834066795298816,true,119⟩,
  ⟨1906270,4782969,18,493385637368324798176145791,1237940039285380274899124224,true,125⟩,
  ⟨3500593,4782969,78,3624129268520472892570082042,4951760157141521099596496896,false,118⟩,
  ⟨843388,1594323,47,163715888145346886148921692,309485009821345068724781056,false,123⟩,
  ⟨1374829,4782969,16,1423346976457574626082750279,4951760157141521099596496896,false,124⟩,
  ⟨2969152,4782969,53,393463513024607785721373870014,633825300114114700748351602688,false,125⟩,
  ⟨4563475,4782969,39,73820631477373781653339790,77371252455336267181195264,false,112⟩,
  ⟨489094,531441,79,69537188612095689932514,75557863725914323419136,false,109⟩,
  ⟨36385,531441,80,5173082475205710723620,75557863725914323419136,false,111⟩,
  ⟨213532,531441,81,926484284988723302,2305843009213693952,false,94⟩,
  ⟨390679,531441,82,1695098621393287952,2305843009213693952,false,94⟩,
  ⟨95434,1594323,1,289459214228778002801114,4835703278458516698824704,false,109⟩,
  ⟨626875,1594323,43,950680153524141784538009,2417851639229258349412352,false,113⟩,
  ⟨1158316,1594323,83,3597579673464616074599343511,4951760157141521099596496896,false,127⟩,
  ⟨272581,531441,84,38754355242278743354347,75557863725914323419136,false,114⟩,
  ⟨449728,1594323,1,170507492846889380873034,604462909807314587353088,false,106⟩,
  ⟨981169,4782969,85,1015794700149630502659170157,4951760157141521099596496896,false,126⟩,
  ⟨2575492,4782969,42,2603888104684379104027997,4835703278458516698824704,false,111⟩,
  ⟨4169815,4782969,18,552571921695229171505941251791,633825300114114700748351602688,true,134⟩,
  ⟨1512610,1594323,21,146811588109252037745094042,154742504910672534362390528,true,112⟩,
  ⟨154483,531441,86,1372732428671389189936,4722366482869645213696,true,102⟩,
  ⟨331630,531441,19,193125062385856518193273033,309485009821345068724781056,false,115⟩,
  ⟨508777,4782969,83,263365984290048777275437080,2475880078570760549798248448,false,126⟩,
  ⟨2103100,4782969,18,2177318687627271254416373071,4951760157141521099596496896,true,127⟩,
  ⟨3697423,4782969,21,31358201091477053065477096155619,40564819207303340847894502572032,true,130⟩,
  ⟨1040218,4782969,19,2103374104679340080415434,9671406556917033397649408,false,110⟩,
  ⟨2634541,4782969,87,1396487301449213860371560283162,2535301200456458802993406410752,true,133⟩,
  ⟨4228864,4782969,1,4275489237978681172757524,4835703278458516698824704,false,109⟩,
  ⟨1571659,4782969,1,833087034681111904150804541334,2535301200456458802993406410752,false,128⟩,
  ⟨3165982,4782969,8,102428432301835012114375733,154742504910672534362390528,false,116⟩,
  ⟨4760305,4782969,7,154009267272059190235172576,154742504910672534362390528,false,116⟩,
  ⟨56068,177147,88,2919258498215990029,9223372036854775808,false,95⟩,
  ⟨115117,4782969,89,221989475697564764,9223372036854775808,false,93⟩,
  ⟨1709440,4782969,42,110610400707457945687049570,309485009821345068724781056,false,117⟩,
  ⟨3303763,4782969,28,3420353130366500830858292241,4951760157141521099596496896,false,127⟩,
  ⟨646558,1594323,18,125507862241477124577961401,309485009821345068724781056,true,123⟩,
  ⟨1177999,1594323,90,3572961440342585637805445,4835703278458516698824704,false,116⟩,
  ⟨292264,4782969,91,563595847432926831,9223372036854775808,false,94⟩,
  ⟨1886587,4782969,92,3638053193051185433,9223372036854775808,false,94⟩,
  ⟨3480910,4782969,93,6712510538669444036,9223372036854775808,false,94⟩,
  ⟨823705,1594323,43,9993442847184994374489118,19342813113834066795298816,false,116⟩,
  ⟨1355146,4782969,77,342521817051312846658096,1208925819614629174706176,false,115⟩,
  ⟨2949469,4782969,42,3053556081689351119777067669,4951760157141521099596496896,false,121⟩,
  ⟨4543792,4782969,43,588017850092065602455316377,618970019642690137449562112,false,121⟩,
  ⟨469411,4782969,94,118646665270825962453249,1208925819614629174706176,false,114⟩,
  ⟨2063734,4782969,43,4273126919992953684147998750,9903520314283042199192993792,false,125⟩,
  ⟨3658057,4782969,43,236696886190228158871219097,309485009821345068724781056,false,120⟩,
  ⟨1000852,4782969,8,126485878169559046488079,604462909807314587353088,false,108⟩,
  ⟨2595175,4782969,1,83961219781631294021745172,154742504910672534362390528,false,114⟩,
  ⟨4189498,4782969,6,529461151374435438056805,604462909807314587353088,false,108⟩,
  ⟨1532293,4782969,71,12103026481481569484345,37778931862957161709568,false,107⟩,
  ⟨3126616,4782969,43,404619325753490746914710137,618970019642690137449562112,false,121⟩,
  ⟨4720939,4782969,19,305471332817193729698948755,309485009821345068724781056,false,115⟩,
  ⟨174166,531441,1,792389064191946018929266,2417851639229258349412352,false,108⟩,
  ⟨351313,1594323,19,66597483775070783419451,302231454903657293676544,false,105⟩,
  ⟨882754,1594323,87,20917662759536235163954,37778931862957161709568,true,107⟩,
  ⟨1414195,4782969,18,5856408816353476153700424607,19807040628566084398385987584,true,129⟩,
  ⟨3008518,4782969,18,1557344461567771369145302815,2475880078570760549798248448,true,126⟩,
  ⟨4602841,4782969,21,9530551284365432876312207267,9903520314283042199192993792,true,118⟩,
  ⟨528460,1594323,21,26261259954983748514658569699,79228162514264337593543950336,true,121⟩,
  ⟨1059901,4782969,95,267896766457817218589814,1208925819614629174706176,false,114⟩,
  ⟨2654224,4782969,96,670872039662693610158539,1208925819614629174706176,false,115⟩,
  ⟨4248547,4782969,1,8796957187011133454149760626,9903520314283042199192993792,false,120⟩,
  ⟨1591342,4782969,43,1647500728426943893965719102,4951760157141521099596496896,false,124⟩,
  ⟨3185665,4782969,16,25766308183391543701806391,38685626227668133590597632,false,117⟩,
  ⟨4779988,4782969,16,154646067703790352928022270,154742504910672534362390528,false,119⟩,
  ⟨5767,19683,97,21113178392218184,72057594037927936,false,78⟩,
  ⟨12328,19683,98,189298906884413399212996,302231454903657293676544,false,96⟩,
  ⟨18889,19683,99,290042725185632497105177,302231454903657293676544,false,96⟩,
  ⟨820,19683,100,49195927556183635838,1180591620717411303424,true,102⟩,
  ⟨7381,59049,101,302234602014938956445235,2417851639229258349412352,false,108⟩,
  ⟨27064,59049,102,67638253688030501683,147573952589676412928,true,100⟩,
  ⟨46747,59049,41,957067847417222261360068,1208925819614629174706176,false,112⟩,
  ⟨13942,177147,103,1486679125394591712216,18889465931478580854784,false,106⟩,
  ⟨72991,177147,104,7783167769220785330477,18889465931478580854784,false,106⟩,
  ⟨132040,177147,105,14079656413046978948738,18889465931478580854784,false,106⟩,
  ⟨33625,59049,42,10756526020009968754909,18889465931478580854784,false,103⟩,
  ⟨53308,177147,106,1421084555319680197764,4722366482869645213696,false,107⟩,
  ⟨112357,177147,107,11980826865104914409314,18889465931478580854784,false,99⟩,
  ⟨171406,177147,106,292437048142897728441280,302231454903657293676544,false,113⟩,
  ⟨3007,59049,106,3847952518454670283769,75557863725914323419136,false,111⟩,
  ⟨22690,59049,1,7258476773439861189198,18889465931478580854784,false,101⟩,
  ⟨42373,59049,15,3470071146820110030712646,4835703278458516698824704,true,107⟩,
  ⟨9568,59049,39,100296873658146229792556664,618970019642690137449562112,false,115⟩,
  ⟨29251,59049,108,4568997227237268422,9223372036854775808,false,104⟩,
  ⟨48934,531441,109,55657937654073313233390,604462909807314587353088,true,106⟩,
  ⟨226081,531441,74,514291148513023018035511,1208925819614629174706176,false,114⟩,
  ⟨403228,4782969,86,3184952853187150727792,37778931862957161709568,true,105⟩,
  ⟨1997551,14348907,7,22059145167147945813959617839,158456325028528675187087900672,false,126⟩,
  ⟨6780520,14348907,6,74877920176657504209655584730,158456325028528675187087900672,false,126⟩,
  ⟨11563489,14348907,8,127696695186167062605351551620,158456325028528675187087900672,false,126⟩,
  ⟨3591874,4782969,39,1903939368175254333401198071866,2535301200456458802993406410752,false,127⟩,
  ⟨934669,1594323,110,1486316103764998328547914044701,2535301200456458802993406410752,true,128⟩,
  ⟨1466110,1594323,111,17370406567433113328211,18889465931478580854784,false,107⟩,
  ⟨107983,177147,112,1439302537361945841736,2361183241434822606848,false,103⟩,
  ⟨167032,177147,113,139147726115013752751,147573952589676412928,false,97⟩,
  ⟨16129,59049,7,10566957517819487538769210,38685626227668133590597632,false,114⟩,
  ⟨35812,59049,6,23462166260375532068968421,38685626227668133590597632,false,114⟩,
  ⟨55495,59049,8,36357375002931576599167631,38685626227668133590597632,false,114⟩,
  ⟨5194,59049,114,12981234210372570969,147573952589676412928,true,99⟩,
  ⟨24877,177147,42,5305391081835921801566,37778931862957161709568,false,104⟩,
  ⟨83926,177147,115,17898368369488309038089,37778931862957161709568,false,100⟩,
  ⟨142975,177147,116,30491345657140696274612,37778931862957161709568,false,100⟩,
  ⟨44560,177147,117,74242579513437897503,295147905179352825856,false,101⟩,
  ⟨103609,531441,21,471381919261278679827751,2417851639229258349412352,true,106⟩,
  ⟨280756,531441,118,19958319776109866608832,37778931862957161709568,false,107⟩,
  ⟨457903,531441,119,32551297063762253845355,37778931862957161709568,false,100⟩,
  ⟨162658,177147,41,17760770433548710580967892,19342813113834066795298816,false,116⟩,
  ⟨11755,59049,18,60166840429916057976147,302231454903657293676544,true,113⟩,
  ⟨31438,59049,120,38364090616973675,72057594037927936,false,90⟩,
  ⟨51121,59049,101,523308954064708507521003,604462909807314587353088,false,106⟩,
  ⟨18316,531441,110,666653249400811310982212,19342813113834066795298816,false,111⟩,
  ⟨195463,531441,121,111160275323106774626276,302231454903657293676544,false,104⟩,
  ⟨372610,1594323,122,275916788573340979841,1180591620717411303424,false,97⟩,
  ⟨904051,1594323,18,85689258087997194365833,151115727451828646838272,true,112⟩,
  ⟨1435492,1594323,40,34015291809651685827981,37778931862957161709568,false,93⟩,
  ⟨77365,177147,76,4124787167715066502952,9444732965739290427392,false,106⟩,
  ⟨136414,531441,123,1212171914938027218680,4722366482869645213696,false,101⟩,
  ⟨313561,531441,124,1393147037947287811622,2361183241434822606848,false,97⟩,
  ⟨490708,531441,125,4360416236851124027811,4722366482869645213696,false,101⟩,
  ⟨37999,59049,126,6077872859319005890594,9444732965739290427392,false,103⟩,
  ⟨57682,177147,99,12301489574976136932967,37778931862957161709568,false,93⟩,
  ⟨116731,177147,98,24894466862628524169490,37778931862957161709568,false,93⟩,
  ⟨175780,177147,15,1171482629696278481437,1180591620717411303424,false,95⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1393_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.split (.split (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.leaf 6) (.split (.leaf 7) (.leaf 8) (.leaf 9))) (.leaf 10) (.split (.split (.leaf 11) (.leaf 12) (.leaf 13)) (.split (.leaf 14) (.leaf 15) (.leaf 16)) (.split (.leaf 17) (.leaf 18) (.leaf 19)))) (.leaf 20) (.leaf 21)) (.split (.split (.split (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.leaf 25) (.leaf 26)) (.split (.leaf 27) (.leaf 28) (.leaf 29)) (.split (.leaf 30) (.leaf 31) (.leaf 32))) (.split (.split (.leaf 33) (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.split (.leaf 37) (.leaf 38) (.leaf 39))) (.leaf 40) (.split (.leaf 41) (.leaf 42) (.leaf 43))) (.leaf 44))) (.split (.split (.leaf 45) (.split (.leaf 46) (.leaf 47) (.split (.split (.leaf 48) (.split (.leaf 49) (.leaf 50) (.leaf 51)) (.split (.leaf 52) (.leaf 53) (.leaf 54))) (.leaf 55) (.split (.leaf 56) (.leaf 57) (.split (.leaf 58) (.leaf 59) (.leaf 60))))) (.split (.split (.leaf 61) (.leaf 62) (.leaf 63)) (.split (.split (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.split (.leaf 67) (.leaf 68) (.leaf 69)) (.leaf 70)) (.leaf 71) (.leaf 72)) (.split (.leaf 73) (.split (.leaf 74) (.leaf 75) (.leaf 76)) (.split (.split (.leaf 77) (.leaf 78) (.leaf 79)) (.split (.leaf 80) (.leaf 81) (.leaf 82)) (.leaf 83))))) (.split (.split (.split (.leaf 84) (.leaf 85) (.leaf 86)) (.split (.split (.leaf 87) (.leaf 88) (.leaf 89)) (.split (.leaf 90) (.leaf 91) (.leaf 92)) (.split (.leaf 93) (.leaf 94) (.leaf 95))) (.split (.leaf 96) (.leaf 97) (.leaf 98))) (.leaf 99) (.leaf 100)) (.split (.split (.split (.split (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.split (.split (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.leaf 107) (.leaf 108)) (.leaf 109) (.leaf 110)) (.leaf 111)) (.leaf 112) (.leaf 113)) (.split (.split (.split (.leaf 114) (.leaf 115) (.leaf 116)) (.leaf 117) (.leaf 118)) (.split (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.split (.leaf 122) (.leaf 123) (.leaf 124)) (.leaf 125)) (.split (.leaf 126) (.leaf 127) (.leaf 128))) (.split (.split (.leaf 129) (.leaf 130) (.leaf 131)) (.split (.split (.leaf 132) (.leaf 133) (.leaf 134)) (.leaf 135) (.split (.leaf 136) (.leaf 137) (.leaf 138))) (.leaf 139))) (.split (.split (.leaf 140) (.leaf 141) (.leaf 142)) (.split (.split (.leaf 143) (.leaf 144) (.leaf 145)) (.leaf 146) (.split (.leaf 147) (.split (.leaf 148) (.leaf 149) (.leaf 150)) (.leaf 151))) (.split (.leaf 152) (.leaf 153) (.split (.split (.leaf 154) (.leaf 155) (.leaf 156)) (.split (.leaf 157) (.leaf 158) (.leaf 159)) (.split (.leaf 160) (.leaf 161) (.leaf 162))))) (.split (.leaf 163) (.split (.split (.split (.leaf 164) (.leaf 165) (.leaf 166)) (.leaf 167) (.leaf 168)) (.split (.split (.leaf 169) (.leaf 170) (.leaf 171)) (.leaf 172) (.split (.leaf 173) (.leaf 174) (.leaf 175))) (.split (.split (.leaf 176) (.leaf 177) (.leaf 178)) (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.split (.leaf 182) (.leaf 183) (.leaf 184)))) (.split (.leaf 185) (.split (.leaf 186) (.leaf 187) (.split (.leaf 188) (.leaf 189) (.leaf 190))) (.split (.leaf 191) (.split (.leaf 192) (.leaf 193) (.leaf 194)) (.split (.leaf 195) (.leaf 196) (.leaf 197))))))) (.split (.leaf 198) (.leaf 199) (.leaf 200)))
theorem sector1393_2187 : Span 1393 2187 := section_paid cover1393_2187 paths (by decide +kernel)
private def cover820_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 201) (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.split (.split (.leaf 205) (.leaf 206) (.leaf 207)) (.leaf 208) (.split (.leaf 209) (.leaf 210) (.leaf 211)))) (.split (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.split (.leaf 215) (.leaf 216) (.split (.split (.leaf 217) (.leaf 218) (.split (.split (.leaf 219) (.split (.leaf 220) (.leaf 221) (.leaf 222)) (.leaf 223)) (.leaf 224) (.leaf 225))) (.leaf 226) (.leaf 227))) (.split (.leaf 228) (.leaf 229) (.leaf 230))) (.split (.split (.leaf 231) (.split (.leaf 232) (.leaf 233) (.leaf 234)) (.split (.leaf 235) (.split (.leaf 236) (.leaf 237) (.leaf 238)) (.leaf 239))) (.split (.leaf 240) (.leaf 241) (.leaf 242)) (.split (.split (.split (.leaf 243) (.leaf 244) (.split (.leaf 245) (.leaf 246) (.leaf 247))) (.leaf 248) (.split (.leaf 249) (.leaf 250) (.leaf 251))) (.leaf 252) (.split (.leaf 253) (.leaf 254) (.leaf 255)))))
theorem sector820_2187 : Span 820 2187 := section_paid cover820_2187 paths (by decide +kernel)
#print axioms sector1393_2187
end CollatzConjecture.Row314Shared32DirectPage0304
