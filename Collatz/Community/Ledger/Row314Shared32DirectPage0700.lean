import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C42
import Collatz.Community.Ledger.Row314Common34C47
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F30
import Collatz.Community.Ledger.Row314Common34F33
import Collatz.Community.Ledger.Row314Exact30ComplementWallet011
import Collatz.Community.Ledger.Row314Exact62Wallet05
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry017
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
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0700
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(32311043794,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1648 k⟩
private def p1 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p2 : Price := ⟨(14915418418,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet314 k⟩
private def p3 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p4 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p5 : Price := ⟨(15467923090,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry228 k⟩
private def p6 : Price := ⟨(8733435922,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry352 k⟩
private def p7 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p8 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p9 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p10 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p11 : Price := ⟨(536323474,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1055 k⟩
private def p12 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p13 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p14 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p15 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p16 : Price := ⟨(28799456050,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet318 k⟩
private def p17 : Price := ⟨(9472103218,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet317 k⟩
private def p18 : Price := ⟨(48126808882,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet319 k⟩
private def p19 : Price := ⟨(111920202178354,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1080 k⟩
private def p20 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p21 : Price := ⟨(47736867538,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray264 k⟩
private def p22 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p23 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p24 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p25 : Price := ⟨(8351768332594,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet136 k⟩
private def p26 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p27 : Price := ⟨(461729170,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry977 k⟩
private def p28 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p29 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p30 : Price := ⟨(4043730322,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry413 k⟩
private def p31 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p32 : Price := ⟨(71521441426,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1177 k⟩
private def p33 : Price := ⟨(122092222546,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry463 k⟩
private def p34 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p35 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p36 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p37 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p38 : Price := ⟨(72963098002,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry275 k⟩
private def p39 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p40 : Price := ⟨(826058386,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry256 k⟩
private def p41 : Price := ⟨(373073554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry205 k⟩
private def p42 : Price := ⟨(27995327506,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1649 k⟩
private def p43 : Price := ⟨(5255340850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet493 k⟩
private def p44 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p45 : Price := ⟨(13371210252082,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet387 k⟩
private def p46 : Price := ⟨(3130681042,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry386 k⟩
private def p47 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p48 : Price := ⟨(16222627090,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry155 k⟩
private def p49 : Price := ⟨(3138391954,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry317 k⟩
private def p50 : Price := ⟨(66651247378,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1644 k⟩
private def p51 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p52 : Price := ⟨(16390959634,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry350 k⟩
private def p53 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p54 : Price := ⟨(57921209650,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet348 k⟩
private def p55 : Price := ⟨(755614798642,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet517 k⟩
private def p56 : Price := ⟨(158749979410,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1645 k⟩
private def p57 : Price := ⟨(2645837074,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1647 k⟩
private def p58 : Price := ⟨(4131156754,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1646 k⟩
private def p59 : Price := ⟨(6636170962,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry553 k⟩
private def p60 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p61 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p62 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p63 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p64 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p65 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p66 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p67 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p68 : Price := ⟨(21296195218,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1524 k⟩
private def p69 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p70 : Price := ⟨(296101522,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry287 k⟩
private def p71 : Price := ⟨(69609106,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry261 k⟩
private def p72 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p73 : Price := ⟨(9324701074,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry203 k⟩
private def p74 : Price := ⟨(9926902162,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry418 k⟩
private def p75 : Price := ⟨(392316562,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry227 k⟩
private def p76 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p77 : Price := ⟨(658132936482610,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet425 k⟩
private def p78 : Price := ⟨(1535284882,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry186 k⟩
private def p79 : Price := ⟨(398355823666,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet377 k⟩
private def p80 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p81 : Price := ⟨(513266733874,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet587 k⟩
private def p82 : Price := ⟨(204029088562,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet973 k⟩
private def p83 : Price := ⟨(822504379186,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet586 k⟩
private def p84 : Price := ⟨(3610496818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet261 k⟩
private def p85 : Price := ⟨(401573170,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet111 k⟩
private def p86 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p87 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p88 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p89 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p90 : Price := ⟨(624612754,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry102 k⟩
private def p91 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p92 : Price := ⟨(72793043506,73383542784),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet44 k⟩
private def p93 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p94 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p95 : Price := ⟨(7563227698,24461180928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet220 k⟩
private def p96 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p97 : Price := ⟨(4845318706,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet221 k⟩
private def p98 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p99 : Price := ⟨(3097042066,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry14 k⟩
private def p100 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p101 : Price := ⟨(4038420178,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2348 k⟩
private def p102 : Price := ⟨(485159042098,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet248 k⟩
private def p103 : Price := ⟨(7067378962,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry175 k⟩
private def p104 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p105 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p106 : Price := ⟨(246761837362,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet378 k⟩
private def p107 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p108 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p109 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p110 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p111 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p112 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p113 : Price := ⟨(41831766802,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1356 k⟩
private def p114 : Price := ⟨(16600385170,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1806 k⟩
private def p115 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p116 : Price := ⟨(301291573042,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet105 k⟩
private def p117 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p118 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p119 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p120 : Price := ⟨(25676374546,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2709 k⟩
private def p121 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121]
private def entries : Array Entry := #[
  ⟨1202,531441,0,170923591211356428683,75557863725914323419136,true,105⟩,
  ⟨178349,531441,1,1622840202657032377710369,4835703278458516698824704,false,116⟩,
  ⟨355496,531441,2,98716470198868955810,147573952589676412928,false,101⟩,
  ⟨60251,177147,3,401542583577169433735,1180591620717411303424,true,95⟩,
  ⟨119300,177147,4,203538719696974472928513,302231454903657293676544,false,104⟩,
  ⟨20885,1594323,5,15465432231601262923,1180591620717411303424,false,102⟩,
  ⟨552326,1594323,6,104702968952509021200507,302231454903657293676544,false,109⟩,
  ⟨1083767,1594323,7,1643574298029824952741506,2417851639229258349412352,false,107⟩,
  ⟨198032,531441,8,28831045185302750161187572,77371252455336267181195264,false,113⟩,
  ⟨375179,531441,9,106682544278153982854669,151115727451828646838272,false,99⟩,
  ⟨79934,531441,10,23274867057122714908521144,154742504910672534362390528,true,122⟩,
  ⟨257081,1594323,11,12183545251846825037323,75557863725914323419136,false,99⟩,
  ⟨788522,4782969,12,24912999884767733006912,151115727451828646838272,false,104⟩,
  ⟨2382845,4782969,13,4933871798542485550072033078,9903520314283042199192993792,false,120⟩,
  ⟨3977168,4782969,14,4021018181951578588770978,4835703278458516698824704,false,117⟩,
  ⟨1319963,1594323,8,128113570616230653918032998,154742504910672534362390528,false,114⟩,
  ⟨434228,531441,15,61736590330845249585016,75557863725914323419136,false,99⟩,
  ⟨138983,531441,16,154374995093780928098,590295810358705651712,false,100⟩,
  ⟨316130,531441,17,351140265213349478669,590295810358705651712,false,100⟩,
  ⟨493277,531441,18,547905535332918029239,590295810358705651712,false,100⟩,
  ⟨40568,177147,19,1081462947323161600088,4722366482869645213696,false,115⟩,
  ⟨99617,177147,20,2719319150878423044764574,4835703278458516698824704,false,113⟩,
  ⟨158666,531441,13,180467510154080358793349,604462909807314587353088,false,106⟩,
  ⟨335813,531441,7,5968049168070602415276,9444732965739290427392,false,99⟩,
  ⟨512960,531441,21,142442085780995300381,147573952589676412928,false,96⟩,
  ⟨7763,531441,22,141278300624646627780810,9671406556917033397649408,true,111⟩,
  ⟨184910,531441,23,13144845649467413126291,37778931862957161709568,false,107⟩,
  ⟨362057,531441,24,6588882671902668892880415,9671406556917033397649408,true,111⟩,
  ⟨66812,531441,25,1215879029170983671964065,9671406556917033397649408,false,118⟩,
  ⟨243959,531441,26,2167813093168942775641,4722366482869645213696,false,106⟩,
  ⟨421106,1594323,8,40871911469061364997669354,154742504910672534362390528,false,114⟩,
  ⟨952547,1594323,27,180571770389229576403260,302231454903657293676544,true,95⟩,
  ⟨1483988,1594323,28,288067162819019442478533184,309485009821345068724781056,false,114⟩,
  ⟨125861,177147,29,429464954571997634277626,604462909807314587353088,false,112⟩,
  ⟨27446,1594323,30,162590671703589076337,9444732965739290427392,false,103⟩,
  ⟨558887,4782969,31,2260196688975657564479541,19342813113834066795298816,false,118⟩,
  ⟨2153210,4782969,8,8503711972903984208573,18889465931478580854784,false,101⟩,
  ⟨3747533,4782969,8,3879783790472115736237752218,4951760157141521099596496896,false,119⟩,
  ⟨1090328,1594323,32,25836317262119130778394,37778931862957161709568,false,108⟩,
  ⟨204593,531441,33,14544065348095456152571,37778931862957161709568,false,106⟩,
  ⟨381740,531441,34,111153326636023166521730580,154742504910672534362390528,true,119⟩,
  ⟨86495,177147,13,2305780183622699248083,4722366482869645213696,false,99⟩,
  ⟨145544,177147,35,254273280054345574164002076,309485009821345068724781056,false,121⟩,
  ⟨47129,177147,8,643259089741653492927212,2417851639229258349412352,false,108⟩,
  ⟨106178,531441,36,943495856869405127646,4722366482869645213696,false,105⟩,
  ⟨283325,4782969,37,586647517924414900220513086,9903520314283042199192993792,true,128⟩,
  ⟨1877648,4782969,8,121494404875586321873484658,309485009821345068724781056,false,115⟩,
  ⟨3471971,4782969,28,1797248598528277424920628302,2475880078570760549798248448,false,117⟩,
  ⟨814766,4782969,23,13179989562155187761438380,77371252455336267181195264,false,118⟩,
  ⟨2409089,4782969,4,38057038132096950021325,75557863725914323419136,false,102⟩,
  ⟨4003412,4782969,8,64760824532379365882235726,77371252455336267181195264,false,113⟩,
  ⟨1346207,1594323,3,16332596542894413086178390,19342813113834066795298816,true,109⟩,
  ⟨460472,531441,38,4091740178782501936776,4722366482869645213696,false,105⟩,
  ⟨165227,177147,23,144330251683914179788936650,154742504910672534362390528,false,119⟩,
  ⟨14324,177147,3,391017572361359449034661,4835703278458516698824704,false,107⟩,
  ⟨73373,177147,35,125182416573804063456812,302231454903657293676544,false,111⟩,
  ⟨132422,177147,39,7229639516000741163169644,9671406556917033397649408,true,113⟩,
  ⟨34007,177147,40,58019871039657998195418,302231454903657293676544,false,101⟩,
  ⟨93056,177147,41,158763689340877096087600,302231454903657293676544,false,101⟩,
  ⟨152105,531441,42,10559387517988940184,36893488147419103232,false,97⟩,
  ⟨329252,531441,43,47935058137237630946673141,77371252455336267181195264,false,118⟩,
  ⟨506399,1594323,44,12287579270391620001178545,38685626227668133590597632,false,111⟩,
  ⟨1037840,1594323,45,3074070802361775455490,4722366482869645213696,false,112⟩,
  ⟨1569281,1594323,46,18592771853273295440222,18889465931478580854784,false,99⟩,
  ⟨53690,59049,3,8793709805446178959310166,9671406556917033397649408,true,108⟩,
  ⟨3389,19683,47,1665312659772784861714015,9671406556917033397649408,true,108⟩,
  ⟨9950,177147,48,259034625446096843,4611686018427387904,false,93⟩,
  ⟨68999,531441,49,19619985252409083441673,151115727451828646838272,false,108⟩,
  ⟨246146,531441,50,533995776390217837,1152921504606846976,false,94⟩,
  ⟨423293,531441,20,1925820856858050901341619,2417851639229258349412352,false,112⟩,
  ⟨128048,177147,51,218463729815673598542165,302231454903657293676544,true,110⟩,
  ⟨29633,59049,52,2369876530326957908840,4722366482869645213696,false,105⟩,
  ⟨49316,177147,53,84138638747381468019256,302231454903657293676544,false,113⟩,
  ⟨108365,177147,54,2888788391384383842367,4722366482869645213696,false,107⟩,
  ⟨167414,531441,55,380835033799759551738236,1208925819614629174706176,false,117⟩,
  ⟨344561,1594323,56,7973330759731404045,36893488147419103232,false,98⟩,
  ⟨876002,1594323,57,83030671942469379917214,151115727451828646838272,false,107⟩,
  ⟨1407443,1594323,58,32568989524677472867,36893488147419103232,false,98⟩,
  ⟨521708,531441,59,4635881172693407558108,4722366482869645213696,false,104⟩,
  ⟨16511,59049,37,169019104813558481808643,604462909807314587353088,true,114⟩,
  ⟨36194,531441,8,329339325703108157860450,4835703278458516698824704,false,109⟩,
  ⟨213341,531441,60,124239386785447278344661306,309485009821345068724781056,false,115⟩,
  ⟨390488,531441,61,444142688917764911301281,604462909807314587353088,false,113⟩,
  ⟨95243,177147,47,324989883741103754982031,604462909807314587353088,true,104⟩,
  ⟨154292,1594323,39,467980018083148400681191,4835703278458516698824704,false,112⟩,
  ⟨685733,1594323,62,259985138862831745869517,604462909807314587353088,false,114⟩,
  ⟨1217174,1594323,63,1845891101861079766615517,2417851639229258349412352,false,110⟩,
  ⟨331439,531441,8,6031682294137901536636574,9671406556917033397649408,false,110⟩,
  ⟨508586,531441,34,578467779986057041824190,604462909807314587353088,true,111⟩,
  ⟨55877,531441,64,31777465445468604076511,302231454903657293676544,false,102⟩,
  ⟨233024,1594323,65,172553754878499611938,1180591620717411303424,true,100⟩,
  ⟨764465,1594323,66,566084295117636713079,1180591620717411303424,true,100⟩,
  ⟨1295906,1594323,67,959614835356773814221,1180591620717411303424,true,100⟩,
  ⟨410171,4782969,68,12959172335994822214493,151115727451828646838272,false,106⟩,
  ⟨2004494,4782969,61,253324325946417484642336,604462909807314587353088,false,113⟩,
  ⟨3598817,4782969,69,56851495318606960053337,75557863725914323419136,false,110⟩,
  ⟨941612,1594323,70,22847853096600067990930177,38685626227668133590597632,false,108⟩,
  ⟨1473053,1594323,71,35743061839156112521129388,38685626227668133590597632,false,108⟩,
  ⟨114926,531441,3,65358738212541636707245,302231454903657293676544,true,103⟩,
  ⟨292073,531441,72,166102556513760734599419,302231454903657293676544,false,102⟩,
  ⟨469220,531441,8,17078167988158709279463058,19342813113834066795298816,true,111⟩,
  ⟨173975,177147,37,2431549709835010113650060403,2475880078570760549798248448,true,126⟩,
  ⟨5576,19683,8,2739913388319121905898334,9671406556917033397649408,false,110⟩,
  ⟨12137,177147,73,10353672871455092080638,151115727451828646838272,false,105⟩,
  ⟨71186,531441,74,2530232584252693376113,18889465931478580854784,false,103⟩,
  ⟨248333,1594323,75,376606772398032511760003,2417851639229258349412352,false,106⟩,
  ⟨779774,1594323,76,36954916212743290465544,75557863725914323419136,false,103⟩,
  ⟨1311215,1594323,77,497126966304384519508720,604462909807314587353088,false,125⟩,
  ⟨425480,531441,78,120985678975240644901091,151115727451828646838272,true,106⟩,
  ⟨130235,177147,79,3471796599146068436650,4722366482869645213696,false,108⟩,
  ⟨31820,59049,80,651463422119798601504020,1208925819614629174706176,false,100⟩,
  ⟨51503,177147,81,10983736409632031177841,37778931862957161709568,false,110⟩,
  ⟨110552,177147,82,23576713697284418414364,37778931862957161709568,false,110⟩,
  ⟨169601,177147,83,36169690984936805650886,37778931862957161709568,false,110⟩,
  ⟨18698,177147,3,63802206663869056743042,604462909807314587353088,true,104⟩,
  ⟨77747,531441,84,86357370854917725432,590295810358705651712,false,101⟩,
  ⟨254894,531441,80,579835168715747893253656,1208925819614629174706176,false,100⟩,
  ⟨432041,531441,85,7862483535364994278579092,9671406556917033397649408,true,110⟩,
  ⟨136796,177147,13,3646699061474573814934,4722366482869645213696,false,99⟩,
  ⟨38381,177147,86,130964752198015122004494,604462909807314587353088,false,102⟩,
  ⟨97430,4782969,37,6304282335771559211403529,309485009821345068724781056,true,123⟩,
  ⟨1691753,4782969,8,109465952276219915452996971,309485009821345068724781056,false,115⟩,
  ⟨3286076,4782969,62,207644162320965109076748,302231454903657293676544,false,113⟩,
  ⟨628871,1594323,87,1862709304012497465145,4722366482869645213696,false,106⟩,
  ⟨1160312,4782969,60,150157457925474260078265103,618970019642690137449562112,false,116⟩,
  ⟨2754635,4782969,63,712961595612741945122905309,1237940039285380274899124224,false,119⟩,
  ⟨4348958,4782969,88,4502433101498141480357120230,4951760157141521099596496896,false,124⟩,
  ⟨274577,531441,89,312305099535922635047315,604462909807314587353088,false,113⟩,
  ⟨451724,531441,90,256896368069180415415839,302231454903657293676544,false,107⟩,
  ⟨156479,1594323,91,29663334744605084087401,302231454903657293676544,false,103⟩,
  ⟨687920,4782969,92,679203922113667614476,4722366482869645213696,true,97⟩,
  ⟨2282243,4782969,93,576851477265975300874830,1208925819614629174706176,false,112⟩,
  ⟨3876566,4782969,94,3919307001883406769774242,4835703278458516698824704,false,109⟩,
  ⟨1219361,1594323,95,3611733927297551247996,4722366482869645213696,true,97⟩,
  ⟨333626,531441,96,189733822535034350154372,302231454903657293676544,false,117⟩,
  ⟨510773,531441,97,4538713138066460125727,4722366482869645213696,true,97⟩,
  ⟨58064,177147,98,1547869513532509275515,4722366482869645213696,false,103⟩,
  ⟨117113,531441,99,520331945748176280013,2361183241434822606848,false,99⟩,
  ⟨294260,531441,88,21420327341694164701939205,38685626227668133590597632,false,117⟩,
  ⟨471407,1594323,62,45754048112333612309514372,154742504910672534362390528,false,122⟩,
  ⟨1002848,4782969,8,129779844110077053907086106,618970019642690137449562112,false,116⟩,
  ⟨2597171,4782969,8,84025795997743441597567215,154742504910672534362390528,false,114⟩,
  ⟨4191494,4782969,100,135606630967967619718364057,154742504910672534362390528,false,119⟩,
  ⟨1534289,1594323,24,581702023643679564652779,604462909807314587353088,true,107⟩,
  ⟨176162,531441,8,102588172106587746787763294,309485009821345068724781056,false,115⟩,
  ⟨353309,1594323,101,1071613760661646369944677,4835703278458516698824704,false,108⟩,
  ⟨884750,14348907,13,19082772291421524879783630,309485009821345068724781056,false,115⟩,
  ⟨5667719,43046721,8,20863051474239126378048403054,158456325028528675187087900672,false,124⟩,
  ⟨20016626,43046721,88,18420456620937171193436092359,39614081257132168796771975168,false,127⟩,
  ⟨34365533,43046721,96,7720983977860000193447285,9671406556917033397649408,false,122⟩,
  ⟨10450688,14348907,14,28851982358056734382460236748,39614081257132168796771975168,false,130⟩,
  ⟨2479073,4782969,8,10025624175919558180059038,19342813113834066795298816,false,111⟩,
  ⟨4073396,4782969,8,8434293016165161187921220978,9903520314283042199192993792,false,120⟩,
  ⟨1416191,4782969,12,22908885046936840013303901,77371252455336267181195264,false,113⟩,
  ⟨3010514,4782969,23,389594420256391432589616583,618970019642690137449562112,false,121⟩,
  ⟨4604837,4782969,8,18622430004290254533525159,19342813113834066795298816,false,111⟩,
  ⟨530456,531441,102,294600975024685344000,295147905179352825856,false,104⟩,
  ⟨488,177147,103,203350545031168306,73786976294838206464,false,97⟩,
  ⟨59537,1594323,37,2958637054431993332441017747,79228162514264337593543950336,true,131⟩,
  ⟨590978,4782969,37,298746994620633672386573,2417851639229258349412352,true,116⟩,
  ⟨2185301,4782969,8,4524841128060462921826405566,9903520314283042199192993792,false,120⟩,
  ⟨3779624,4782969,8,31304058264619241286229608468,39614081257132168796771975168,false,122⟩,
  ⟨1122419,1594323,12,3404383060543307600594339,4835703278458516698824704,false,109⟩,
  ⟨236684,4782969,104,478587492784976660090783,9671406556917033397649408,false,115⟩,
  ⟨1831007,4782969,105,14462459681343702315002,37778931862957161709568,true,105⟩,
  ⟨3425330,4782969,23,27704767456251995700761556,38685626227668133590597632,false,117⟩,
  ⟨768125,1594323,106,284397257323848944874,590295810358705651712,false,105⟩,
  ⟨1299566,4782969,37,336356985584339295802536271,1237940039285380274899124224,true,125⟩,
  ⟨2893889,4782969,8,182862222984895683781471,302231454903657293676544,false,105⟩,
  ⟨4488212,4782969,107,9075393321155673013556921,9671406556917033397649408,false,110⟩,
  ⟨413831,531441,23,1882772405175950268341716,2417851639229258349412352,false,113⟩,
  ⟨118586,177147,37,1618564483479086889337895,2417851639229258349412352,true,116⟩,
  ⟨20171,1594323,108,7647599244337932891911,604462909807314587353088,false,108⟩,
  ⟨551612,1594323,109,209135235846776128676274,604462909807314587353088,false,108⟩,
  ⟨1083053,1594323,8,1603995595504743454924,2361183241434822606848,false,98⟩,
  ⟨197318,4782969,109,12767598042194602351507606,309485009821345068724781056,false,117⟩,
  ⟨1791641,4782969,108,115929267982642958593101291,309485009821345068724781056,false,117⟩,
  ⟨3385964,4782969,37,54772734480772828708673743,77371252455336267181195264,true,121⟩,
  ⟨728759,4782969,110,23024815115076849494810,151115727451828646838272,false,105⟩,
  ⟨2323082,4782969,111,300632982592251488013931939,618970019642690137449562112,false,120⟩,
  ⟨3917405,4782969,100,253478161236574100248557252,309485009821345068724781056,false,120⟩,
  ⟨1260200,4782969,112,79630902997226731620348,302231454903657293676544,false,109⟩,
  ⟨2854523,4782969,108,23087964326201066177603813,38685626227668133590597632,false,114⟩,
  ⟨4448846,4782969,109,35983173068757110707803024,38685626227668133590597632,false,114⟩,
  ⟨374465,531441,3,1744560418561598219241297110,2475880078570760549798248448,true,116⟩,
  ⟨79220,177147,47,34600451814589387751880116,77371252455336267181195264,true,111⟩,
  ⟨138269,177147,8,1842983071890303857796,2361183241434822606848,false,98⟩,
  ⟨39854,177147,37,2175855019730999380618279,9671406556917033397649408,true,118⟩,
  ⟨98903,531441,104,219712614150797953823,1180591620717411303424,false,102⟩,
  ⟨276050,531441,37,313980495047646748142035,604462909807314587353088,true,114⟩,
  ⟨453197,531441,4,65979920851210872822575952,77371252455336267181195264,false,112⟩,
  ⟨157952,177147,88,1077932423876127705714744,1208925819614629174706176,false,112⟩,
  ⟨7049,59049,86,4510005533052003597417,37778931862957161709568,false,98⟩,
  ⟨26732,59049,113,33404263321688263347,73786976294838206464,false,99⟩,
  ⟨46415,531441,7,105585635940824099806074,1208925819614629174706176,false,106⟩,
  ⟨223562,531441,114,62080189104699767012,147573952589676412928,false,94⟩,
  ⟨400709,531441,3,29169157835218460254193229,38685626227668133590597632,false,110⟩,
  ⟨105464,1594323,108,39047969890806678113,590295810358705651712,false,98⟩,
  ⟨636905,1594323,109,235813240010375228684,590295810358705651712,false,98⟩,
  ⟨1168346,1594323,115,432578510129943779254,590295810358705651712,false,98⟩,
  ⟨282611,4782969,3,9362705980005382326375428934,158456325028528675187087900672,true,122⟩,
  ⟨1876934,4782969,63,15181025632205796074724445,38685626227668133590597632,false,114⟩,
  ⟨3471257,4782969,4,224609874998094724839389376,309485009821345068724781056,false,114⟩,
  ⟨814052,1594323,76,602803326767129491081,1180591620717411303424,false,97⟩,
  ⟨1345493,1594323,8,63765367488401061902293,75557863725914323419136,false,103⟩,
  ⟨459758,1594323,93,348620424472956337822135,1208925819614629174706176,false,112⟩,
  ⟨991199,1594323,47,93949462209729091173859,151115727451828646838272,true,102⟩,
  ⟨1522640,4782969,3,1576374232245192186483509142,4951760157141521099596496896,true,117⟩,
  ⟨3116963,4782969,20,806740237823091471587251412,1237940039285380274899124224,false,121⟩,
  ⟨4711286,4782969,110,74425471043999322299415,75557863725914323419136,true,104⟩,
  ⟨164513,1594323,116,124745272692469453617296,1208925819614629174706176,false,116⟩,
  ⟨695954,4782969,8,2882057807994038109175965042,19807040628566084398385987584,false,121⟩,
  ⟨2290277,4782969,63,18524227898794400212183504,38685626227668133590597632,false,114⟩,
  ⟨3884600,4782969,8,2010843945046428463512494706,2475880078570760549798248448,false,118⟩,
  ⟨1227395,1594323,100,1861391638204444473509508,2417851639229258349412352,false,113⟩,
  ⟨341660,531441,117,6217688730258278019365016,9671406556917033397649408,true,116⟩,
  ⟨518807,4782969,104,131131818276351238221030,1208925819614629174706176,false,112⟩,
  ⟨2113130,4782969,31,273462830838388546452359890,618970019642690137449562112,false,123⟩,
  ⟨3707453,4782969,118,119946542679821314733886815,154742504910672534362390528,false,119⟩,
  ⟨1050248,1594323,63,796370728033930106231829,1208925819614629174706176,false,109⟩,
  ⟨1581689,1594323,7,2398692002477612995601142,2417851639229258349412352,false,107⟩,
  ⟨13610,531441,4,7925909848916088764879624,309485009821345068724781056,false,114⟩,
  ⟨190757,1594323,69,1157162289472546302150541,9671406556917033397649408,false,117⟩,
  ⟨722198,1594323,20,2243053811257117406566689948,4951760157141521099596496896,false,123⟩,
  ⟨1253639,4782969,3,324470044192024258869349133,1237940039285380274899124224,true,115⟩,
  ⟨2847962,4782969,100,1439681101472300163741647,2417851639229258349412352,false,113⟩,
  ⟨4442285,4782969,115,35930106366112847150065581,38685626227668133590597632,false,114⟩,
  ⟨367904,1594323,4,2231763018018883346334032,9671406556917033397649408,false,109⟩,
  ⟨899345,4782969,110,454630433638157873240318,2417851639229258349412352,true,109⟩,
  ⟨2493668,4782969,119,630290490023955328188875,1208925819614629174706176,false,111⟩,
  ⟨4087991,4782969,88,4133063052915326879030439,4835703278458516698824704,false,114⟩,
  ⟨1430786,1594323,94,555479512915001959131752683,618970019642690137449562112,false,116⟩,
  ⟨72659,177147,8,15867424935899577817029022,38685626227668133590597632,false,112⟩,
  ⟨131708,177147,12,28762633678455622347227932,38685626227668133590597632,false,112⟩,
  ⟨33293,177147,60,28400855888784693217042,151115727451828646838272,false,104⟩,
  ⟨92342,531441,29,215102163734239210600125788,1237940039285380274899124224,false,123⟩,
  ⟨269489,531441,62,627748843496032635566500530,1237940039285380274899124224,false,125⟩,
  ⟨446636,1594323,108,10837453367269021463884167,38685626227668133590597632,false,114⟩,
  ⟨978077,1594323,109,23732662109825065994083378,38685626227668133590597632,false,114⟩,
  ⟨1509518,1594323,115,36627870852381110524282588,38685626227668133590597632,false,114⟩,
  ⟨151391,531441,35,45139335294485805088714757508,158456325028528675187087900672,false,130⟩,
  ⟨328538,531441,12,1494722142089773002386644,2417851639229258349412352,false,108⟩,
  ⟨505685,4782969,8,523530851783003200972594290,4951760157141521099596496896,false,119⟩,
  ⟨2100008,4782969,8,2174117570830176900838091634,4951760157141521099596496896,false,119⟩,
  ⟨3694331,4782969,109,61195268638037609611257223318,79228162514264337593543950336,false,125⟩,
  ⟨1037126,1594323,96,24575647540254084036126,37778931862957161709568,false,114⟩,
  ⟨1568567,1594323,8,1247172094321499392678075787754,1267650600228229401496703205376,false,127⟩,
  ⟨52976,177147,8,23138044043428459280583000,77371252455336267181195264,false,113⟩,
  ⟨112025,177147,120,23330908550520204706,36893488147419103232,false,97⟩,
  ⟨171074,1594323,121,259440552130738324310378,2417851639229258349412352,false,103⟩,
  ⟨702515,1594323,8,1065391098540491107447828,2417851639229258349412352,false,108⟩,
  ⟨1233956,4782969,8,159687820369087478663277181,618970019642690137449562112,false,116⟩,
  ⟨2828279,4782969,100,22875697515624011946653908,38685626227668133590597632,false,117⟩,
  ⟨4422602,4782969,3,4578676001047047229037215062,4951760157141521099596496896,true,117⟩,
  ⟨348221,531441,62,6337088811207871024274268,9671406556917033397649408,false,118⟩,
  ⟨525368,531441,29,9560890996846882156824070,9671406556917033397649408,false,116⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1202_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.leaf 3) (.leaf 4)) (.split (.split (.split (.leaf 5) (.leaf 6) (.leaf 7)) (.leaf 8) (.leaf 9)) (.split (.leaf 10) (.split (.leaf 11) (.split (.leaf 12) (.leaf 13) (.leaf 14)) (.leaf 15)) (.leaf 16)) (.split (.leaf 17) (.leaf 18) (.leaf 19))) (.split (.leaf 20) (.leaf 21) (.split (.leaf 22) (.leaf 23) (.leaf 24)))) (.split (.split (.split (.leaf 25) (.leaf 26) (.leaf 27)) (.split (.leaf 28) (.leaf 29) (.split (.leaf 30) (.leaf 31) (.leaf 32))) (.leaf 33)) (.split (.split (.split (.leaf 34) (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.leaf 38)) (.leaf 39) (.leaf 40)) (.leaf 41) (.leaf 42)) (.split (.leaf 43) (.split (.leaf 44) (.split (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.split (.leaf 48) (.leaf 49) (.leaf 50)) (.leaf 51)) (.leaf 52)) (.leaf 53))) (.split (.split (.leaf 54) (.leaf 55) (.leaf 56)) (.split (.leaf 57) (.leaf 58) (.split (.leaf 59) (.leaf 60) (.split (.leaf 61) (.leaf 62) (.leaf 63)))) (.leaf 64))) (.split (.leaf 65) (.split (.split (.leaf 66) (.split (.leaf 67) (.leaf 68) (.leaf 69)) (.leaf 70)) (.leaf 71) (.split (.leaf 72) (.leaf 73) (.split (.leaf 74) (.split (.leaf 75) (.leaf 76) (.leaf 77)) (.leaf 78)))) (.split (.leaf 79) (.split (.split (.leaf 80) (.leaf 81) (.leaf 82)) (.leaf 83) (.split (.split (.leaf 84) (.leaf 85) (.leaf 86)) (.leaf 87) (.leaf 88))) (.split (.split (.leaf 89) (.split (.leaf 90) (.leaf 91) (.leaf 92)) (.split (.split (.leaf 93) (.leaf 94) (.leaf 95)) (.leaf 96) (.leaf 97))) (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.leaf 101)))) (.split (.leaf 102) (.split (.split (.leaf 103) (.split (.leaf 104) (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.leaf 108)) (.leaf 109)) (.leaf 110) (.split (.leaf 111) (.leaf 112) (.leaf 113))) (.split (.split (.leaf 114) (.split (.leaf 115) (.leaf 116) (.leaf 117)) (.leaf 118)) (.split (.leaf 119) (.split (.split (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.leaf 123) (.split (.leaf 124) (.leaf 125) (.leaf 126))) (.leaf 127) (.leaf 128)) (.split (.split (.leaf 129) (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133)) (.leaf 134) (.leaf 135))) (.split (.leaf 136) (.split (.leaf 137) (.leaf 138) (.split (.leaf 139) (.split (.leaf 140) (.leaf 141) (.leaf 142)) (.leaf 143))) (.split (.leaf 144) (.split (.leaf 145) (.split (.split (.leaf 146) (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.leaf 150)) (.leaf 151) (.leaf 152)) (.split (.leaf 153) (.leaf 154) (.leaf 155))) (.leaf 156))))))
theorem sector1202_2187 : Span 1202 2187 := section_paid cover1202_2187 paths (by decide +kernel)
private def cover488_6561 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 157) (.split (.split (.leaf 158) (.split (.leaf 159) (.leaf 160) (.leaf 161)) (.leaf 162)) (.split (.split (.leaf 163) (.leaf 164) (.leaf 165)) (.leaf 166) (.split (.leaf 167) (.leaf 168) (.leaf 169))) (.leaf 170)) (.leaf 171)) (.split (.split (.split (.leaf 172) (.leaf 173) (.leaf 174)) (.split (.split (.leaf 175) (.leaf 176) (.leaf 177)) (.split (.leaf 178) (.leaf 179) (.leaf 180)) (.split (.leaf 181) (.leaf 182) (.leaf 183))) (.leaf 184)) (.leaf 185) (.leaf 186)) (.split (.leaf 187) (.split (.leaf 188) (.leaf 189) (.leaf 190)) (.leaf 191))) (.split (.leaf 192) (.leaf 193) (.split (.split (.leaf 194) (.leaf 195) (.leaf 196)) (.split (.split (.leaf 197) (.leaf 198) (.leaf 199)) (.split (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203) (.leaf 204)) (.split (.leaf 205) (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209)))) (.split (.split (.leaf 210) (.split (.leaf 211) (.leaf 212) (.leaf 213)) (.leaf 214)) (.leaf 215) (.split (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.leaf 219) (.leaf 220))))) (.split (.split (.split (.leaf 221) (.split (.leaf 222) (.leaf 223) (.split (.leaf 224) (.leaf 225) (.leaf 226))) (.split (.leaf 227) (.split (.leaf 228) (.leaf 229) (.leaf 230)) (.leaf 231))) (.leaf 232) (.leaf 233)) (.split (.leaf 234) (.split (.leaf 235) (.leaf 236) (.split (.leaf 237) (.leaf 238) (.leaf 239))) (.split (.leaf 240) (.leaf 241) (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.leaf 246)))) (.split (.leaf 247) (.leaf 248) (.split (.split (.leaf 249) (.leaf 250) (.split (.leaf 251) (.leaf 252) (.leaf 253))) (.leaf 254) (.leaf 255)))))
theorem sector488_6561 : Span 488 6561 := section_paid cover488_6561 paths (by decide +kernel)
#print axioms sector1202_2187
end CollatzConjecture.Row314Shared32DirectPage0700
