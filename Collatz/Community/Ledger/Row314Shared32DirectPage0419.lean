import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13Last32And33Prices
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry3
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C43
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C72
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C85
import Collatz.Community.Ledger.Row314Common34F0
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F20
import Collatz.Community.Ledger.Row314Exact30ComplementWallet005
import Collatz.Community.Ledger.Row314Exact30ComplementWallet016
import Collatz.Community.Ledger.Row314Exact30ComplementWallet028
import Collatz.Community.Ledger.Row314Exact30ComplementWallet043
import Collatz.Community.Ledger.Row314Exact30ComplementWallet055
import Collatz.Community.Ledger.Row314Exact30ComplementWallet133
import Collatz.Community.Ledger.Row314Exact30ComplementWallet182
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor020
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0419
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p1 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p2 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p3 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p4 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p5 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p6 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p7 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p8 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p9 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p10 : Price := ⟨(92420486866,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry492 k⟩
private def p11 : Price := ⟨(33994802478898,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet649 k⟩
private def p12 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p13 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p14 : Price := ⟨(71521441426,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1177 k⟩
private def p15 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p16 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p17 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p18 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p19 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p20 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p21 : Price := ⟨(7536119698,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry143 k⟩
private def p22 : Price := ⟨(321993640594,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry314 k⟩
private def p23 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p24 : Price := ⟨(421141906,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry341 k⟩
private def p25 : Price := ⟨(3029483314,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 k⟩
private def p26 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p27 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p28 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p29 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p30 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p31 : Price := ⟨(506076562,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2097 k⟩
private def p32 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p33 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p34 : Price := ⟨(2035227769138,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray394 k⟩
private def p35 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p36 : Price := ⟨(18246664594,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry378 k⟩
private def p37 : Price := ⟨(10811852434,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1393 k⟩
private def p38 : Price := ⟨(3564095122,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1394 k⟩
private def p39 : Price := ⟨(12650494258,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet224 k⟩
private def p40 : Price := ⟨(18217313938,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1238 k⟩
private def p41 : Price := ⟨(4856202187570,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet229 k⟩
private def p42 : Price := ⟨(2382301025074,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet235 k⟩
private def p43 : Price := ⟨(7330103350066,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet130 k⟩
private def p44 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p45 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p46 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p47 : Price := ⟨(3721799314,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1237 k⟩
private def p48 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p49 : Price := ⟨(6137718418,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry999 k⟩
private def p50 : Price := ⟨(45706174216498,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13Last32And33Prices.wallet268 k⟩
private def p51 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p52 : Price := ⟨(144273614482,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2328 k⟩
private def p53 : Price := ⟨(86291555986,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2329 k⟩
private def p54 : Price := ⟨(13385475730,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry998 k⟩
private def p55 : Price := ⟨(895361842,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet254 k⟩
private def p56 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p57 : Price := ⟨(10181292562,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry103 k⟩
private def p58 : Price := ⟨(6436980370,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry889 k⟩
private def p59 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p60 : Price := ⟨(13684737682,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry890 k⟩
private def p61 : Price := ⟨(32186581714,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry229 k⟩
private def p62 : Price := ⟨(1265698450,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry114 k⟩
private def p63 : Price := ⟨(2171668114,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry200 k⟩
private def p64 : Price := ⟨(4072282509106,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1047 k⟩
private def p65 : Price := ⟨(50338020178,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry907 k⟩
private def p66 : Price := ⟨(39466384210,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry3.carry402 k⟩
private def p67 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p68 : Price := ⟨(82683784594,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry7 k⟩
private def p69 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p70 : Price := ⟨(12610662418,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1475 k⟩
private def p71 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p72 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p73 : Price := ⟨(141279326866,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1102 k⟩
private def p74 : Price := ⟨(179934032530,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1101 k⟩
private def p75 : Price := ⟨(230398267186,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet594 k⟩
private def p76 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p77 : Price := ⟨(307695158578,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet492 k⟩
private def p78 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p79 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p80 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p81 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p82 : Price := ⟨(485957209906,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet657 k⟩
private def p83 : Price := ⟨(5433759534898,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet652 k⟩
private def p84 : Price := ⟨(2959858372402,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet651 k⟩
private def p85 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p86 : Price := ⟨(10802599570,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry525 k⟩
private def p87 : Price := ⟨(123387630994,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1017 k⟩
private def p88 : Price := ⟨(4525026706,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry234 k⟩
private def p89 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p90 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p91 : Price := ⟨(2666778418,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet225 k⟩
private def p92 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p93 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p94 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p95 : Price := ⟨(1045727771698,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4385 k⟩
private def p96 : Price := ⟨(592630354,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1398 k⟩
private def p97 : Price := ⟨(536323474,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1055 k⟩
private def p98 : Price := ⟨(41022275986,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry118 k⟩
private def p99 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p100 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p101 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p102 : Price := ⟨(111707587252018,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet8 k⟩
private def p103 : Price := ⟨(190872424451890,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet10 k⟩
private def p104 : Price := ⟨(32542750052146,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet9 k⟩
private def p105 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p106 : Price := ⟨(12614730130,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry370 k⟩
private def p107 : Price := ⟨(211915262098,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry164 k⟩
private def p108 : Price := ⟨(151850198674,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2725 k⟩
private def p109 : Price := ⟨(35886081682,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1340 k⟩
private def p110 : Price := ⟨(22541712274,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry340 k⟩
private def p111 : Price := ⟨(113195493010,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray677 k⟩
private def p112 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p113 : Price := ⟨(259970723218,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry233 k⟩
private def p114 : Price := ⟨(414589545874,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray129 k⟩
private def p115 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p116 : Price := ⟨(183695067442,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet163 k⟩
private def p117 : Price := ⟨(11032602418,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet193 k⟩
private def p118 : Price := ⟨(22126097912626,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet615 k⟩
private def p119 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p120 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p121 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p122 : Price := ⟨(7985520658,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1024 k⟩
private def p123 : Price := ⟨(9047974546,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2726 k⟩
private def p124 : Price := ⟨(30791246482,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3192 k⟩
private def p125 : Price := ⟨(85268089234,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 k⟩
private def p126 : Price := ⟨(15317075602,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2438 k⟩
private def p127 : Price := ⟨(8069318290,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1732 k⟩
private def p128 : Price := ⟨(196875703090,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet258 k⟩
private def p129 : Price := ⟨(5653399186,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry634 k⟩
private def p130 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p131 : Price := ⟨(71060155282,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry195 k⟩
private def p132 : Price := ⟨(737763346,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1023 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132]
private def entries : Array Entry := #[
  ⟨692,19683,0,664295251444624382366,18889465931478580854784,false,101⟩,
  ⟨7253,59049,1,1187973784792886272107142,9671406556917033397649408,true,108⟩,
  ⟨26936,177147,0,91911999383997862597019,604462909807314587353088,false,106⟩,
  ⟨85985,177147,1,573046164036007926525,1180591620717411303424,true,95⟩,
  ⟨145034,531441,2,10310151512268213628451,37778931862957161709568,true,110⟩,
  ⟨322181,4782969,3,20358336711040534102200,302231454903657293676544,false,104⟩,
  ⟨1916504,4782969,4,15137769376532453999297,37778931862957161709568,false,109⟩,
  ⟨3510827,4782969,5,13865373332092420617910,18889465931478580854784,false,105⟩,
  ⟨853622,4782969,2,215758437912454266931710,1208925819614629174706176,true,115⟩,
  ⟨2447945,4782969,6,40549332491785382035484584944,79228162514264337593543950336,true,126⟩,
  ⟨4042268,4782969,7,2092459999891880038541641805,2475880078570760549798248448,false,120⟩,
  ⟨1385063,4782969,2,179242766838142155496765163,618970019642690137449562112,true,124⟩,
  ⟨2979386,4782969,8,96391526679759716994987991,154742504910672534362390528,false,112⟩,
  ⟨4573709,4782969,9,36126064855953099393502,37778931862957161709568,true,107⟩,
  ⟨499328,531441,10,8874026521893247025374,9444732965739290427392,false,107⟩,
  ⟨46619,59049,11,3728309646518998309182,4722366482869645213696,false,114⟩,
  ⟨13814,4782969,12,893856597862409211373448,309485009821345068724781056,false,120⟩,
  ⟨1608137,4782969,0,104055526538310765452967134,309485009821345068724781056,false,115⟩,
  ⟨3202460,4782969,13,3315475143660145947112982379,4951760157141521099596496896,false,121⟩,
  ⟨545255,1594323,14,51681269401384562439313,151115727451828646838272,true,110⟩,
  ⟨1076696,1594323,15,6531403427327623128665713,9671406556917033397649408,false,115⟩,
  ⟨190961,1594323,1,593100689713120208767779678,4951760157141521099596496896,true,117⟩,
  ⟨722402,1594323,16,8764403940469898080598762,19342813113834066795298816,false,116⟩,
  ⟨1253843,1594323,17,1901501038968490043212272,2417851639229258349412352,false,108⟩,
  ⟨368108,4782969,18,11909336070092133076975181,154742504910672534362390528,false,114⟩,
  ⟨1962431,4782969,19,1015842736645060979164346723,2475880078570760549798248448,true,116⟩,
  ⟨3556754,4782969,20,920568048084323914548551003,1237940039285380274899124224,false,124⟩,
  ⟨899549,1594323,21,170525084336915190140082,302231454903657293676544,true,109⟩,
  ⟨1430990,1594323,22,135634451319067144016128,151115727451828646838272,true,111⟩,
  ⟨72863,177147,8,1988996845042709452323316,4835703278458516698824704,false,107⟩,
  ⟨131912,531441,23,75018707038796146220794,302231454903657293676544,false,104⟩,
  ⟨309059,531441,24,351525050680030488225954,604462909807314587353088,true,98⟩,
  ⟨486206,1594323,0,23595207990718663851106866,77371252455336267181195264,false,113⟩,
  ⟨1017647,4782969,25,1028867197413140685656358,4835703278458516698824704,false,114⟩,
  ⟨2611970,4782969,26,2640768290232646251931259,4835703278458516698824704,false,116⟩,
  ⟨4206293,4782969,27,2126334691526075909103081,2417851639229258349412352,true,113⟩,
  ⟨1549088,1594323,18,293656417816182976452748,302231454903657293676544,false,105⟩,
  ⟨33497,177147,28,914396116496372408140049,4835703278458516698824704,false,115⟩,
  ⟨92546,531441,2,3449237789785945394401186815,19807040628566084398385987584,true,129⟩,
  ⟨269693,531441,29,37445070840323866135,73786976294838206464,false,98⟩,
  ⟨446840,1594323,7,727621371698144214748373739159261,2596148429267413814265248164610048,false,140⟩,
  ⟨978281,1594323,12,2967201511289829052059716,4835703278458516698824704,false,114⟩,
  ⟨1509722,1594323,30,150048034131454676773592409935,158456325028528675187087900672,false,124⟩,
  ⟨151595,1594323,31,57474976418546993620692,604462909807314587353088,true,98⟩,
  ⟨683036,1594323,6,530355431466977667901551152,1237940039285380274899124224,true,120⟩,
  ⟨1214477,1594323,0,14734407987949548326061359,19342813113834066795298816,false,111⟩,
  ⟨328742,1594323,0,127628822479557692295317982,618970019642690137449562112,false,116⟩,
  ⟨860183,1594323,32,326125158555131254666507,604462909807314587353088,false,108⟩,
  ⟨1391624,1594323,33,527612795157569450450870,604462909807314587353088,false,108⟩,
  ⟨505889,531441,34,2247657040861395986057,2361183241434822606848,false,109⟩,
  ⟨53180,177147,35,1451696480769540930231683,4835703278458516698824704,false,107⟩,
  ⟨112229,177147,2,1531798786794523248253263,2417851639229258349412352,true,116⟩,
  ⟨171278,531441,36,24351555554211208660319,75557863725914323419136,false,107⟩,
  ⟨348425,1594323,37,264200054024085243377949,1208925819614629174706176,false,108⟩,
  ⟨879866,4782969,2,910916713443275618913855891,4951760157141521099596496896,true,127⟩,
  ⟨2474189,4782969,12,78170881118482950402201,151115727451828646838272,false,109⟩,
  ⟨4068512,4782969,2,16848360606150492074579430223,19807040628566084398385987584,true,129⟩,
  ⟨1411307,1594323,38,1070150600433838026515400,1208925819614629174706176,false,108⟩,
  ⟨525572,531441,39,291888534003206084400,295147905179352825856,false,103⟩,
  ⟨2879,177147,40,153506933299260495654,9444732965739290427392,false,101⟩,
  ⟨61928,1594323,41,91715312644787702910,2361183241434822606848,false,109⟩,
  ⟨593369,1594323,42,878776393123061905193,2361183241434822606848,false,109⟩,
  ⟨1124810,1594323,43,1665837473601336107475,2361183241434822606848,false,109⟩,
  ⟨239075,531441,44,69612799158690598814664632,154742504910672534362390528,false,113⟩,
  ⟨416222,1594323,0,646366048687545476989129330,2475880078570760549798248448,false,118⟩,
  ⟨947663,1594323,45,183957426026391540865235129,309485009821345068724781056,false,114⟩,
  ⟨1479104,4782969,26,98003318090014684879130356365,316912650057057350374175801344,false,132⟩,
  ⟨3073427,4782969,0,795472141050913287775479778,1237940039285380274899124224,false,117⟩,
  ⟨4667750,4782969,46,19329901133003307403869667092,19807040628566084398385987584,false,129⟩,
  ⟨120977,177147,47,6449995577125454113916,9444732965739290427392,false,101⟩,
  ⟨22562,59049,48,57740241948974052737522,151115727451828646838272,false,104⟩,
  ⟨42245,177147,49,2252336481241325035075,9444732965739290427392,false,101⟩,
  ⟨101294,531441,50,225024200131434243508,1180591620717411303424,false,113⟩,
  ⟨278441,531441,51,158350013534866264230377,302231454903657293676544,false,112⟩,
  ⟨455588,1594323,52,5271277503175564821,18446744073709551616,false,95⟩,
  ⟨987029,1594323,32,1496867431305980415464275,2417851639229258349412352,false,110⟩,
  ⟨1518470,1594323,53,17569106885648599232,18446744073709551616,false,95⟩,
  ⟨160343,177147,54,8548825125067518653336,9444732965739290427392,false,101⟩,
  ⟨9440,531441,55,41942654829689271018,2361183241434822606848,true,98⟩,
  ⟨186587,531441,56,848899824955354596660489,2417851639229258349412352,false,113⟩,
  ⟨363734,531441,57,51714074105159605618688,75557863725914323419136,false,106⟩,
  ⟨68489,1594323,58,6339507256717652884,147573952589676412928,false,95⟩,
  ⟨599930,1594323,59,14557072532861036927900538,38685626227668133590597632,true,107⟩,
  ⟨1131371,1594323,60,104722142316501928169,147573952589676412928,false,95⟩,
  ⟨245636,1594323,61,11641145907207696434441,75557863725914323419136,false,108⟩,
  ⟨777077,1594323,62,147308401930049883629950,302231454903657293676544,false,103⟩,
  ⟨1308518,1594323,63,248052220231268981522131,302231454903657293676544,false,103⟩,
  ⟨422783,1594323,64,626139503092998581003,2361183241434822606848,false,110⟩,
  ⟨954224,1594323,65,1413200583571272783285,2361183241434822606848,true,98⟩,
  ⟨1485665,1594323,66,2200261664049546985568,2361183241434822606848,true,98⟩,
  ⟨127538,177147,19,849975062722808108810,1180591620717411303424,true,95⟩,
  ⟨29123,531441,67,16562417407224570900640,302231454903657293676544,false,109⟩,
  ⟨206270,1594323,68,39102078569481222930938,302231454903657293676544,false,108⟩,
  ⟨737711,1594323,56,34961474217675080205780,75557863725914323419136,false,108⟩,
  ⟨1269152,1594323,69,3759214299561240917425,4722366482869645213696,false,98⟩,
  ⟨383417,1594323,3,37213875884315778847574072,154742504910672534362390528,false,113⟩,
  ⟨914858,4782969,0,29598236951513318989456276,154742504910672534362390528,false,114⟩,
  ⟨2509181,4782969,2,10147383990217187138781639,19342813113834066795298816,true,119⟩,
  ⟨4103504,4782969,3,4148747090373802350970328,4835703278458516698824704,false,108⟩,
  ⟨1446299,1594323,70,274170987938992451346030,302231454903657293676544,false,109⟩,
  ⟨88172,177147,7,601724282091571242376280,1208925819614629174706176,false,109⟩,
  ⟨147221,177147,0,251174888824111908486222,302231454903657293676544,false,105⟩,
  ⟨48806,531441,71,216845117158194649303,2361183241434822606848,true,99⟩,
  ⟨225953,531441,72,1003906197636468851586,2361183241434822606848,true,99⟩,
  ⟨403100,531441,28,229243811598687110895246,302231454903657293676544,false,111⟩,
  ⟨107855,1594323,73,319465873767301811153,4722366482869645213696,false,104⟩,
  ⟨639296,1594323,74,1893588034723850215718,4722366482869645213696,false,104⟩,
  ⟨1170737,1594323,12,3550935240376728187171725,4835703278458516698824704,false,114⟩,
  ⟨285002,531441,75,40520316516135261408447,75557863725914323419136,false,110⟩,
  ⟨462149,531441,0,33641610798817298371324620,38685626227668133590597632,false,112⟩,
  ⟨166904,531441,48,1518699528486319685957392,4835703278458516698824704,false,109⟩,
  ⟨344051,531441,76,195662538831614078264519,302231454903657293676544,false,110⟩,
  ⟨521198,531441,77,9262698660401036754896,9444732965739290427392,false,110⟩,
  ⟨16001,59049,2,167729584396032149185162959,618970019642690137449562112,true,124⟩,
  ⟨35684,59049,1,1426898667438235708878,2361183241434822606848,true,96⟩,
  ⟨55367,177147,0,24182344339909398922979076,77371252455336267181195264,false,113⟩,
  ⟨114416,1594323,78,5552529091669054220375460,77371252455336267181195264,false,121⟩,
  ⟨645857,4782969,79,40811128355183780313507,302231454903657293676544,true,111⟩,
  ⟨2240180,4782969,30,36238066344039136820656133,77371252455336267181195264,false,113⟩,
  ⟨3834503,4782969,56,124056967658302451762109556,154742504910672534362390528,false,119⟩,
  ⟨1177298,1594323,19,14283341015473308085293075,19342813113834066795298816,true,109⟩,
  ⟨291563,4782969,80,75463119573545336393817899,1237940039285380274899124224,false,122⟩,
  ⟨1885886,4782969,1,3998595476155095133062725382102,10141204801825835211973625643008,true,128⟩,
  ⟨3480209,4782969,2,230593658648865839699602276127,316912650057057350374175801344,true,133⟩,
  ⟨823004,4782969,81,203144085719562986420,1180591620717411303424,false,107⟩,
  ⟨2417327,4782969,23,78207336573658737876956850,154742504910672534362390528,false,113⟩,
  ⟨4011650,4782969,1,32447042885970728999438350,38685626227668133590597632,true,110⟩,
  ⟨1354445,1594323,7,137846157245706778589818453716701,162259276829213363391578010288128,false,136⟩,
  ⟨468710,531441,0,1066225347581739699717466,1208925819614629174706176,false,107⟩,
  ⟨173465,531441,82,770702914531795013873,2361183241434822606848,false,109⟩,
  ⟨350612,531441,83,1557763995010069216155,2361183241434822606848,false,109⟩,
  ⟨527759,531441,84,2344825075488343418438,2361183241434822606848,false,109⟩,
  ⟨5066,59049,26,3319094167776429029515917,38685626227668133590597632,false,119⟩,
  ⟨24749,531441,85,1801589212259163728857395,38685626227668133590597632,false,112⟩,
  ⟨201896,531441,44,3674199488703802064764156,9671406556917033397649408,false,109⟩,
  ⟨379043,1594323,80,574833472861901099776112,2417851639229258349412352,true,113⟩,
  ⟨910484,1594323,86,10787375150559795960262,18889465931478580854784,false,105⟩,
  ⟨1441925,1594323,80,1093367282840703333025532,1208925819614629174706176,false,112⟩,
  ⟨83798,531441,56,95312376975695498524849,604462909807314587353088,false,111⟩,
  ⟨260945,531441,85,4748800217250139108947423,9671406556917033397649408,false,110⟩,
  ⟨438092,531441,27,498287650180571890093576,604462909807314587353088,true,111⟩,
  ⟨142847,531441,87,10154682656865097736643,37778931862957161709568,false,109⟩,
  ⟨319994,531441,88,11373829972258742486582,18889465931478580854784,false,101⟩,
  ⟨497141,531441,0,70681274464339744419378,75557863725914323419136,false,103⟩,
  ⟨44432,531441,27,6169109694775161338,73786976294838206464,true,98⟩,
  ⟨221579,531441,12,15751561451377269841764,37778931862957161709568,false,107⟩,
  ⟨398726,531441,32,453512619824474513252605,604462909807314587353088,false,108⟩,
  ⟨103481,531441,89,117699892153744186945332,604462909807314587353088,false,97⟩,
  ⟨280628,531441,90,319187528756182382729695,604462909807314587353088,false,97⟩,
  ⟨457775,531441,91,2033887364682111634820,2361183241434822606848,true,100⟩,
  ⟨162530,531441,0,23662392024049952282469146,77371252455336267181195264,false,113⟩,
  ⟨339677,531441,92,193175037145164223995576,302231454903657293676544,true,113⟩,
  ⟨516824,4782969,20,4180179277459673911292386,38685626227668133590597632,false,119⟩,
  ⟨2111147,4782969,12,546412416640502990127732505,1237940039285380274899124224,false,122⟩,
  ⟨3705470,4782969,48,959059096402296415094110132,1237940039285380274899124224,false,117⟩,
  ⟨1048265,4782969,0,8682068164244502618137940458,39614081257132168796771975168,false,122⟩,
  ⟨2642588,4782969,27,2735845239577736527132779105,4951760157141521099596496896,true,124⟩,
  ⟨4236911,4782969,93,8567249919189277787106007,9671406556917033397649408,true,113⟩,
  ⟨1579706,1594323,94,598921176835798606160562,604462909807314587353088,false,97⟩,
  ⟨11627,59049,0,487519813245553741200034154,2475880078570760549798248448,true,118⟩,
  ⟨31310,1594323,95,185480919275515604532,9444732965739290427392,false,111⟩,
  ⟨562751,1594323,46,13334900964754449654652,37778931862957161709568,false,110⟩,
  ⟨1094192,1594323,96,25927878252406836891175,37778931862957161709568,false,104⟩,
  ⟨208457,531441,97,14818748318958574490911,37778931862957161709568,false,98⟩,
  ⟨385604,531441,2,57486555179355391608610280339,79228162514264337593543950336,true,131⟩,
  ⟨90359,531441,28,102774882035045061331679,604462909807314587353088,false,112⟩,
  ⟨267506,531441,98,9508203707421351784876,18889465931478580854784,false,108⟩,
  ⟨444653,4782969,99,28097230846662302938911,302231454903657293676544,true,111⟩,
  ⟨2038976,4782969,2,1030728393183051206648722,2417851639229258349412352,true,116⟩,
  ⟨3633299,4782969,100,14693431516742431918289530,19342813113834066795298816,false,119⟩,
  ⟨976094,4782969,2,8084324825659517903783644159,39614081257132168796771975168,true,130⟩,
  ⟨2570417,4782969,2,85156074312147630010830612107,158456325028528675187087900672,true,132⟩,
  ⟨4164740,4782969,2,8421316486917553003328036,9671406556917033397649408,true,118⟩,
  ⟨1507535,1594323,80,285779329142425104601096,302231454903657293676544,true,110⟩,
  ⟨149408,177147,101,31863267669223336236212,37778931862957161709568,false,98⟩,
  ⟨50993,177147,3,43499888759210763368032,151115727451828646838272,true,103⟩,
  ⟨110042,177147,26,384498884238623999238649021,618970019642690137449562112,false,123⟩,
  ⟨169091,531441,102,375634653803202763698,1180591620717411303424,false,113⟩,
  ⟨346238,531441,103,769165194042339864839,1180591620717411303424,false,113⟩,
  ⟨523385,531441,104,1162695734281476965981,1180591620717411303424,false,113⟩,
  ⟨18188,177147,105,242429606041404731912,2361183241434822606848,false,106⟩,
  ⟨77237,177147,80,131774807874518903577034,302231454903657293676544,false,110⟩,
  ⟨136286,177147,7,465037252351476002938424,604462909807314587353088,false,108⟩,
  ⟨37871,59049,26,1514349898602488398021,2361183241434822606848,false,105⟩,
  ⟨57554,59049,0,154445076403237742360087602548,158456325028528675187087900672,false,124⟩,
  ⟨2967,19683,106,21725288521854626,144115188075855872,false,86⟩,
  ⟨9528,177147,3,8128058365300198463467,151115727451828646838272,false,103⟩,
  ⟨68577,531441,17,4874997292992478950796,37778931862957161709568,false,102⟩,
  ⟨245724,531441,26,8943602985290171487907431,19342813113834066795298816,false,118⟩,
  ⟨422871,531441,100,30060951868297253423841,37778931862957161709568,false,110⟩,
  ⟨127626,531441,26,9072656388876608029637,37778931862957161709568,false,109⟩,
  ⟨304773,531441,1,90872253992000270960835869085,158456325028528675187087900672,false,122⟩,
  ⟨481920,531441,107,17129305482090691251340,18889465931478580854784,true,108⟩,
  ⟨29211,531441,108,64892434241762278069,1180591620717411303424,false,101⟩,
  ⟨206358,531441,109,458422974480899379211,1180591620717411303424,false,101⟩,
  ⟨383505,531441,110,6815628117760291842820,9444732965739290427392,true,106⟩,
  ⟨88260,531441,111,196069280988141311783,1180591620717411303424,false,101⟩,
  ⟨265407,531441,28,38640013883950918069451860,77371252455336267181195264,false,119⟩,
  ⟨442554,531441,0,983130361466415514066,1180591620717411303424,true,97⟩,
  ⟨147309,177147,32,64339206681628576087558394,77371252455336267181195264,false,115⟩,
  ⟨48894,4782969,112,24716640671035988796555,2417851639229258349412352,false,115⟩,
  ⟨1643217,4782969,0,415333593540394385967002,1208925819614629174706176,false,107⟩,
  ⟨3237540,4782969,0,6703586236377258209572705002,9903520314283042199192993792,false,120⟩,
  ⟨580335,1594323,2,110012558552857593690884,302231454903657293676544,true,113⟩,
  ⟨1111776,4782969,0,36832346436023386825568153970,158456325028528675187087900672,false,124⟩,
  ⟨2706099,4782969,80,170995943919244661753203,302231454903657293676544,false,110⟩,
  ⟨4300422,4782969,0,34782689564219361234609519,38685626227668133590597632,false,112⟩,
  ⟨226041,531441,59,16849310719165672362909419482,39614081257132168796771975168,true,117⟩,
  ⟨403188,1594323,46,2445801145145105953925252,9671406556917033397649408,false,118⟩,
  ⟨934629,1594323,56,5536722002718864342260,9444732965739290427392,false,105⟩,
  ⟨1466070,1594323,29,8893405516423128219024858,9671406556917033397649408,false,115⟩,
  ⟨107943,1594323,113,9991454023761152347,147573952589676412928,false,100⟩,
  ⟨639384,1594323,114,59182771553653289989,147573952589676412928,false,100⟩,
  ⟨1170825,1594323,115,56819234417433865163088567,77371252455336267181195264,false,113⟩,
  ⟨285090,1594323,51,6755471325966984079959,37778931862957161709568,false,109⟩,
  ⟨816531,1594323,116,19348448613619371316482,37778931862957161709568,false,110⟩,
  ⟨1347972,1594323,33,7985356475317939638251,9444732965739290427392,false,102⟩,
  ⟨462237,4782969,19,14954674069300719832815971,154742504910672534362390528,true,112⟩,
  ⟨2056560,43046721,117,59142674701799909292100359,1237940039285380274899124224,false,121⟩,
  ⟨16405467,129140163,13,4914472442329097231859114,38685626227668133590597632,false,114⟩,
  ⟨59452188,129140163,32,17809681184885141762058325,38685626227668133590597632,false,114⟩,
  ⟨102498909,129140163,33,30704889927441186292257536,38685626227668133590597632,false,114⟩,
  ⟨30754374,43046721,118,1727414129346458514111034,2417851639229258349412352,true,121⟩,
  ⟨6839529,43046721,15,25176520698333574521287466965,158456325028528675187087900672,false,129⟩,
  ⟨21188436,43046721,119,19041820241172639872310398,38685626227668133590597632,false,116⟩,
  ⟨35537343,43046721,120,15968514491864342201254798,19342813113834066795298816,false,113⟩,
  ⟨11622498,43046721,13,2673923689677297540824134770,9903520314283042199192993792,false,122⟩,
  ⟨25971405,43046721,32,5975097127771644940555132701,9903520314283042199192993792,false,122⟩,
  ⟨40320312,43046721,7,1159533820733249042535766333,1237940039285380274899124224,false,119⟩,
  ⟨3650883,4782969,2,30237784066495763475048880169,39614081257132168796771975168,true,130⟩,
  ⟨993678,4782969,99,16074142863021056269874175,77371252455336267181195264,true,119⟩,
  ⟨2588001,4782969,0,1308267510879160791571018,2417851639229258349412352,false,108⟩,
  ⟨4182324,4782969,2,16913744458311308597667615,19342813113834066795298816,true,119⟩,
  ⟨1525119,1594323,3,144556339988623550527384,151115727451828646838272,false,103⟩,
  ⟨166992,531441,15,3039000521249969685042695,9671406556917033397649408,false,115⟩,
  ⟨344139,1594323,121,8350403609185307756789994,38685626227668133590597632,true,119⟩,
  ⟨875580,1594323,119,331962692995958629484206,604462909807314587353088,false,110⟩,
  ⟨1407021,1594323,0,2185012550035033396300056138,2475880078570760549798248448,false,118⟩,
  ⟨521286,531441,18,9486604892527991950142300,9671406556917033397649408,false,110⟩,
  ⟨16089,59049,122,39267360190808402,144115188075855872,false,84⟩,
  ⟨35772,177147,3,61031147086697773767904,302231454903657293676544,false,104⟩,
  ⟨94821,1594323,123,561718629819155804375,9444732965739290427392,false,100⟩,
  ⟨626262,1594323,124,3709962951732252613505,9444732965739290427392,false,100⟩,
  ⟨1157703,1594323,125,1714551818411337355658,2361183241434822606848,false,104⟩,
  ⟨271968,1594323,0,3299601210962305175726964,19342813113834066795298816,false,111⟩,
  ⟨803409,1594323,126,19037510902813139532864,37778931862957161709568,false,103⟩,
  ⟨1334850,1594323,127,31630488190465526769387,37778931862957161709568,false,103⟩,
  ⟨449115,4782969,128,1816267556018326421364499,19342813113834066795298816,false,117⟩,
  ⟨2043438,4782969,44,2115551213387865263734826942,4951760157141521099596496896,false,118⟩,
  ⟨3637761,4782969,26,117691810388594967612510125,154742504910672534362390528,false,121⟩,
  ⟨980556,1594323,19,23792814078666003058385763,38685626227668133590597632,true,110⟩,
  ⟨1511997,1594323,129,35828147286349655848228,37778931862957161709568,false,103⟩,
  ⟨153870,531441,115,1367285331714249841418,4722366482869645213696,false,99⟩,
  ⟨331017,531441,130,94125039765465543871462,151115727451828646838272,false,105⟩,
  ⟨508164,531441,131,72248474458037546408779,75557863725914323419136,false,108⟩,
  ⟨55455,59049,132,135344152241378984,144115188075855872,false,84⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover692_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 0) (.split (.leaf 1) (.split (.leaf 2) (.leaf 3) (.split (.leaf 4) (.split (.split (.leaf 5) (.leaf 6) (.leaf 7)) (.split (.leaf 8) (.leaf 9) (.leaf 10)) (.split (.leaf 11) (.leaf 12) (.leaf 13))) (.leaf 14))) (.leaf 15)) (.split (.split (.split (.split (.split (.leaf 16) (.leaf 17) (.leaf 18)) (.leaf 19) (.leaf 20)) (.split (.leaf 21) (.leaf 22) (.leaf 23)) (.split (.split (.leaf 24) (.leaf 25) (.leaf 26)) (.leaf 27) (.leaf 28))) (.leaf 29) (.split (.leaf 30) (.leaf 31) (.split (.leaf 32) (.split (.leaf 33) (.leaf 34) (.leaf 35)) (.leaf 36)))) (.split (.leaf 37) (.split (.leaf 38) (.leaf 39) (.split (.leaf 40) (.leaf 41) (.leaf 42))) (.split (.split (.leaf 43) (.leaf 44) (.leaf 45)) (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.leaf 49))) (.split (.leaf 50) (.leaf 51) (.split (.leaf 52) (.split (.leaf 53) (.split (.leaf 54) (.leaf 55) (.leaf 56)) (.leaf 57)) (.leaf 58))))) (.split (.split (.split (.leaf 59) (.split (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.leaf 63) (.split (.leaf 64) (.leaf 65) (.split (.leaf 66) (.leaf 67) (.leaf 68)))) (.leaf 69)) (.leaf 70) (.split (.leaf 71) (.split (.leaf 72) (.leaf 73) (.split (.leaf 74) (.leaf 75) (.leaf 76))) (.leaf 77))) (.split (.split (.split (.leaf 78) (.leaf 79) (.leaf 80)) (.split (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.split (.leaf 84) (.leaf 85) (.leaf 86)) (.split (.leaf 87) (.leaf 88) (.leaf 89))) (.leaf 90)) (.split (.split (.leaf 91) (.split (.leaf 92) (.leaf 93) (.leaf 94)) (.split (.leaf 95) (.split (.leaf 96) (.leaf 97) (.leaf 98)) (.leaf 99))) (.leaf 100) (.leaf 101)) (.split (.split (.leaf 102) (.leaf 103) (.leaf 104)) (.split (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.leaf 108) (.leaf 109)) (.split (.leaf 110) (.leaf 111) (.leaf 112)))) (.split (.leaf 113) (.leaf 114) (.split (.leaf 115) (.split (.split (.leaf 116) (.split (.leaf 117) (.leaf 118) (.leaf 119)) (.leaf 120)) (.split (.split (.leaf 121) (.leaf 122) (.leaf 123)) (.split (.leaf 124) (.leaf 125) (.leaf 126)) (.leaf 127)) (.leaf 128)) (.split (.leaf 129) (.leaf 130) (.leaf 131))))) (.split (.split (.leaf 132) (.split (.split (.leaf 133) (.leaf 134) (.split (.leaf 135) (.leaf 136) (.leaf 137))) (.split (.leaf 138) (.leaf 139) (.leaf 140)) (.split (.leaf 141) (.leaf 142) (.leaf 143))) (.split (.split (.leaf 144) (.leaf 145) (.leaf 146)) (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.split (.leaf 150) (.leaf 151) (.split (.split (.leaf 152) (.leaf 153) (.leaf 154)) (.split (.leaf 155) (.leaf 156) (.leaf 157)) (.leaf 158))))) (.split (.leaf 159) (.split (.split (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.leaf 163) (.leaf 164)) (.split (.leaf 165) (.leaf 166) (.split (.split (.leaf 167) (.leaf 168) (.leaf 169)) (.split (.leaf 170) (.leaf 171) (.leaf 172)) (.leaf 173))) (.leaf 174)) (.split (.leaf 175) (.leaf 176) (.split (.leaf 177) (.leaf 178) (.leaf 179)))) (.split (.split (.leaf 180) (.leaf 181) (.leaf 182)) (.leaf 183) (.leaf 184))))
theorem sector692_2187 : Span 692 2187 := section_paid cover692_2187 paths (by decide +kernel)
private def cover2967_6561 : Row314OriginalTernaryCover.Cover := (.split (.leaf 185) (.split (.split (.leaf 186) (.split (.leaf 187) (.leaf 188) (.leaf 189)) (.split (.leaf 190) (.leaf 191) (.leaf 192))) (.split (.split (.leaf 193) (.leaf 194) (.leaf 195)) (.split (.leaf 196) (.leaf 197) (.leaf 198)) (.leaf 199)) (.split (.split (.split (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203) (.split (.leaf 204) (.leaf 205) (.leaf 206))) (.leaf 207) (.split (.leaf 208) (.leaf 209) (.leaf 210))) (.split (.split (.leaf 211) (.leaf 212) (.leaf 213)) (.split (.leaf 214) (.leaf 215) (.leaf 216)) (.split (.split (.leaf 217) (.split (.split (.leaf 218) (.split (.leaf 219) (.leaf 220) (.leaf 221)) (.leaf 222)) (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.split (.leaf 226) (.leaf 227) (.leaf 228))) (.leaf 229)) (.split (.leaf 230) (.leaf 231) (.leaf 232)) (.leaf 233))) (.split (.leaf 234) (.split (.leaf 235) (.leaf 236) (.leaf 237)) (.leaf 238)))) (.split (.leaf 239) (.split (.leaf 240) (.split (.split (.leaf 241) (.leaf 242) (.leaf 243)) (.split (.leaf 244) (.leaf 245) (.leaf 246)) (.split (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.leaf 250) (.leaf 251))) (.split (.leaf 252) (.leaf 253) (.leaf 254))) (.leaf 255)))
theorem sector2967_6561 : Span 2967 6561 := section_paid cover2967_6561 paths (by decide +kernel)
#print axioms sector692_2187
end CollatzConjecture.Row314Shared32DirectPage0419
