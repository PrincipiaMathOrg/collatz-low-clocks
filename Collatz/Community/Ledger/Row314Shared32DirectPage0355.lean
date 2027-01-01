import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C11
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C35
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Common34C63
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C81
import Collatz.Community.Ledger.Row314Common34C87
import Collatz.Community.Ledger.Row314Common34C88
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F36
import Collatz.Community.Ledger.Row314Exact30ComplementWallet018
import Collatz.Community.Ledger.Row314Exact30ComplementWallet031
import Collatz.Community.Ledger.Row314Exact30ComplementWallet057
import Collatz.Community.Ledger.Row314Exact30ComplementWallet183
import Collatz.Community.Ledger.Row314Exact30ComplementWallet188
import Collatz.Community.Ledger.Row314Exact30ComplementWallet193
import Collatz.Community.Ledger.Row314Exact30PositiveWallet004
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Carry024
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
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor019
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor025

namespace CollatzConjecture.Row314Shared32DirectPage0355
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p1 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p2 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p3 : Price := ⟨(7536119698,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry143 k⟩
private def p4 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p5 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p6 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p7 : Price := ⟨(7818814738,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1116 k⟩
private def p8 : Price := ⟨(37025155378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet542 k⟩
private def p9 : Price := ⟨(27432502930,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry26 k⟩
private def p10 : Price := ⟨(4643622802,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry253 k⟩
private def p11 : Price := ⟨(74917613458,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1918 k⟩
private def p12 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p13 : Price := ⟨(9324701074,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry203 k⟩
private def p14 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p15 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p16 : Price := ⟨(83461067794,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2808 k⟩
private def p17 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p18 : Price := ⟨(19496736078130,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray110 k⟩
private def p19 : Price := ⟨(3685748626,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry346 k⟩
private def p20 : Price := ⟨(109031830066,130459631616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet402 k⟩
private def p21 : Price := ⟨(9375378130,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry311 k⟩
private def p22 : Price := ⟨(99655338898,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1323 k⟩
private def p23 : Price := ⟨(35451117874,48922361856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet471 k⟩
private def p24 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p25 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p26 : Price := ⟨(3952834642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry423 k⟩
private def p27 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p28 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p29 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p30 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p31 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p32 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p33 : Price := ⟨(30344832658,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry649 k⟩
private def p34 : Price := ⟨(63645354514,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry863 k⟩
private def p35 : Price := ⟨(1353803410,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry650 k⟩
private def p36 : Price := ⟨(11017479826,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1073 k⟩
private def p37 : Price := ⟨(40008509074,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1071 k⟩
private def p38 : Price := ⟨(35365765570354,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet131 k⟩
private def p39 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p40 : Price := ⟨(421141906,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry341 k⟩
private def p41 : Price := ⟨(18217313938,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1238 k⟩
private def p42 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p43 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p44 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p45 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p46 : Price := ⟨(33197879314,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1377 k⟩
private def p47 : Price := ⟨(18124416658,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry369 k⟩
private def p48 : Price := ⟨(3628902034,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry269 k⟩
private def p49 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p50 : Price := ⟨(36954841906,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1173 k⟩
private def p51 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p52 : Price := ⟨(2908704816946,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet108 k⟩
private def p53 : Price := ⟨(81645307282,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2608 k⟩
private def p54 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p55 : Price := ⟨(12994315282,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry472 k⟩
private def p56 : Price := ⟨(1297148626,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry114 k⟩
private def p57 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p58 : Price := ⟨(85268089234,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 k⟩
private def p59 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p60 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p61 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p62 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p63 : Price := ⟨(1884029842,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry272 k⟩
private def p64 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p65 : Price := ⟨(46246869298,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet629 k⟩
private def p66 : Price := ⟨(127444579858,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry678 k⟩
private def p67 : Price := ⟨(43040573074,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry374 k⟩
private def p68 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p69 : Price := ⟨(2115487378,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry482 k⟩
private def p70 : Price := ⟨(4871711314,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry232 k⟩
private def p71 : Price := ⟨(3927426706,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry111 k⟩
private def p72 : Price := ⟨(303548050,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry384 k⟩
private def p73 : Price := ⟨(9596929042,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1139 k⟩
private def p74 : Price := ⟨(103730697010,115964116992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet284 k⟩
private def p75 : Price := ⟨(10439284114,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry254 k⟩
private def p76 : Price := ⟨(2340899412274,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet48 k⟩
private def p77 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p78 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p79 : Price := ⟨(107425130194,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2828 k⟩
private def p80 : Price := ⟨(51825559186,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry836 k⟩
private def p81 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p82 : Price := ⟨(3137971474,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry872 k⟩
private def p83 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p84 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p85 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p86 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p87 : Price := ⟨(80816588434,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry838 k⟩
private def p88 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p89 : Price := ⟨(42161882770,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry841 k⟩
private def p90 : Price := ⟨(110936277298,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet436 k⟩
private def p91 : Price := ⟨(7276005010,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry992 k⟩
private def p92 : Price := ⟨(4362825106,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry76 k⟩
private def p93 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p94 : Price := ⟨(114303108754,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry32 k⟩
private def p95 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p96 : Price := ⟨(172285167250,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry448 k⟩
private def p97 : Price := ⟨(870364882,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1782 k⟩
private def p98 : Price := ⟨(1568218258,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry93 k⟩
private def p99 : Price := ⟨(2399629330,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry411 k⟩
private def p100 : Price := ⟨(46987052050,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry444 k⟩
private def p101 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p102 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p103 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p104 : Price := ⟨(16222627090,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry155 k⟩
private def p105 : Price := ⟨(105088525714,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray753 k⟩
private def p106 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p107 : Price := ⟨(57559754386,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2021 k⟩
private def p108 : Price := ⟨(3507177106,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry834 k⟩
private def p109 : Price := ⟨(61489235602,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry835 k⟩
private def p110 : Price := ⟨(16276299922,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry72 k⟩
private def p111 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p112 : Price := ⟨(9028542610,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry47 k⟩
private def p113 : Price := ⟨(6021596818,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1144 k⟩
private def p114 : Price := ⟨(2397718162,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1145 k⟩
private def p115 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p116 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p117 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p118 : Price := ⟨(9113725522,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry373 k⟩
private def p119 : Price := ⟨(3876366569266,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet437 k⟩
private def p120 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p121 : Price := ⟨(901555858,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry257 k⟩
private def p122 : Price := ⟨(15731157394,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry499 k⟩
private def p123 : Price := ⟨(687961663282,4174708211712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet185 k⟩
private def p124 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p125 : Price := ⟨(1366257733426,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet351 k⟩
private def p126 : Price := ⟨(129307152178,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet352 k⟩
private def p127 : Price := ⟨(747782442802,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet620 k⟩
private def p128 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p129 : Price := ⟨(7806192095026,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet345 k⟩
private def p130 : Price := ⟨(17701796745010,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet346 k⟩
private def p131 : Price := ⟨(27597401394994,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet344 k⟩
private def p132 : Price := ⟨(64302142258,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet944 k⟩
private def p133 : Price := ⟨(102956847922,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet946 k⟩
private def p134 : Price := ⟨(42692626,75497472),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry489 k⟩
private def p135 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p136 : Price := ⟨(3610496818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet261 k⟩
private def p137 : Price := ⟨(2171668114,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry200 k⟩
private def p138 : Price := ⟨(1265698450,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry114 k⟩
private def p139 : Price := ⟨(20087799468850,1266637395197952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray433 k⟩
private def p140 : Price := ⟨(136435612704562,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet339 k⟩
private def p141 : Price := ⟨(394561017777970,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4524 k⟩
private def p142 : Price := ⟨(77901668978482,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4649 k⟩
private def p143 : Price := ⟨(236231343378226,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4399 k⟩
private def p144 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p145 : Price := ⟨(661718674,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry12 k⟩
private def p146 : Price := ⟨(2473658002,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry110 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141, p142, p143, p144, p145, p146]
private def entries : Array Entry := #[
  ⟨1002,19683,0,3847189528617162380348,75557863725914323419136,false,108⟩,
  ⟨7563,19683,1,1858121222651003958616712,4835703278458516698824704,false,111⟩,
  ⟨14124,59049,2,1156674105156836508297398,4835703278458516698824704,true,107⟩,
  ⟨33807,1594323,3,200273090131390485718,9444732965739290427392,false,104⟩,
  ⟨565248,4782969,2,292597916154330025806977494,2475880078570760549798248448,true,116⟩,
  ⟨2159571,4782969,4,558945637838958437869862916,1237940039285380274899124224,false,122⟩,
  ⟨3753894,4782969,5,7590564981255873928408114,9671406556917033397649408,false,110⟩,
  ⟨1096689,1594323,6,831585501946570765309416,1208925819614629174706176,false,114⟩,
  ⟨210954,1594323,7,4998751456409691021714,37778931862957161709568,false,105⟩,
  ⟨742395,1594323,8,17591728744062078258237,37778931862957161709568,true,108⟩,
  ⟨1273836,1594323,9,30184706031714465494760,37778931862957161709568,false,106⟩,
  ⟨388101,531441,10,3367826129990412634,4611686018427387904,false,92⟩,
  ⟨92856,177147,11,9901404266191222361193,18889465931478580854784,false,107⟩,
  ⟨151905,1594323,12,3685920519968407547324128,38685626227668133590597632,true,107⟩,
  ⟨683346,1594323,13,4048127261358508807988,9444732965739290427392,false,101⟩,
  ⟨1214787,4782969,4,314414272054191963815715865,1237940039285380274899124224,false,122⟩,
  ⟨2809110,4782969,2,11632975229055766220513451334,19807040628566084398385987584,true,119⟩,
  ⟨4403433,4782969,14,8695279171583395490634,9444732965739290427392,true,105⟩,
  ⟨329052,1594323,15,124755053658652433188405,604462909807314587353088,false,111⟩,
  ⟨860493,1594323,2,41759064353419600508514374,77371252455336267181195264,true,111⟩,
  ⟨1391934,1594323,16,128840411831916216981,147573952589676412928,false,99⟩,
  ⟨506199,1594323,17,24565452696678207801582162,77371252455336267181195264,false,112⟩,
  ⟨1037640,4782969,5,4297034255512771998888871258,19807040628566084398385987584,false,121⟩,
  ⟨2631963,4782969,0,1362422641462683349793875786,2475880078570760549798248448,false,123⟩,
  ⟨4226286,4782969,2,2240221185009940684520064217062,2535301200456458802993406410752,true,126⟩,
  ⟨1569081,1594323,18,18154689709401699524,18446744073709551616,true,106⟩,
  ⟨53490,531441,19,237656048762795553431,2361183241434822606848,false,101⟩,
  ⟨230637,1594323,20,85393094103422479642,590295810358705651712,true,98⟩,
  ⟨762078,1594323,21,4514533827567856483415,9444732965739290427392,false,103⟩,
  ⟨1293519,1594323,22,245208900783390505361494,302231454903657293676544,false,111⟩,
  ⟨407784,1594323,23,150981517476611996499,590295810358705651712,true,95⟩,
  ⟨939225,1594323,12,5563948601538888753126,9444732965739290427392,true,95⟩,
  ⟨1470666,4782969,24,95160379238558220968011903,309485009821345068724781056,true,116⟩,
  ⟨3064989,4782969,25,99161024589503288604801712,154742504910672534362390528,false,113⟩,
  ⟨4659312,4782969,5,4823739505911278935219188372,4951760157141521099596496896,false,119⟩,
  ⟨112539,177147,26,6000116907066643450306,9444732965739290427392,false,99⟩,
  ⟨171588,177147,27,1170990237309406753208049,1208925819614629174706176,false,113⟩,
  ⟨3189,177147,28,21764458169574080956502,1208925819614629174706176,false,109⟩,
  ⟨62238,177147,29,424739731374450472525227,1208925819614629174706176,false,109⟩,
  ⟨121287,177147,30,827715004579326864093953,1208925819614629174706176,false,109⟩,
  ⟨22872,59049,5,29969193453670312604046234,77371252455336267181195264,false,113⟩,
  ⟨42555,177147,31,290414640306158342002298,1208925819614629174706176,true,115⟩,
  ⟨101604,177147,5,2773559654044138934284122,4835703278458516698824704,false,109⟩,
  ⟨160653,177147,32,274091296678977781284940,302231454903657293676544,false,98⟩,
  ⟨9750,1594323,33,462079781428274012482,75557863725914323419136,true,106⟩,
  ⟨541191,1594323,34,12523454275748558830,36893488147419103232,false,98⟩,
  ⟨1072632,1594323,35,50833988932037822958573,75557863725914323419136,true,106⟩,
  ⟨186897,1594323,36,8857397973196532170164,75557863725914323419136,true,106⟩,
  ⟨718338,1594323,37,34043352548501306643209,75557863725914323419136,true,106⟩,
  ⟨1249779,1594323,8,925457923809470017441,1180591620717411303424,true,103⟩,
  ⟨364044,531441,38,26500172029385917943571455,38685626227668133590597632,false,126⟩,
  ⟨68799,4782969,27,139115484957199362775168,9671406556917033397649408,false,116⟩,
  ⟨1663122,4782969,28,26903341364769683962599744,77371252455336267181195264,false,115⟩,
  ⟨3257445,4782969,17,411669991014701351742168,604462909807314587353088,false,105⟩,
  ⟨600240,1594323,31,466067025985357980272039487,1237940039285380274899124224,true,125⟩,
  ⟨1131681,4782969,0,292904568582383801746138076,1237940039285380274899124224,false,122⟩,
  ⟨2726004,4782969,17,88193906043022153339064120,154742504910672534362390528,false,113⟩,
  ⟨4320327,4782969,39,35782333699391060853724401891,39614081257132168796771975168,true,120⟩,
  ⟨245946,531441,40,559480193781725674690786,1208925819614629174706176,true,99⟩,
  ⟨423093,531441,41,15038366671665657285304,18889465931478580854784,false,102⟩,
  ⟨127848,1594323,42,189342455498138941175,2361183241434822606848,false,98⟩,
  ⟨659289,1594323,5,499918610419923529450354,1208925819614629174706176,true,107⟩,
  ⟨1190730,4782969,31,154093889471965853187261223,618970019642690137449562112,true,124⟩,
  ⟨2785053,4782969,5,720834458705725131340897118,1237940039285380274899124224,false,117⟩,
  ⟨4379376,4782969,43,141685142308439819538408994,154742504910672534362390528,false,114⟩,
  ⟨304995,1594323,27,1850147426266714147236528,9671406556917033397649408,true,116⟩,
  ⟨836436,1594323,28,79280462686026957496661,151115727451828646838272,false,106⟩,
  ⟨1367877,1594323,30,129652371836636506442752,151115727451828646838272,false,106⟩,
  ⟨482142,531441,15,8774244464439153574259342,9671406556917033397649408,false,115⟩,
  ⟨29433,531441,44,68561776501406238146685162,1237940039285380274899124224,false,118⟩,
  ⟨206580,531441,45,469930133069530921008845,1208925819614629174706176,false,115⟩,
  ⟨383727,1594323,46,4546382324345871419674,18889465931478580854784,false,106⟩,
  ⟨915168,1594323,47,43371483872688260151744,75557863725914323419136,false,104⟩,
  ⟨1446609,1594323,48,68557438447993034624790,75557863725914323419136,false,104⟩,
  ⟨88482,531441,0,25763833719417172475267096,154742504910672534362390528,false,119⟩,
  ⟨265629,531441,5,19336167172410337649015634,38685626227668133590597632,false,112⟩,
  ⟨442776,1594323,31,327874510853743308300,1180591620717411303424,true,105⟩,
  ⟨974217,4782969,49,15389974423314782068101,75557863725914323419136,true,103⟩,
  ⟨2568540,4782969,0,633998890603430570955,1180591620717411303424,false,102⟩,
  ⟨4162863,4782969,50,4110117723370270688387,4722366482869645213696,true,109⟩,
  ⟨1505658,1594323,51,2283388091047971861675224,2417851639229258349412352,false,107⟩,
  ⟨147531,177147,52,7865743171904034152014,9444732965739290427392,false,112⟩,
  ⟨49116,177147,53,10229176961128409388,36893488147419103232,false,99⟩,
  ⟨108165,177147,31,23621278203748227533181951,38685626227668133590597632,true,120⟩,
  ⟨167214,531441,54,97377298523478058835677497,309485009821345068724781056,false,106⟩,
  ⟨344361,4782969,42,696315862721966719018344,9671406556917033397649408,false,110⟩,
  ⟨1938684,4782969,5,128454428208692522240185028100,316912650057057350374175801344,false,125⟩,
  ⟨3533007,4782969,55,892990029249998623014743,1208925819614629174706176,false,111⟩,
  ⟨875802,1594323,27,680031971047028645069418958,1237940039285380274899124224,false,123⟩,
  ⟨1407243,4782969,56,355689664976830100923109,1208925819614629174706176,false,108⟩,
  ⟨3001566,4782969,57,94833117272713311561479,151115727451828646838272,true,112⟩,
  ⟨4595889,4782969,58,9075314151457678781722,9444732965739290427392,false,106⟩,
  ⟨521508,1594323,14,202467092269583180879250266,618970019642690137449562112,false,121⟩,
  ⟨1052949,4782969,25,1064558417058541388964684,4835703278458516698824704,false,108⟩,
  ⟨2647272,4782969,1,685173634528780020541333858,1237940039285380274899124224,false,119⟩,
  ⟨4241595,4782969,2,4391281257162293782030834070,4951760157141521099596496896,true,117⟩,
  ⟨1584390,1594323,59,38444610751961037865351357,38685626227668133590597632,false,119⟩,
  ⟨16311,531441,60,18552419813628139106404,604462909807314587353088,false,122⟩,
  ⟨193458,531441,61,110020028208033167445384,302231454903657293676544,false,102⟩,
  ⟨370605,531441,62,210763846509252265337565,302231454903657293676544,false,102⟩,
  ⟨75360,177147,5,257144896043322613103582,604462909807314587353088,false,106⟩,
  ⟨134409,531441,63,76438755440960134814657,302231454903657293676544,false,107⟩,
  ⟨311556,531441,64,177182573742179232706838,302231454903657293676544,false,102⟩,
  ⟨488703,531441,65,138963196021699165299509,151115727451828646838272,false,110⟩,
  ⟨35994,177147,66,7496325987245512852,36893488147419103232,false,99⟩,
  ⟨95043,531441,5,27025620131455723197086,151115727451828646838272,true,104⟩,
  ⟨272190,531441,67,9674691160258159017896,18889465931478580854784,false,103⟩,
  ⟨449337,531441,5,255538876865349642178514,302231454903657293676544,false,105⟩,
  ⟨154092,177147,68,2153656640224898556515914613,2475880078570760549798248448,false,130⟩,
  ⟨55677,531441,5,3957965635607844746708,37778931862957161709568,false,102⟩,
  ⟨232824,4782969,0,919496829070012887957,18889465931478580854784,true,106⟩,
  ⟨1827147,4782969,69,115455767566339304099500,302231454903657293676544,false,104⟩,
  ⟨3421470,4782969,70,3459193373880934431866901,4835703278458516698824704,false,111⟩,
  ⟨764265,1594323,71,144879666096579716514137,302231454903657293676544,false,104⟩,
  ⟨1295706,1594323,72,245623484397798814406319,302231454903657293676544,false,104⟩,
  ⟨409971,531441,70,932605446749203815032201,1208925819614629174706176,false,109⟩,
  ⟨114726,531441,73,63715818214781045512,295147905179352825856,false,101⟩,
  ⟨291873,531441,74,663955264612619553986381,1208925819614629174706176,false,112⟩,
  ⟨469020,531441,75,520962176668699192165,590295810358705651712,false,100⟩,
  ⟨173775,531441,76,12649762639233129374098192,38685626227668133590597632,true,124⟩,
  ⟨350922,1594323,77,66523362973409307042436,302231454903657293676544,false,98⟩,
  ⟨882363,1594323,78,21410199203152435831631673,38685626227668133590597632,true,120⟩,
  ⟨1413804,1594323,51,4288175993213560045228832,4835703278458516698824704,false,108⟩,
  ⟨528069,531441,79,293275300020944354510,295147905179352825856,true,98⟩,
  ⟨5376,59049,80,13121176345922901,144115188075855872,false,87⟩,
  ⟨25059,177147,81,42753639839141334273265,302231454903657293676544,false,105⟩,
  ⟨84108,1594323,82,996510125974725223371,18889465931478580854784,false,105⟩,
  ⟨615549,1594323,83,933503842534517611728956,2417851639229258349412352,false,111⟩,
  ⟨1146990,1594323,57,111325080892433305271450226,154742504910672534362390528,true,122⟩,
  ⟨261255,4782969,5,66033913043558181606220,1208925819614629174706176,false,107⟩,
  ⟨1855578,4782969,84,29313074140527160823433,75557863725914323419136,false,103⟩,
  ⟨3449901,4782969,4,871984459453310964743670,1208925819614629174706176,false,112⟩,
  ⟨792696,1594323,30,615502860631604158860685462,1237940039285380274899124224,false,119⟩,
  ⟨1324137,4782969,85,342716513464465861275686800,1237940039285380274899124224,false,121⟩,
  ⟨2918460,4782969,5,94420399153282410780256490,154742504910672534362390528,false,114⟩,
  ⟨4512783,4782969,29,4672039491952210844833744708,4951760157141521099596496896,false,121⟩,
  ⟨438402,531441,86,486953364549267590832,590295810358705651712,true,102⟩,
  ⟨143157,177147,0,30530159555197441257196,37778931862957161709568,false,107⟩,
  ⟨44742,59049,87,109197968396493482,144115188075855872,false,87⟩,
  ⟨11937,177147,88,325857994577482333644442,4835703278458516698824704,false,115⟩,
  ⟨70986,177147,89,57749721032291290,144115188075855872,false,87⟩,
  ⟨130035,177147,54,27731720157941355204641,37778931862957161709568,false,93⟩,
  ⟨31620,531441,90,1150877811800867807647844,19342813113834066795298816,true,118⟩,
  ⟨208767,1594323,2,1266413697179815012124606,9671406556917033397649408,false,108⟩,
  ⟨740208,1594323,4,71843454125101218314790980,154742504910672534362390528,false,119⟩,
  ⟨1271649,1594323,91,120531532319653707456628,151115727451828646838272,false,104⟩,
  ⟨385914,531441,92,27433762801478344409857,37778931862957161709568,true,104⟩,
  ⟨90669,177147,93,2417050245771637130870,4722366482869645213696,false,96⟩,
  ⟨149718,531441,94,2660781604485457023623,9444732965739290427392,false,104⟩,
  ⟨326865,1594323,2,247851772859671630197517,1208925819614629174706176,true,105⟩,
  ⟨858306,4782969,95,108471174344091336961040,604462909807314587353088,true,109⟩,
  ⟨2452629,4782969,68,634795644818492483062584748,1237940039285380274899124224,false,129⟩,
  ⟨4046952,4782969,5,67036308773138298113853470058,79228162514264337593543950336,false,123⟩,
  ⟨1389747,1594323,0,526901159634712206667476,604462909807314587353088,false,111⟩,
  ⟨504012,531441,96,8957270248311650641884,9444732965739290427392,false,104⟩,
  ⟨51303,1594323,4,311213049583070972850613,9671406556917033397649408,false,115⟩,
  ⟨582744,4782969,83,147292301467586754391680,1208925819614629174706176,true,110⟩,
  ⟨2177067,4782969,86,8804281194759410335366540,19342813113834066795298816,true,117⟩,
  ⟨3771390,4782969,1,976120676226395686429833565,1237940039285380274899124224,false,119⟩,
  ⟨1114185,1594323,97,26401630550238645460743,37778931862957161709568,false,106⟩,
  ⟨228450,4782969,4,15136781960581480634055455422,316912650057057350374175801344,false,130⟩,
  ⟨1822773,4782969,31,14742960446728588552911055,38685626227668133590597632,true,120⟩,
  ⟨3417096,4782969,5,110552676757138532332441058,154742504910672534362390528,false,114⟩,
  ⟨759891,1594323,5,36876927710147353196669406,77371252455336267181195264,false,113⟩,
  ⟨1291332,1594323,98,61198579292245549079167,75557863725914323419136,true,102⟩,
  ⟨405597,1594323,99,9610994166702129145379,37778931862957161709568,false,104⟩,
  ⟨937038,1594323,100,346937053974289318466,590295810358705651712,false,101⟩,
  ⟨1468479,1594323,6,556751179872110457894789,604462909807314587353088,false,113⟩,
  ⟨110352,1594323,31,334706646215924993789185,4835703278458516698824704,true,117⟩,
  ⟨641793,1594323,44,15207872961214301250500,37778931862957161709568,false,103⟩,
  ⟨1173234,1594323,49,455489130477431824171376266,618970019642690137449562112,false,116⟩,
  ⟨287499,1594323,78,27904224335650992508186196,154742504910672534362390528,false,122⟩,
  ⟨818940,4782969,5,105980079074500227505309662,618970019642690137449562112,false,116⟩,
  ⟨2413263,4782969,101,2439870460589038593660141,4835703278458516698824704,false,108⟩,
  ⟨4007586,4782969,102,1012942888352136039983756,1208925819614629174706176,false,115⟩,
  ⟨1350381,4782969,103,341317433010675387369214,1208925819614629174706176,false,109⟩,
  ⟨2944704,4782969,49,95269466395590627704056728,154742504910672534362390528,false,114⟩,
  ⟨4539027,4782969,83,1147267979420428170506669,1208925819614629174706176,true,110⟩,
  ⟨464646,531441,104,8257660398997629128744,9444732965739290427392,false,104⟩,
  ⟨169401,4782969,28,85634461273385750192176,2417851639229258349412352,false,110⟩,
  ⟨1763724,4782969,5,222896251920784633332402,604462909807314587353088,false,106⟩,
  ⟨3358047,4782969,17,424383888523222829116769,604462909807314587353088,false,105⟩,
  ⟨700842,1594323,39,531426965114955016856979,1208925819614629174706176,true,105⟩,
  ⟨1232283,1594323,14,116800279789978926053214,151115727451828646838272,false,109⟩,
  ⟨346548,531441,49,197082587233778066858380,302231454903657293676544,false,105⟩,
  ⟨523695,1594323,105,96948699718423556233,295147905179352825856,false,100⟩,
  ⟨1055136,4782969,25,17477951974092292705546140944,79228162514264337593543950336,false,122⟩,
  ⟨2649459,4782969,106,2678670622488224603478645,4835703278458516698824704,false,116⟩,
  ⟨4243782,4782969,5,562373815868814808809934153566,633825300114114700748351602688,false,126⟩,
  ⟨1586577,1594323,107,150381552557051958683941,151115727451828646838272,false,107⟩,
  ⟨18498,59049,14,757437174002807761512558,2417851639229258349412352,false,113⟩,
  ⟨38181,59049,108,93185169721398386,144115188075855872,false,87⟩,
  ⟨57864,59049,109,141223565746683676,144115188075855872,false,87⟩,
  ⟨1170,531441,110,40618646676543599,18446744073709551616,true,92⟩,
  ⟨178317,4782969,5,92305011332771920309325770,2475880078570760549798248448,false,118⟩,
  ⟨1772640,4782969,5,14337474544630605785032474,38685626227668133590597632,false,112⟩,
  ⟨3366963,4782969,30,425510676362291411175495,604462909807314587353088,false,108⟩,
  ⟨709758,1594323,111,17222006148779728294698948,38685626227668133590597632,false,120⟩,
  ⟨1241199,1594323,39,58822685334640181298627,75557863725914323419136,false,101⟩,
  ⟨355464,531441,112,12338448029149578010,18446744073709551616,true,92⟩,
  ⟨60219,531441,113,1070211521069422592781,9444732965739290427392,false,100⟩,
  ⟨237366,531441,114,4218455842982519401912,9444732965739290427392,false,100⟩,
  ⟨414513,531441,115,7366700164895616211042,9444732965739290427392,false,91⟩,
  ⟨119268,177147,116,6358878885121364587475,9444732965739290427392,false,106⟩,
  ⟨20853,177147,83,17371953363534425608,147573952589676412928,true,97⟩,
  ⟨79902,177147,117,66563270893426563250,147573952589676412928,false,99⟩,
  ⟨138951,177147,4,463018353693274803573,590295810358705651712,false,101⟩,
  ⟨40536,59049,118,101307177620495414467,147573952589676412928,true,99⟩,
  ⟨7731,19683,31,3709756493569635532055,9444732965739290427392,true,108⟩,
  ⟨14292,177147,119,11906251415768632536,147573952589676412928,false,106⟩,
  ⟨73341,177147,0,1025047111276243004026996314,2475880078570760549798248448,false,123⟩,
  ⟨132390,177147,120,882311091804423262576,1180591620717411303424,false,104⟩,
  ⟨33975,1594323,5,26380641014473246522506066,1237940039285380274899124224,false,117⟩,
  ⟨565416,1594323,121,26796101121598307585991,75557863725914323419136,false,99⟩,
  ⟨1096857,1594323,122,12995513924225770514758,18889465931478580854784,false,103⟩,
  ⟨211122,1594323,30,2561398972943818565280742,19342813113834066795298816,false,113⟩,
  ⟨742563,1594323,17,17595709656683282871836,37778931862957161709568,false,101⟩,
  ⟨1274004,4782969,116,322012660739580481155832,1208925819614629174706176,false,113⟩,
  ⟨2868327,4782969,31,371193822179561918834972415,618970019642690137449562112,true,124⟩,
  ⟨4462650,4782969,31,70497700446833329018329,75557863725914323419136,true,111⟩,
  ⟨388269,1594323,39,294412526877280790852954,1208925819614629174706176,true,105⟩,
  ⟨919710,4782969,123,232462600027385727473892,1208925819614629174706176,false,114⟩,
  ⟨2514033,4782969,85,2602753528759345639598566543,4951760157141521099596496896,false,123⟩,
  ⟨4108356,4782969,15,132916882743953729358252030,154742504910672534362390528,false,119⟩,
  ⟨1451151,1594323,124,8802904586296268591923232,9671406556917033397649408,false,118⟩,
  ⟨93024,531441,125,3228944782873256224,18446744073709551616,false,100⟩,
  ⟨270171,531441,126,9377859474109773430,18446744073709551616,false,100⟩,
  ⟨447318,531441,127,15526774165346290635,18446744073709551616,false,100⟩,
  ⟨152073,177147,59,8107903508406418370325,9444732965739290427392,false,107⟩,
  ⟨53658,59049,14,2145622228913442766330,2361183241434822606848,false,103⟩,
  ⟨3357,6561,128,4832780836882712977906,9444732965739290427392,true,106⟩,
  ⟨5544,19683,5,43587038733903515850284719,154742504910672534362390528,false,114⟩,
  ⟨12105,177147,5,10574208189347521552342251,154742504910672534362390528,false,114⟩,
  ⟨71154,531441,129,2469819512350229409,18446744073709551616,false,104⟩,
  ⟨248301,531441,130,8618734203586746614,18446744073709551616,false,104⟩,
  ⟨425448,531441,131,14767648894823263819,18446744073709551616,false,104⟩,
  ⟨130203,1594323,132,12051887314033071495,147573952589676412928,false,98⟩,
  ⟨661644,1594323,133,61243204843925209137,147573952589676412928,false,98⟩,
  ⟨1193085,1594323,44,3618718429145246819334256,4835703278458516698824704,false,110⟩,
  ⟨307350,531441,134,699162455834553156657065,1208925819614629174706176,false,103⟩,
  ⟨484497,531441,135,17220902016241086691028,18889465931478580854784,false,101⟩,
  ⟨31788,59049,5,20337758676334653998486,37778931862957161709568,false,102⟩,
  ⟨51471,59049,136,64317843679662189912,73786976294838206464,false,98⟩,
  ⟨18666,177147,137,3980813494855465280269,37778931862957161709568,false,100⟩,
  ⟨77715,177147,138,16573790782507852516792,37778931862957161709568,false,100⟩,
  ⟨136764,531441,17,622224385496751781404065,2417851639229258349412352,false,107⟩,
  ⟨313911,531441,139,10896110015155827061,18446744073709551616,false,111⟩,
  ⟨491058,531441,140,139632842394766084229935,151115727451828646838272,false,121⟩,
  ⟨38349,177147,4,33499023731669378494911196,154742504910672534362390528,false,119⟩,
  ⟨97398,531441,141,3380769836977861587,18446744073709551616,false,108⟩,
  ⟨274545,531441,142,9529684528214378793,18446744073709551616,false,108⟩,
  ⟨451692,531441,143,15678599219450895998,18446744073709551616,false,108⟩,
  ⟨156447,177147,144,130329793617360815749,147573952589676412928,false,98⟩,
  ⟨58032,177147,25,1547016460827965429744,4722366482869645213696,false,98⟩,
  ⟨117081,177147,145,24969108974276110674474,37778931862957161709568,false,100⟩,
  ⟨176130,177147,146,37562086261928497910996,37778931862957161709568,false,100⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1002_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 0) (.leaf 1) (.split (.leaf 2) (.split (.split (.split (.leaf 3) (.split (.leaf 4) (.leaf 5) (.leaf 6)) (.leaf 7)) (.split (.leaf 8) (.leaf 9) (.leaf 10)) (.leaf 11)) (.leaf 12) (.split (.split (.leaf 13) (.leaf 14) (.split (.leaf 15) (.leaf 16) (.leaf 17))) (.split (.leaf 18) (.leaf 19) (.leaf 20)) (.split (.leaf 21) (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.leaf 25)))) (.split (.split (.leaf 26) (.split (.leaf 27) (.leaf 28) (.leaf 29)) (.split (.leaf 30) (.leaf 31) (.split (.leaf 32) (.leaf 33) (.leaf 34)))) (.leaf 35) (.leaf 36)))) (.split (.split (.split (.leaf 37) (.leaf 38) (.leaf 39)) (.leaf 40) (.split (.leaf 41) (.leaf 42) (.leaf 43))) (.split (.split (.split (.split (.leaf 44) (.leaf 45) (.leaf 46)) (.split (.leaf 47) (.leaf 48) (.leaf 49)) (.leaf 50)) (.split (.split (.split (.leaf 51) (.leaf 52) (.leaf 53)) (.leaf 54) (.split (.leaf 55) (.leaf 56) (.leaf 57))) (.leaf 58) (.leaf 59)) (.split (.split (.leaf 60) (.leaf 61) (.split (.leaf 62) (.leaf 63) (.leaf 64))) (.split (.leaf 65) (.leaf 66) (.leaf 67)) (.leaf 68))) (.split (.split (.leaf 69) (.leaf 70) (.split (.leaf 71) (.leaf 72) (.leaf 73))) (.split (.leaf 74) (.leaf 75) (.split (.leaf 76) (.split (.leaf 77) (.leaf 78) (.leaf 79)) (.leaf 80))) (.leaf 81)) (.split (.leaf 82) (.leaf 83) (.split (.leaf 84) (.split (.split (.leaf 85) (.leaf 86) (.leaf 87)) (.leaf 88) (.split (.leaf 89) (.leaf 90) (.leaf 91))) (.split (.leaf 92) (.split (.leaf 93) (.leaf 94) (.leaf 95)) (.leaf 96))))) (.split (.split (.split (.leaf 97) (.leaf 98) (.leaf 99)) (.leaf 100) (.split (.leaf 101) (.leaf 102) (.leaf 103))) (.split (.leaf 104) (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.leaf 108)) (.split (.split (.leaf 109) (.split (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.leaf 113) (.leaf 114)) (.leaf 115)) (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.split (.leaf 119) (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.leaf 123))))) (.split (.split (.leaf 124) (.split (.leaf 125) (.split (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.split (.split (.leaf 129) (.leaf 130) (.leaf 131)) (.leaf 132) (.split (.leaf 133) (.leaf 134) (.leaf 135))) (.leaf 136)) (.leaf 137)) (.leaf 138)) (.split (.split (.leaf 139) (.leaf 140) (.leaf 141)) (.split (.split (.leaf 142) (.split (.leaf 143) (.leaf 144) (.leaf 145)) (.leaf 146)) (.leaf 147) (.split (.leaf 148) (.split (.leaf 149) (.split (.leaf 150) (.leaf 151) (.leaf 152)) (.leaf 153)) (.leaf 154))) (.split (.split (.split (.leaf 155) (.split (.leaf 156) (.leaf 157) (.leaf 158)) (.leaf 159)) (.split (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.leaf 163) (.leaf 164)) (.split (.leaf 165) (.leaf 166) (.leaf 167))) (.split (.split (.leaf 168) (.leaf 169) (.leaf 170)) (.split (.leaf 171) (.split (.leaf 172) (.leaf 173) (.leaf 174)) (.split (.leaf 175) (.leaf 176) (.leaf 177))) (.leaf 178)) (.split (.split (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.leaf 182) (.leaf 183)) (.leaf 184) (.split (.leaf 185) (.split (.leaf 186) (.leaf 187) (.leaf 188)) (.leaf 189))))) (.split (.leaf 190) (.leaf 191) (.leaf 192))))
theorem sector1002_2187 : Span 1002 2187 := section_paid cover1002_2187 paths (by decide +kernel)
private def cover1170_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.leaf 193) (.split (.split (.leaf 194) (.leaf 195) (.leaf 196)) (.leaf 197) (.leaf 198)) (.leaf 199)) (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203)) (.split (.leaf 204) (.leaf 205) (.leaf 206)) (.leaf 207)) (.leaf 208) (.split (.split (.leaf 209) (.leaf 210) (.leaf 211)) (.split (.split (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.split (.leaf 215) (.leaf 216) (.split (.leaf 217) (.leaf 218) (.leaf 219))) (.split (.leaf 220) (.split (.leaf 221) (.leaf 222) (.leaf 223)) (.leaf 224))) (.split (.leaf 225) (.leaf 226) (.leaf 227)) (.leaf 228)) (.leaf 229))) (.leaf 230) (.split (.leaf 231) (.split (.split (.leaf 232) (.split (.leaf 233) (.leaf 234) (.leaf 235)) (.split (.split (.leaf 236) (.leaf 237) (.leaf 238)) (.leaf 239) (.leaf 240))) (.leaf 241) (.leaf 242)) (.split (.split (.leaf 243) (.leaf 244) (.split (.leaf 245) (.leaf 246) (.leaf 247))) (.split (.leaf 248) (.split (.leaf 249) (.leaf 250) (.leaf 251)) (.leaf 252)) (.split (.leaf 253) (.leaf 254) (.leaf 255)))))
theorem sector1170_2187 : Span 1170 2187 := section_paid cover1170_2187 paths (by decide +kernel)
#print axioms sector1002_2187
end CollatzConjecture.Row314Shared32DirectPage0355
