import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C11
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C49
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C57
import Collatz.Community.Ledger.Row314Common34C64
import Collatz.Community.Ledger.Row314Common34C71
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Common34F45
import Collatz.Community.Ledger.Row314Exact30ComplementWallet007
import Collatz.Community.Ledger.Row314Exact30PositiveWallet006
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor024

namespace CollatzConjecture.Row314Shared32DirectPage0645
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p1 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p2 : Price := ⟨(3746417554,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1838 k⟩
private def p3 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p4 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p5 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p6 : Price := ⟨(4175917714,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry141 k⟩
private def p7 : Price := ⟨(2666778418,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet225 k⟩
private def p8 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p9 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p10 : Price := ⟨(3959426962,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry170 k⟩
private def p11 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p12 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p13 : Price := ⟨(654015538,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet242 k⟩
private def p14 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p15 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p16 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p17 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p18 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p19 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p20 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p21 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p22 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p23 : Price := ⟨(4845318706,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet221 k⟩
private def p24 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p25 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p26 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p27 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p28 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p29 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p30 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p31 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p32 : Price := ⟨(2744478226,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry330 k⟩
private def p33 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p34 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p35 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p36 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p37 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p38 : Price := ⟨(2164781431090,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray191 k⟩
private def p39 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p40 : Price := ⟨(32931161362,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry274 k⟩
private def p41 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p42 : Price := ⟨(874618195762,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet519 k⟩
private def p43 : Price := ⟨(5822420520754,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet520 k⟩
private def p44 : Price := ⟨(3348519358258,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet518 k⟩
private def p45 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p46 : Price := ⟨(43291910962,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet507 k⟩
private def p47 : Price := ⟨(19692946956017458,60798594969501696),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet956 k⟩
private def p48 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p49 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p50 : Price := ⟨(4871711314,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry232 k⟩
private def p51 : Price := ⟨(3411438994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry244 k⟩
private def p52 : Price := ⟨(9005197906,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1757 k⟩
private def p53 : Price := ⟨(141478267186,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1373 k⟩
private def p54 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p55 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p56 : Price := ⟨(98367064210,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry389 k⟩
private def p57 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p58 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p59 : Price := ⟨(10868401810,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry432 k⟩
private def p60 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p61 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p62 : Price := ⟨(11433045394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry96 k⟩
private def p63 : Price := ⟨(281282194,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry298 k⟩
private def p64 : Price := ⟨(16600385170,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1806 k⟩
private def p65 : Price := ⟨(507774610,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry214 k⟩
private def p66 : Price := ⟨(343846881586,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet432 k⟩
private def p67 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p68 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p69 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p70 : Price := ⟨(98160194098,130459631616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet219 k⟩
private def p71 : Price := ⟨(60368571154,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry842 k⟩
private def p72 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p73 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p74 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p75 : Price := ⟨(40897296082,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry891 k⟩
private def p76 : Price := ⟨(26401781458,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry892 k⟩
private def p77 : Price := ⟨(11906266834,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry893 k⟩
private def p78 : Price := ⟨(17750509714,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry198 k⟩
private def p79 : Price := ⟨(21569943250,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry896 k⟩
private def p80 : Price := ⟨(6117649366834,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet339 k⟩
private def p81 : Price := ⟨(24497500690,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry357 k⟩
private def p82 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p83 : Price := ⟨(69924350674,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry388 k⟩
private def p84 : Price := ⟨(3952834642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry423 k⟩
private def p85 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p86 : Price := ⟨(24875401618,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry301 k⟩
private def p87 : Price := ⟨(121512165778,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry134 k⟩
private def p88 : Price := ⟨(63530107282,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry135 k⟩
private def p89 : Price := ⟨(10979576722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry332 k⟩
private def p90 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p91 : Price := ⟨(8409819538,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1038 k⟩
private def p92 : Price := ⟨(70676839194418,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet345 k⟩
private def p93 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p94 : Price := ⟨(81922864402,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry378 k⟩
private def p95 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p96 : Price := ⟨(687961663282,4174708211712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet185 k⟩
private def p97 : Price := ⟨(3685748626,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry346 k⟩
private def p98 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p99 : Price := ⟨(1011609298,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k⟩
private def p100 : Price := ⟨(7856948530,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1471 k⟩
private def p101 : Price := ⟨(5137390190386,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet450 k⟩
private def p102 : Price := ⟨(2908704816946,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet108 k⟩
private def p103 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p104 : Price := ⟨(2340899412274,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet48 k⟩
private def p105 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p106 : Price := ⟨(34546554514,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2383 k⟩
private def p107 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p108 : Price := ⟨(11535306130,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2285 k⟩
private def p109 : Price := ⟨(1871629714,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1057 k⟩
private def p110 : Price := ⟨(6703467922,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1584 k⟩
private def p111 : Price := ⟨(10147557394,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry94 k⟩
private def p112 : Price := ⟨(9757149490,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet333 k⟩
private def p113 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p114 : Price := ⟨(658769554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry52 k⟩
private def p115 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p116 : Price := ⟨(10365650578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1067 k⟩
private def p117 : Price := ⟨(10439284114,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry254 k⟩
private def p118 : Price := ⟨(208328225554,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2404 k⟩
private def p119 : Price := ⟨(131018814226,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2403 k⟩
private def p120 : Price := ⟨(70587094717234,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray162 k⟩
private def p121 : Price := ⟨(4057302034,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry20 k⟩
private def p122 : Price := ⟨(5279938642,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry179 k⟩
private def p123 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p124 : Price := ⟨(200602172818,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2053 k⟩
private def p125 : Price := ⟨(28743899698,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet376 k⟩
private def p126 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p127 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p128 : Price := ⟨(7517852434,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry743 k⟩
private def p129 : Price := ⟨(1535284882,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry186 k⟩
private def p130 : Price := ⟨(13243727314,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry852 k⟩
private def p131 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p132 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p133 : Price := ⟨(7695857746,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry168 k⟩
private def p134 : Price := ⟨(8033994593074,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet209 k⟩
private def p135 : Price := ⟨(27825203893042,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet210 k⟩
private def p136 : Price := ⟨(47616413193010,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet582 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136]
private def entries : Array Entry := #[
  ⟨1324,6561,0,29784743540046063883,147573952589676412928,false,89⟩,
  ⟨3511,177147,1,191695375491832221305669,9671406556917033397649408,false,115⟩,
  ⟨62560,177147,2,1667723418520919606374,4722366482869645213696,true,101⟩,
  ⟨121609,531441,3,17289843090546496058347,75557863725914323419136,false,101⟩,
  ⟨298756,531441,4,84951595331702541062774,151115727451828646838272,false,102⟩,
  ⟨475903,531441,5,67661752241156045004437,75557863725914323419136,false,100⟩,
  ⟨23194,531441,6,3297646104266065795544,75557863725914323419136,false,108⟩,
  ⟨200341,531441,7,466675313534088646960569531,1237940039285380274899124224,true,119⟩,
  ⟨377488,1594323,8,35779703503250409827756,151115727451828646838272,false,109⟩,
  ⟨908929,1594323,9,5513703209847037361526228,9671406556917033397649408,true,115⟩,
  ⟨1440370,1594323,10,8532720112779344232496,9444732965739290427392,true,105⟩,
  ⟨82243,531441,8,1496699429892393466012938,9671406556917033397649408,false,115⟩,
  ⟨259390,531441,11,18882006462125618394250864,38685626227668133590597632,false,103⟩,
  ⟨436537,531441,12,31777215204681662924450075,38685626227668133590597632,false,103⟩,
  ⟨141292,177147,13,3949517043361890063661318560,4951760157141521099596496896,true,120⟩,
  ⟨42877,4782969,14,86699882688315048506376,9671406556917033397649408,false,117⟩,
  ⟨1637200,4782969,15,13559816471868728037606115889,39614081257132168796771975168,false,129⟩,
  ⟨3231523,4782969,16,13068608507932674627211973,19342813113834066795298816,true,119⟩,
  ⟨574318,4782969,17,18580809779754433483034379,154742504910672534362390528,false,113⟩,
  ⟨2168641,4782969,18,2245172631999315571322599351,4951760157141521099596496896,false,127⟩,
  ⟨3762964,4782969,19,1947879675523244635594048967,2475880078570760549798248448,false,123⟩,
  ⟨1105759,4782969,20,8943605359123956547491666,38685626227668133590597632,false,112⟩,
  ⟨2700082,4782969,21,87355256406720004310763518,154742504910672534362390528,false,126⟩,
  ⟨4294405,4782969,22,555744365507776729726241363,618970019642690137449562112,true,114⟩,
  ⟨220024,531441,23,1001025282458461642276807,2417851639229258349412352,true,106⟩,
  ⟨397171,531441,20,3613951657736428850828190,4835703278458516698824704,false,109⟩,
  ⟨101926,177147,17,5564699018223517442222007,9671406556917033397649408,false,109⟩,
  ⟨160975,177147,24,1098562650482816071846486,1208925819614629174706176,true,107⟩,
  ⟨10072,531441,25,366597078893740824022263,19342813113834066795298816,false,111⟩,
  ⟨187219,531441,26,1703550362542940772280346,4835703278458516698824704,false,108⟩,
  ⟨364366,531441,20,53047223285799141416886186,77371252455336267181195264,false,113⟩,
  ⟨69121,177147,27,483033318909391663178653613,1237940039285380274899124224,false,125⟩,
  ⟨128170,1594323,4,1554999997693029666918358,19342813113834066795298816,true,109⟩,
  ⟨659611,4782969,28,170722226538049107883052231,1237940039285380274899124224,false,119⟩,
  ⟨2253934,4782969,29,583368906299842532849426972,1237940039285380274899124224,false,119⟩,
  ⟨3848257,4782969,30,996015586061635957815801714,1237940039285380274899124224,false,119⟩,
  ⟨1191052,1594323,31,3527882993224871630155,4722366482869645213696,false,98⟩,
  ⟨305317,531441,32,43408610798269965882245,75557863725914323419136,false,104⟩,
  ⟨482464,1594323,20,2926701455939188921825770,9671406556917033397649408,false,110⟩,
  ⟨1013905,4782969,33,16401343044208533478334861,77371252455336267181195264,false,112⟩,
  ⟨2608228,4782969,4,675068168469129960619732487,1237940039285380274899124224,true,115⟩,
  ⟨4202551,4782969,34,4350859392923693542344429184,4951760157141521099596496896,false,127⟩,
  ⟨1545346,4782969,35,99992595490316919327203842,309485009821345068724781056,false,119⟩,
  ⟨3139669,4782969,17,406308530861530551137592680,618970019642690137449562112,false,115⟩,
  ⟨4733992,4782969,20,37392081954493851539354,37778931862957161709568,false,102⟩,
  ⟨29755,177147,36,6497985387547793120863720,38685626227668133590597632,false,115⟩,
  ⟨88804,531441,37,103430368693887134139020240,618970019642690137449562112,true,119⟩,
  ⟨265951,1594323,38,1575488833489908074046,9444732965739290427392,false,111⟩,
  ⟨797392,1594323,22,9674205502265354000747491,19342813113834066795298816,true,109⟩,
  ⟨1328833,1594323,20,32243619747086752531693522,38685626227668133590597632,false,112⟩,
  ⟨443098,4782969,1,1834940616731308654596959934,19807040628566084398385987584,false,126⟩,
  ⟨2037421,4782969,20,8437287492920003454058955796,19807040628566084398385987584,false,121⟩,
  ⟨3631744,4782969,20,1879954296138587281690119284,2475880078570760549798248448,false,118⟩,
  ⟨974539,4782969,28,1970567826559671348185670,9671406556917033397649408,false,112⟩,
  ⟨2568862,4782969,30,5194370012198682480735473,9671406556917033397649408,false,112⟩,
  ⟨4163185,4782969,29,8418172197837693613285275,9671406556917033397649408,false,112⟩,
  ⟨1505980,1594323,20,36542022661272100708427485,38685626227668133590597632,false,112⟩,
  ⟨147853,177147,19,1009012589770621318164551,1208925819614629174706176,false,112⟩,
  ⟨49438,1594323,20,149949837524071406911050,4835703278458516698824704,false,109⟩,
  ⟨580879,1594323,22,461858650283986642058858359331,1267650600228229401496703205376,true,125⟩,
  ⟨1112320,1594323,39,13495008092652330157843671,19342813113834066795298816,true,117⟩,
  ⟨226585,531441,22,67559443837475873980686046435,158456325028528675187087900672,true,122⟩,
  ⟨403732,531441,20,58778427171379605652530298,77371252455336267181195264,false,113⟩,
  ⟨108487,531441,28,1928027103213638169579,9444732965739290427392,false,102⟩,
  ⟨285634,531441,30,5076271425126734978710,9444732965739290427392,false,102⟩,
  ⟨462781,531441,29,8224515747039831787840,9444732965739290427392,false,102⟩,
  ⟨167536,1594323,40,62030039108013967485,590295810358705651712,false,103⟩,
  ⟨698977,1594323,4,135683275084310783226481334,309485009821345068724781056,false,113⟩,
  ⟨1230418,1594323,41,3644484634777208549012,4722366482869645213696,false,101⟩,
  ⟨344683,1594323,33,2090900889292037887461006,9671406556917033397649408,false,109⟩,
  ⟨876124,1594323,21,21258812299724196080043233,38685626227668133590597632,false,124⟩,
  ⟨1407565,4782969,16,5692336840380040101707073,19342813113834066795298816,true,119⟩,
  ⟨3001888,4782969,33,24862599601475711727220080554,39614081257132168796771975168,false,121⟩,
  ⟨4596211,4782969,36,594801458653954708221001112,618970019642690137449562112,true,119⟩,
  ⟨521830,531441,8,37986019414060499179731280,38685626227668133590597632,false,117⟩,
  ⟨16633,1594323,42,98534707160307101862,9444732965739290427392,false,111⟩,
  ⟨548074,1594323,43,3246779029073403910992,9444732965739290427392,false,111⟩,
  ⟨1079515,1594323,44,6395023350986500720123,9444732965739290427392,false,111⟩,
  ⟨193780,4782969,17,25077339065141152351787702,618970019642690137449562112,false,115⟩,
  ⟨1788103,4782969,20,231400678946037864834975636,618970019642690137449562112,false,116⟩,
  ⟨3382426,4782969,19,6839437794170852770596222,9671406556917033397649408,false,115⟩,
  ⟨725221,4782969,45,750814285536853785436137549,4951760157141521099596496896,false,121⟩,
  ⟨2319544,4782969,16,2401401004584027485301637887,4951760157141521099596496896,true,127⟩,
  ⟨3913867,4782969,1,483034577802562854905,590295810358705651712,false,101⟩,
  ⟨1256662,4782969,1,2541034879985504593863195,9671406556917033397649408,false,115⟩,
  ⟨2850985,4782969,1,737899144399938012980867364,1237940039285380274899124224,false,122⟩,
  ⟨4445308,4782969,20,1150545824161731437947242106,1237940039285380274899124224,false,117⟩,
  ⟨370927,531441,46,51500724728961835342,73786976294838206464,false,99⟩,
  ⟨75682,531441,47,43040604654462514409490,302231454903657293676544,false,129⟩,
  ⟨252829,531441,18,9423055942823550143801780631,19807040628566084398385987584,false,129⟩,
  ⟨429976,1594323,16,333862558729421769651340495,1237940039285380274899124224,true,125⟩,
  ⟨961417,1594323,48,182253232053519334623464,302231454903657293676544,false,104⟩,
  ⟨1492858,1594323,49,579577959126504309792045230,618970019642690137449562112,false,116⟩,
  ⟨134731,177147,50,57466408066151660280162,75557863725914323419136,true,105⟩,
  ⟨36316,59049,20,371755610575448867802098,604462909807314587353088,false,106⟩,
  ⟨55999,59049,22,587001085110156353112536547,618970019642690137449562112,true,114⟩,
  ⟨5698,177147,20,311095456441425226214994,9671406556917033397649408,false,110⟩,
  ⟨64747,531441,51,18410925219168939368556,151115727451828646838272,false,107⟩,
  ⟨241894,531441,34,281734489578612688136836484,618970019642690137449562112,false,124⟩,
  ⟨419041,1594323,52,317745982721034766028661,1208925819614629174706176,false,111⟩,
  ⟨950482,1594323,53,90090156990738894699669,151115727451828646838272,false,111⟩,
  ⟨1481923,1594323,45,140462066141348443645760,151115727451828646838272,false,106⟩,
  ⟨123796,4782969,54,262481867798175828616768159289,10141204801825835211973625643008,false,129⟩,
  ⟨1718119,4782969,4,1778751693558001741182279566,4951760157141521099596496896,true,117⟩,
  ⟨3312442,4782969,55,3429338412605175441047762610,4951760157141521099596496896,false,118⟩,
  ⟨655237,4782969,22,10599383555102384499040227,77371252455336267181195264,true,111⟩,
  ⟨2249560,4782969,16,145559204160857894237756948,309485009821345068724781056,true,123⟩,
  ⟨3843883,4782969,20,994883496405225001917402522,1237940039285380274899124224,false,117⟩,
  ⟨1186678,1594323,56,112477672168787583120154,151115727451828646838272,true,111⟩,
  ⟨300943,1594323,57,57048980502210003086680,302231454903657293676544,false,105⟩,
  ⟨832384,1594323,58,157792798803429100978861,302231454903657293676544,false,105⟩,
  ⟨1363825,4782969,20,22061791326263312970328879,77371252455336267181195264,false,113⟩,
  ⟨2958148,4782969,20,747690762677740656730116,1208925819614629174706176,false,107⟩,
  ⟨4552471,4782969,59,287666508970654262074710,302231454903657293676544,false,105⟩,
  ⟨478090,1594323,60,90630253269283035717407,302231454903657293676544,false,105⟩,
  ⟨1009531,1594323,61,191374071570502133609588,302231454903657293676544,false,105⟩,
  ⟨1540972,4782969,29,12171578744655051312573,37778931862957161709568,false,104⟩,
  ⟨3135295,4782969,28,24764556032307438549096,37778931862957161709568,false,104⟩,
  ⟨4729618,4782969,30,37357533319959825785619,37778931862957161709568,false,104⟩,
  ⟨25381,177147,20,173212023123470283799784,1208925819614629174706176,false,107⟩,
  ⟨84430,177147,62,72023412041043334421063,151115727451828646838272,false,108⟩,
  ⟨143479,531441,63,163193761588870511156206,604462909807314587353088,true,102⟩,
  ⟨320626,531441,64,22792587386956794183784,37778931862957161709568,true,102⟩,
  ⟨497773,531441,65,566169034793746902724931,604462909807314587353088,true,102⟩,
  ⟨45064,1594323,4,2186930589808088279628061,77371252455336267181195264,true,111⟩,
  ⟨576505,1594323,66,106725113200836858139,295147905179352825856,false,106⟩,
  ⟨1107946,4782969,67,2294091330561376699751458310,9903520314283042199192993792,false,126⟩,
  ⟨2702269,4782969,68,2797632384327862049741228142,4951760157141521099596496896,false,124⟩,
  ⟨4296592,4782969,4,34751711745117466793802566,38685626227668133590597632,true,110⟩,
  ⟨222211,531441,69,129404837018145415597130060,309485009821345068724781056,false,120⟩,
  ⟨399358,531441,70,28389466181468966288906,37778931862957161709568,true,104⟩,
  ⟨104113,177147,71,2775439013268120335513,4722366482869645213696,false,103⟩,
  ⟨163162,1594323,72,63345075803108420122177002,618970019642690137449562112,false,123⟩,
  ⟨694603,1594323,73,269668415684005132605362954,618970019642690137449562112,false,116⟩,
  ⟨1226044,4782969,74,2479123726900530443169540,9671406556917033397649408,false,116⟩,
  ⟨2820367,4782969,17,1425731478134885393929818,2417851639229258349412352,false,107⟩,
  ⟨4414690,4782969,20,9140969572534837973267605470,9903520314283042199192993792,false,120⟩,
  ⟨340309,1594323,75,129022971123119131787017,604462909807314587353088,false,108⟩,
  ⟨871750,1594323,76,330510607725557327571380,604462909807314587353088,false,108⟩,
  ⟨1403191,1594323,77,531998244327995523355743,604462909807314587353088,false,108⟩,
  ⟨517456,4782969,22,4185291022021657537034067,38685626227668133590597632,true,110⟩,
  ⟨2111779,4782969,16,533765617643053189601039,1208925819614629174706176,true,115⟩,
  ⟨3706102,4782969,33,117092611355991197646219,151115727451828646838272,false,103⟩,
  ⟨1048897,1594323,78,99418288314925848208205,151115727451828646838272,true,107⟩,
  ⟨1580338,1594323,79,599160789862141588617197,604462909807314587353088,false,108⟩,
  ⟨12259,19683,33,23529926928171242845579,37778931862957161709568,true,101⟩,
  ⟨18820,59049,4,394558441781369570177447613,1237940039285380274899124224,true,115⟩,
  ⟨38503,59049,80,769810792487299914497,1180591620717411303424,false,110⟩,
  ⟨58186,177147,54,12706789596926629376147766,38685626227668133590597632,false,111⟩,
  ⟨117235,1594323,81,1388997305744502707592,18889465931478580854784,false,106⟩,
  ⟨648676,4782969,82,163957033590841521618217,1208925819614629174706176,false,114⟩,
  ⟨2242999,4782969,22,141733076698929478296735,302231454903657293676544,true,103⟩,
  ⟨3837322,4782969,16,496592680960304284034902361,618970019642690137449562112,true,124⟩,
  ⟨1180117,1594323,83,111855796747175119552922,151115727451828646838272,false,111⟩,
  ⟨294382,531441,84,2615870140264925435259,4722366482869645213696,false,98⟩,
  ⟨471529,1594323,85,2860368077633859474653962,9671406556917033397649408,false,110⟩,
  ⟨1002970,1594323,86,5941572522727412702347,9444732965739290427392,false,104⟩,
  ⟨1534411,4782969,87,3029938948213503170492,9444732965739290427392,false,104⟩,
  ⟨3128734,4782969,88,6178183270126599979623,9444732965739290427392,false,104⟩,
  ⟨4723057,4782969,89,9326427592039696788753,9444732965739290427392,false,100⟩,
  ⟨176284,177147,90,73427595295026242135,73786976294838206464,false,88⟩,
  ⟨1381,531441,91,1534164038257144485,590295810358705651712,false,99⟩,
  ⟨178528,531441,0,25382327572201688967237,75557863725914323419136,false,98⟩,
  ⟨355675,531441,92,202273128590025853761133,302231454903657293676544,true,120⟩,
  ⟨60430,177147,16,3378390442442164529479465875,9903520314283042199192993792,true,128⟩,
  ⟨119479,177147,93,52184092816691499446956749,77371252455336267181195264,false,120⟩,
  ⟨21064,177147,94,70190915487960950314,590295810358705651712,false,103⟩,
  ⟨80113,14348907,1,13499414027758528834885,2417851639229258349412352,false,113⟩,
  ⟨4863082,43046721,28,139852793248001930576612122,1237940039285380274899124224,false,119⟩,
  ⟨19211989,43046721,29,552499473009795355542986863,1237940039285380274899124224,false,119⟩,
  ⟨33560896,43046721,30,965146152771588780509361605,1237940039285380274899124224,false,119⟩,
  ⟨9646051,14348907,95,6501602027389056380439149,9671406556917033397649408,true,105⟩,
  ⟨1674436,4782969,20,27086361231776907828547226,77371252455336267181195264,false,113⟩,
  ⟨3268759,4782969,96,105753557433777993777891676,154742504910672534362390528,false,121⟩,
  ⟨611554,1594323,97,463722636329789771325710,1208925819614629174706176,false,110⟩,
  ⟨1142995,1594323,73,27734333105109317212621968,38685626227668133590597632,false,112⟩,
  ⟨257260,531441,45,292608681289808265419800,604462909807314587353088,false,108⟩,
  ⟨434407,531441,98,3952770543137971689633632,4835703278458516698824704,false,110⟩,
  ⟨139162,177147,16,237425385332274202345375,302231454903657293676544,true,113⟩,
  ⟨40747,177147,99,135779338861150467171,590295810358705651712,false,97⟩,
  ⟨99796,4782969,100,1576507775908593861888,75557863725914323419136,true,107⟩,
  ⟨1694119,4782969,45,214099698809706946679468,604462909807314587353088,false,108⟩,
  ⟨3288442,4782969,101,1623388028953691962749,2361183241434822606848,false,110⟩,
  ⟨631237,1594323,102,228236983513111542,576460752303423488,false,98⟩,
  ⟨1162678,4782969,14,1175497226204487051344125,4835703278458516698824704,false,116⟩,
  ⟨2757001,4782969,103,178393492417535527527617584,309485009821345068724781056,false,108⟩,
  ⟨4351324,4782969,104,8798598823686996367787825,9671406556917033397649408,true,122⟩,
  ⟨276943,531441,105,629992392935713907680579,1208925819614629174706176,false,117⟩,
  ⟨454090,531441,106,4035029945861680856442,4722366482869645213696,false,104⟩,
  ⟨158845,4782969,85,5018641816654578425482,151115727451828646838272,false,104⟩,
  ⟨1753168,4782969,8,14520300592762487405694023818,39614081257132168796771975168,false,127⟩,
  ⟨3347491,4782969,24,6768797447543915284330569,9671406556917033397649408,true,110⟩,
  ⟨690286,1594323,107,130855669201146568445084,302231454903657293676544,false,102⟩,
  ⟨1221727,1594323,108,57899871875591416584316,75557863725914323419136,true,105⟩,
  ⟨335992,531441,109,47769842750250377387722,75557863725914323419136,true,105⟩,
  ⟨513139,531441,110,72955797325555151860767,75557863725914323419136,true,105⟩,
  ⟨7942,19683,4,3811003186440183227014,9444732965739290427392,true,98⟩,
  ⟨14503,59049,20,19003385196143356685407210,77371252455336267181195264,false,113⟩,
  ⟨34186,59049,93,1366998372841047538629,2361183241434822606848,false,105⟩,
  ⟨53869,59049,110,67314357916228804403,73786976294838206464,true,95⟩,
  ⟨3568,59049,22,37403003857537568770414115,618970019642690137449562112,true,114⟩,
  ⟨23251,177147,74,309914072339928030972,2361183241434822606848,false,104⟩,
  ⟨82300,1594323,111,7800712197818326992035,151115727451828646838272,false,109⟩,
  ⟨613741,4782969,20,1270800304230189759160340302,9903520314283042199192993792,false,120⟩,
  ⟨2208064,4782969,16,1142993435581134289722829863,2475880078570760549798248448,true,126⟩,
  ⟨3802387,4782969,20,31492588721675538234489344516,39614081257132168796771975168,false,122⟩,
  ⟨1145182,1594323,25,1736712487984598798147410,2417851639229258349412352,false,108⟩,
  ⟨259447,531441,112,4610877859004033120137,9444732965739290427392,false,105⟩,
  ⟨436594,531441,113,31781364453036564190281554,38685626227668133590597632,false,119⟩,
  ⟨141349,1594323,114,53590363969321996388617,604462909807314587353088,false,102⟩,
  ⟨672790,1594323,115,15942375035735012010810,37778931862957161709568,false,112⟩,
  ⟨1204231,1594323,85,29220200779148696829270424,38685626227668133590597632,false,112⟩,
  ⟨318496,1594323,116,483011638013872246600318,2417851639229258349412352,false,107⟩,
  ⟨849937,1594323,20,20623394950778000475804334,38685626227668133590597632,false,112⟩,
  ⟨1381378,1594323,72,4189825461666755625750341,4835703278458516698824704,false,116⟩,
  ⟨495643,531441,85,563746365112842380734602,604462909807314587353088,false,106⟩,
  ⟨42934,59049,117,1716803297498058295199,2361183241434822606848,false,102⟩,
  ⟨10129,177147,8,8640743040731049771984,151115727451828646838272,false,109⟩,
  ⟨69178,531441,20,161143882250487394899406575,1237940039285380274899124224,false,117⟩,
  ⟨246325,531441,118,4377674575899359282423,9444732965739290427392,true,106⟩,
  ⟨423472,531441,119,7525918897812456091554,9444732965739290427392,true,106⟩,
  ⟨128227,531441,89,145846081789266863552220,604462909807314587353088,false,106⟩,
  ⟨305374,531441,22,5557339494267280949385259,9671406556917033397649408,true,108⟩,
  ⟨482521,1594323,63,5854094453270861387956759,19342813113834066795298816,true,107⟩,
  ⟨1013962,1594323,65,12301698824548883653056364,19342813113834066795298816,true,107⟩,
  ⟨1545403,1594323,120,9154933201087356405349,9444732965739290427392,false,115⟩,
  ⟨29812,177147,121,3178922428033445760916,18889465931478580854784,false,103⟩,
  ⟨88861,177147,122,1184426383982454922397,2361183241434822606848,false,98⟩,
  ⟨147910,531441,20,164290622038394093723,590295810358705651712,false,96⟩,
  ⟨325057,531441,103,1478884934279014991028272,2417851639229258349412352,false,101⟩,
  ⟨502204,1594323,99,1487523099406749852972,4722366482869645213696,true,100⟩,
  ⟨1033645,1594323,10,391890593326502176964839,604462909807314587353088,true,111⟩,
  ⟨1565086,1594323,123,2373512919715761490996808,2417851639229258349412352,false,101⟩,
  ⟨49495,531441,124,879625329329251716722,9444732965739290427392,false,104⟩,
  ⟨226642,4782969,73,229141029048453605026314,4835703278458516698824704,false,109⟩,
  ⟨1820965,4782969,125,7191570788546715512895,18889465931478580854784,false,107⟩,
  ⟨3415288,4782969,16,14143255407359855565111918367,19807040628566084398385987584,true,129⟩,
  ⟨758083,1594323,73,1122716884748469912770,2361183241434822606848,false,98⟩,
  ⟨1289524,1594323,126,488903159098046493453606,604462909807314587353088,false,97⟩,
  ⟨403789,1594323,34,19595575222696469394730971,77371252455336267181195264,false,121⟩,
  ⟨935230,1594323,127,354578068029754362930696,604462909807314587353088,false,106⟩,
  ⟨1466671,1594323,128,139016426158048139678762,151115727451828646838272,true,110⟩,
  ⟨108544,1594323,129,82305711074145450087821,1208925819614629174706176,true,109⟩,
  ⟨639985,1594323,130,121320246069755460414137,302231454903657293676544,false,110⟩,
  ⟨1171426,1594323,4,14212100119742371731604397,19342813113834066795298816,true,109⟩,
  ⟨285691,531441,20,10398278502837003869315160,19342813113834066795298816,false,111⟩,
  ⟨462838,4782969,16,1871764763790558459379381,19342813113834066795298816,true,119⟩,
  ⟨2057161,4782969,131,1064879249288778332733310369,2475880078570760549798248448,false,126⟩,
  ⟨3651484,4782969,16,14766973506346602989578628,19342813113834066795298816,true,119⟩,
  ⟨994279,1594323,39,94241395801950762837795,151115727451828646838272,true,110⟩,
  ⟨1525720,1594323,132,18076663119070038972985,18889465931478580854784,true,107⟩,
  ⟨167593,177147,133,2233841157953487192107,2361183241434822606848,false,98⟩,
  ⟨16690,59049,134,5213972840054890824,18446744073709551616,false,105⟩,
  ⟨36373,59049,135,11362887531291408029,18446744073709551616,false,105⟩,
  ⟨56056,59049,136,17511802222527925234,18446744073709551616,false,105⟩,
  ⟨5755,6561,4,1060449950388153967611222,1208925819614629174706176,true,105⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1324_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 0) (.split (.split (.split (.leaf 1) (.leaf 2) (.split (.leaf 3) (.leaf 4) (.leaf 5))) (.split (.split (.leaf 6) (.leaf 7) (.split (.leaf 8) (.leaf 9) (.leaf 10))) (.split (.leaf 11) (.leaf 12) (.leaf 13)) (.leaf 14)) (.split (.split (.split (.split (.leaf 15) (.leaf 16) (.leaf 17)) (.split (.leaf 18) (.leaf 19) (.leaf 20)) (.split (.leaf 21) (.leaf 22) (.leaf 23))) (.leaf 24) (.leaf 25)) (.leaf 26) (.leaf 27))) (.split (.split (.split (.leaf 28) (.leaf 29) (.leaf 30)) (.leaf 31) (.split (.split (.leaf 32) (.split (.leaf 33) (.leaf 34) (.leaf 35)) (.leaf 36)) (.leaf 37) (.split (.leaf 38) (.split (.leaf 39) (.leaf 40) (.leaf 41)) (.split (.leaf 42) (.leaf 43) (.leaf 44))))) (.split (.leaf 45) (.split (.leaf 46) (.split (.leaf 47) (.leaf 48) (.leaf 49)) (.split (.split (.leaf 50) (.leaf 51) (.leaf 52)) (.split (.leaf 53) (.leaf 54) (.leaf 55)) (.leaf 56))) (.leaf 57)) (.split (.split (.split (.leaf 58) (.leaf 59) (.leaf 60)) (.leaf 61) (.leaf 62)) (.split (.leaf 63) (.leaf 64) (.leaf 65)) (.split (.split (.leaf 66) (.leaf 67) (.leaf 68)) (.split (.leaf 69) (.leaf 70) (.split (.leaf 71) (.leaf 72) (.leaf 73))) (.leaf 74)))) (.split (.split (.split (.split (.leaf 75) (.leaf 76) (.leaf 77)) (.split (.split (.leaf 78) (.leaf 79) (.leaf 80)) (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.split (.leaf 84) (.leaf 85) (.leaf 86))) (.leaf 87)) (.split (.leaf 88) (.leaf 89) (.split (.leaf 90) (.leaf 91) (.leaf 92))) (.leaf 93)) (.leaf 94) (.leaf 95))) (.split (.split (.split (.leaf 96) (.split (.leaf 97) (.leaf 98) (.split (.leaf 99) (.leaf 100) (.leaf 101))) (.split (.split (.split (.leaf 102) (.leaf 103) (.leaf 104)) (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.leaf 108)) (.split (.leaf 109) (.leaf 110) (.split (.leaf 111) (.leaf 112) (.leaf 113))) (.split (.leaf 114) (.leaf 115) (.split (.leaf 116) (.leaf 117) (.leaf 118))))) (.split (.leaf 119) (.leaf 120) (.split (.leaf 121) (.leaf 122) (.leaf 123))) (.split (.split (.split (.leaf 124) (.leaf 125) (.split (.leaf 126) (.leaf 127) (.leaf 128))) (.leaf 129) (.leaf 130)) (.leaf 131) (.split (.split (.leaf 132) (.leaf 133) (.split (.leaf 134) (.leaf 135) (.leaf 136))) (.split (.leaf 137) (.leaf 138) (.leaf 139)) (.split (.split (.leaf 140) (.leaf 141) (.leaf 142)) (.leaf 143) (.leaf 144))))) (.leaf 145) (.split (.leaf 146) (.leaf 147) (.split (.leaf 148) (.split (.split (.leaf 149) (.split (.leaf 150) (.leaf 151) (.leaf 152)) (.leaf 153)) (.leaf 154) (.split (.leaf 155) (.leaf 156) (.split (.leaf 157) (.leaf 158) (.leaf 159)))) (.leaf 160)))))
theorem sector1324_2187 : Span 1324 2187 := section_paid cover1324_2187 paths (by decide +kernel)
private def cover1381_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.leaf 164) (.leaf 165)) (.split (.leaf 166) (.split (.split (.split (.split (.leaf 167) (.split (.leaf 168) (.leaf 169) (.leaf 170)) (.leaf 171)) (.leaf 172) (.leaf 173)) (.leaf 174) (.leaf 175)) (.leaf 176) (.leaf 177)) (.leaf 178)) (.split (.leaf 179) (.split (.split (.split (.leaf 180) (.leaf 181) (.leaf 182)) (.leaf 183) (.split (.leaf 184) (.leaf 185) (.leaf 186))) (.leaf 187) (.leaf 188)) (.split (.split (.split (.leaf 189) (.leaf 190) (.leaf 191)) (.leaf 192) (.leaf 193)) (.leaf 194) (.leaf 195)))) (.leaf 196) (.split (.leaf 197) (.leaf 198) (.leaf 199))) (.split (.split (.leaf 200) (.split (.leaf 201) (.split (.split (.leaf 202) (.split (.leaf 203) (.leaf 204) (.leaf 205)) (.leaf 206)) (.leaf 207) (.leaf 208)) (.split (.split (.leaf 209) (.leaf 210) (.leaf 211)) (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.leaf 215))) (.leaf 216)) (.split (.split (.leaf 217) (.split (.leaf 218) (.leaf 219) (.leaf 220)) (.split (.leaf 221) (.leaf 222) (.split (.leaf 223) (.leaf 224) (.leaf 225)))) (.split (.leaf 226) (.leaf 227) (.split (.leaf 228) (.leaf 229) (.split (.leaf 230) (.leaf 231) (.leaf 232)))) (.split (.split (.leaf 233) (.split (.split (.leaf 234) (.leaf 235) (.leaf 236)) (.leaf 237) (.leaf 238)) (.split (.leaf 239) (.leaf 240) (.leaf 241))) (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.split (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.leaf 249) (.leaf 250))) (.leaf 251))) (.split (.leaf 252) (.leaf 253) (.leaf 254))) (.leaf 255))
theorem sector1381_2187 : Span 1381 2187 := section_paid cover1381_2187 paths (by decide +kernel)
#print axioms sector1324_2187
end CollatzConjecture.Row314Shared32DirectPage0645
