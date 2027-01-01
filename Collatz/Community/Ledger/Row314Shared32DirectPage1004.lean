import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C11
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C40
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C42
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C69
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet015
import Collatz.Community.Ledger.Row314Exact30ComplementWallet030
import Collatz.Community.Ledger.Row314Exact30ComplementWallet097
import Collatz.Community.Ledger.Row314Exact30ComplementWallet153
import Collatz.Community.Ledger.Row314Exact30PositiveWallet019
import Collatz.Community.Ledger.Row314Exact30PositiveWallet021
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Carry025
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor020
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor023

namespace CollatzConjecture.Row314Shared32DirectPage1004
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p1 : Price := ⟨(4939778962,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry406 k⟩
private def p2 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p3 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p4 : Price := ⟨(3284811154,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry606 k⟩
private def p5 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p6 : Price := ⟨(58497520402,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2445 k⟩
private def p7 : Price := ⟨(17900981650,13759414272),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry111 k⟩
private def p8 : Price := ⟨(8941044754,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1489 k⟩
private def p9 : Price := ⟨(57858746770,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1334 k⟩
private def p10 : Price := ⟨(1175119772635519282,1297036692682702848),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray463 k⟩
private def p11 : Price := ⟨(203330736946,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet160 k⟩
private def p12 : Price := ⟨(48711914290,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet162 k⟩
private def p13 : Price := ⟨(126021325618,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet161 k⟩
private def p14 : Price := ⟨(2171668114,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry200 k⟩
private def p15 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p16 : Price := ⟨(359728786,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2246 k⟩
private def p17 : Price := ⟨(175868531506,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray735 k⟩
private def p18 : Price := ⟨(1265698450,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry114 k⟩
private def p19 : Price := ⟨(661718674,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry12 k⟩
private def p20 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p21 : Price := ⟨(2473658002,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry110 k⟩
private def p22 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p23 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p24 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p25 : Price := ⟨(5255340850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet493 k⟩
private def p26 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p27 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p28 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p29 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p30 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p31 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p32 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p33 : Price := ⟨(6534743698,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1021 k⟩
private def p34 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p35 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p36 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p37 : Price := ⟨(32260175506,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1355 k⟩
private def p38 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p39 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p40 : Price := ⟨(37177565842,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2347 k⟩
private def p41 : Price := ⟨(69609106,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry261 k⟩
private def p42 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p43 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p44 : Price := ⟨(296101522,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry287 k⟩
private def p45 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p46 : Price := ⟨(13844877202,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry502 k⟩
private def p47 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p48 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p49 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p50 : Price := ⟨(3666242962,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry122 k⟩
private def p51 : Price := ⟨(11386708498,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry742 k⟩
private def p52 : Price := ⟨(2104059538,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1288 k⟩
private def p53 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p54 : Price := ⟨(5727938194,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1293 k⟩
private def p55 : Price := ⟨(5110906258,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry545 k⟩
private def p56 : Price := ⟨(3071739538,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1783 k⟩
private def p57 : Price := ⟨(4883678866,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2208 k⟩
private def p58 : Price := ⟨(4679452306,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry329 k⟩
private def p59 : Price := ⟨(20148913810,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry635 k⟩
private def p60 : Price := ⟨(5653399186,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry634 k⟩
private def p61 : Price := ⟨(15317075602,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2438 k⟩
private def p62 : Price := ⟨(8069318290,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1732 k⟩
private def p63 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p64 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p65 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p66 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p67 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p68 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p69 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p70 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p71 : Price := ⟨(3471492754,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1550 k⟩
private def p72 : Price := ⟨(123167820178,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry367 k⟩
private def p73 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p74 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p75 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p76 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p77 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p78 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p79 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p80 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p81 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p82 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p83 : Price := ⟨(47558585746,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry629 k⟩
private def p84 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p85 : Price := ⟨(55751129468722,89060441849856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def p86 : Price := ⟨(106480311058,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry43 k⟩
private def p87 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p88 : Price := ⟨(36541304722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 k⟩
private def p89 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p90 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p91 : Price := ⟨(4818878002,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet106 k⟩
private def p92 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p93 : Price := ⟨(1974445986610,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet506 k⟩
private def p94 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p95 : Price := ⟨(11085440914,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry245 k⟩
private def p96 : Price := ⟨(13371210252082,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet387 k⟩
private def p97 : Price := ⟨(42782962834,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray370 k⟩
private def p98 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p99 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p100 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p101 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p102 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p103 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p104 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p105 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p106 : Price := ⟨(3948648763186,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet556 k⟩
private def p107 : Price := ⟨(23739858063154,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet557 k⟩
private def p108 : Price := ⟨(70676839194418,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet345 k⟩
private def p109 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p110 : Price := ⟨(500077775213362,5066549580791808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet360 k⟩
private def p111 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p112 : Price := ⟨(15036909202,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3690 k⟩
private def p113 : Price := ⟨(541394578,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1239 k⟩
private def p114 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p115 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p116 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p117 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p118 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p119 : Price := ⟨(92346320530,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray519 k⟩
private def p120 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p121 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p122 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p123 : Price := ⟨(209134605106,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet489 k⟩
private def p124 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p125 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p126 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p127 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p128 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p129 : Price := ⟨(8798305330,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet359 k⟩
private def p130 : Price := ⟨(4310198866,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry156 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130]
private def entries : Array Entry := #[
  ⟨1128,1594323,0,427740287614175104450,604462909807314587353088,false,106⟩,
  ⟨532569,1594323,1,788731940976767073784,2361183241434822606848,false,98⟩,
  ⟨1064010,1594323,2,201701506746245283336591,302231454903657293676544,true,113⟩,
  ⟨178275,531441,3,6336589295790022534304,18889465931478580854784,true,104⟩,
  ⟨355422,531441,4,49347960701625844345,73786976294838206464,true,85⟩,
  ⟨60177,177147,5,420530788743097900491744906,1237940039285380274899124224,false,117⟩,
  ⟨119226,531441,6,8475519495695915989767,37778931862957161709568,false,108⟩,
  ⟨296373,1594323,7,112365316177857617206880,604462909807314587353088,false,100⟩,
  ⟨827814,1594323,8,313852952780295812991244,604462909807314587353088,false,109⟩,
  ⟨1359255,1594323,9,32208786836420875548475,37778931862957161709568,false,109⟩,
  ⟨473520,531441,10,1051921064718771576962,1180591620717411303424,true,127⟩,
  ⟨20811,177147,11,35506104061336820600790,302231454903657293676544,false,111⟩,
  ⟨79860,177147,12,136249922362555918492972,302231454903657293676544,false,111⟩,
  ⟨138909,177147,13,236993740663775016385153,302231454903657293676544,false,111⟩,
  ⟨40494,531441,14,22489380477997999098,295147905179352825856,false,93⟩,
  ⟨217641,1594323,15,21123915760757597690769593,154742504910672534362390528,false,105⟩,
  ⟨749082,1594323,16,138673306905711700080,295147905179352825856,false,93⟩,
  ⟨1280523,1594323,17,7585790142895871211692,9444732965739290427392,true,109⟩,
  ⟨394788,531441,18,219254650597566549669,295147905179352825856,false,93⟩,
  ⟨99543,531441,19,55283592164592757527,295147905179352825856,false,93⟩,
  ⟨276690,531441,20,314708433355524163200151,604462909807314587353088,false,105⟩,
  ⟨453837,531441,21,252048862284161308097,295147905179352825856,false,93⟩,
  ⟨158592,531441,22,46178135625531400365376500,154742504910672534362390528,false,105⟩,
  ⟨335739,531441,23,381870978889670228461605,604462909807314587353088,false,111⟩,
  ⟨512886,531441,24,149339805565979756606970185,154742504910672534362390528,false,105⟩,
  ⟨7689,177147,25,13118588883288132180306,302231454903657293676544,false,110⟩,
  ⟨66738,531441,26,303633085825352613526623,2417851639229258349412352,false,106⟩,
  ⟨243885,531441,27,1109583632235105396664074,2417851639229258349412352,false,106⟩,
  ⟨421032,4782969,2,54486305525898188225465892,618970019642690137449562112,true,124⟩,
  ⟨2015355,4782969,28,260809645406794900708653238,618970019642690137449562112,true,114⟩,
  ⟨3609678,4782969,29,29195811580480725824490021,38685626227668133590597632,true,117⟩,
  ⟨952473,4782969,5,252438020409064978540943289740,1267650600228229401496703205376,false,127⟩,
  ⟨2546796,4782969,30,20599005752110029471023880,38685626227668133590597632,false,119⟩,
  ⟨4141119,4782969,31,66988428989332148002446213,77371252455336267181195264,false,120⟩,
  ⟨1483914,1594323,32,36006599771217999352673220,38685626227668133590597632,true,110⟩,
  ⟨125787,1594323,22,3052177429130329997719695,38685626227668133590597632,true,103⟩,
  ⟨657228,1594323,33,996711635730398407994930,2417851639229258349412352,false,106⟩,
  ⟨1188669,1594323,24,28842594914242419058118116,38685626227668133590597632,true,103⟩,
  ⟨302934,531441,34,1378233814371689657709891,2417851639229258349412352,false,106⟩,
  ⟨480081,531441,35,2184184360781442440847341,2417851639229258349412352,false,106⟩,
  ⟨27372,531441,36,30403555761953883340,590295810358705651712,false,96⟩,
  ⟨204519,1594323,37,38770146283779828720836,302231454903657293676544,true,104⟩,
  ⟨735960,1594323,35,34878491146249731653255,75557863725914323419136,false,101⟩,
  ⟨1267401,1594323,34,60064445721554506126301,75557863725914323419136,false,101⟩,
  ⟨381666,1594323,27,18087854762713215337892,75557863725914323419136,false,101⟩,
  ⟨913107,1594323,26,43273809338017989810937,75557863725914323419136,false,101⟩,
  ⟨1444548,4782969,20,11683799707873751771133086,38685626227668133590597632,false,111⟩,
  ⟨3038871,4782969,5,6292226163310027853141067348,9903520314283042199192993792,false,120⟩,
  ⟨4633194,4782969,38,74948434385971681663062988,77371252455336267181195264,false,118⟩,
  ⟨86421,531441,39,12581860689201515750673757,77371252455336267181195264,false,118⟩,
  ⟨263568,531441,40,9368231976150782424578,18889465931478580854784,false,106⟩,
  ⟨440715,531441,2,1002542119678526466741651,1208925819614629174706176,true,115⟩,
  ⟨145470,4782969,41,18384259129836989673733,604462909807314587353088,false,102⟩,
  ⟨1739793,14348907,42,73290631910758395152698,604462909807314587353088,false,106⟩,
  ⟨6522762,14348907,43,549556537026393181874120,1208925819614629174706176,false,107⟩,
  ⟨11305731,14348907,5,243848143419205010801368954,309485009821345068724781056,false,115⟩,
  ⟨3334116,4782969,44,421359532334713381242458,604462909807314587353088,false,102⟩,
  ⟨676911,1594323,2,16424986495484746547555913,38685626227668133590597632,true,120⟩,
  ⟨1208352,1594323,45,29320195238040791077755124,38685626227668133590597632,false,116⟩,
  ⟨322617,1594323,46,61157661461828517141326,302231454903657293676544,true,110⟩,
  ⟨854058,4782969,47,53967159921015871677835,302231454903657293676544,false,112⟩,
  ⟨2448381,4782969,2,2534784667193097741435126290,4951760157141521099596496896,true,127⟩,
  ⟨4042704,4782969,48,4087276744375265079395174,4835703278458516698824704,false,108⟩,
  ⟨1385499,1594323,26,131322649032133356462844,151115727451828646838272,false,102⟩,
  ⟨499764,531441,49,4547468842987274389058274,4835703278458516698824704,false,111⟩,
  ⟨47055,177147,23,80281134417434197441702,302231454903657293676544,false,110⟩,
  ⟨106104,531441,50,1841481045721977695,9223372036854775808,false,96⟩,
  ⟨283251,531441,51,40271367301859215750873,75557863725914323419136,false,107⟩,
  ⟨460398,1594323,52,10909553646193998370653,37778931862957161709568,false,102⟩,
  ⟨991839,1594323,53,1468908183365399100448,2361183241434822606848,false,102⟩,
  ⟨1523280,1594323,54,36095508221498772843698,37778931862957161709568,false,102⟩,
  ⟨165153,531441,55,22930401287424511166,73786976294838206464,true,85⟩,
  ⟨342300,531441,56,48666685493627473908555,75557863725914323419136,false,102⟩,
  ⟨519447,531441,57,73852640068932248381600,75557863725914323419136,false,102⟩,
  ⟨14250,19683,28,1750488946006498300119182,2417851639229258349412352,true,106⟩,
  ⟨3315,177147,58,11047038718630018307,590295810358705651712,false,94⟩,
  ⟨62364,531441,38,70933268083438444843731,604462909807314587353088,false,111⟩,
  ⟨239511,531441,59,33254504966537675857,73786976294838206464,false,94⟩,
  ⟨416658,531441,60,57850163731483744679,73786976294838206464,false,94⟩,
  ⟨121413,531441,61,16857399123240296643,73786976294838206464,false,94⟩,
  ⟨298560,531441,28,10866670407040726588466702,19342813113834066795298816,true,109⟩,
  ⟨475707,531441,62,66048716653132434286,73786976294838206464,false,94⟩,
  ⟨22998,59049,63,229906386275458605493,590295810358705651712,false,94⟩,
  ⟨42681,59049,64,426671656395027156064,590295810358705651712,false,94⟩,
  ⟨9876,59049,2,12940678205155517632292175,77371252455336267181195264,true,121⟩,
  ⟨29559,1594323,65,22413828524460420539753,1208925819614629174706176,false,105⟩,
  ⟨561000,1594323,66,3323352357260443844597,9444732965739290427392,true,97⟩,
  ⟨1092441,1594323,67,51772773433388325229825,75557863725914323419136,false,102⟩,
  ⟨206706,531441,2,7523468140452122451007674,19342813113834066795298816,true,119⟩,
  ⟨383853,1594323,68,291064010661044681585570,1208925819614629174706176,false,105⟩,
  ⟨915294,1594323,69,5422181905202508384017,9444732965739290427392,true,97⟩,
  ⟨1446735,1594323,70,1097014557070797464723020,1208925819614629174706176,false,105⟩,
  ⟨88608,177147,5,309606261721610330330375060,618970019642690137449562112,false,116⟩,
  ⟨147657,177147,71,492028810122019808591,590295810358705651712,false,94⟩,
  ⟨49242,177147,72,2563854582126128504,9223372036854775808,false,97⟩,
  ⟨108291,1594323,73,164227737998513845988758,2417851639229258349412352,false,108⟩,
  ⟨639732,1594323,74,242544571102066657281539,604462909807314587353088,false,104⟩,
  ⟨1171173,1594323,75,1776128830818019412263659,2417851639229258349412352,false,108⟩,
  ⟨285438,4782969,76,18469457925764185900141988,309485009821345068724781056,false,123⟩,
  ⟨1879761,4782969,77,950243186454785485482309,2417851639229258349412352,false,116⟩,
  ⟨3474084,4782969,78,878096866432269134309880,1208925819614629174706176,true,115⟩,
  ⟨816879,1594323,79,309707116636212722542993,604462909807314587353088,false,112⟩,
  ⟨1348320,1594323,28,523463427316378540367226678,618970019642690137449562112,true,114⟩,
  ⟨462585,1594323,80,175382025567920592020084,604462909807314587353088,false,104⟩,
  ⟨994026,1594323,81,1507478648681435151217842,2417851639229258349412352,false,108⟩,
  ⟨1525467,1594323,82,2313429195091187934355293,2417851639229258349412352,false,108⟩,
  ⟨167340,177147,83,1115234466990418650896,1180591620717411303424,false,103⟩,
  ⟨16437,59049,84,164317962902269088636,590295810358705651712,false,94⟩,
  ⟨36120,177147,85,30812435884530145212341,151115727451828646838272,false,117⟩,
  ⟨95169,177147,48,665062154527864374545907288,1237940039285380274899124224,true,116⟩,
  ⟨154218,531441,23,2740755295536442564676,9444732965739290427392,false,105⟩,
  ⟨331365,531441,86,92015619022649052713,147573952589676412928,false,99⟩,
  ⟨508512,531441,5,9037243939362636182938,9444732965739290427392,false,100⟩,
  ⟨55803,59049,87,557848503141406189777,590295810358705651712,false,94⟩,
  ⟨5502,59049,88,26857384739723255,288230376151711744,true,91⟩,
  ⟨25185,59049,89,8249972951171785614262861,19342813113834066795298816,false,119⟩,
  ⟨44868,531441,38,3189578411989975668264,37778931862957161709568,false,107⟩,
  ⟨222015,4782969,5,14365632921274470768446238,309485009821345068724781056,false,115⟩,
  ⟨1816338,4782969,90,57386378350450599125995,151115727451828646838272,true,110⟩,
  ⟨3410661,4782969,5,1724132600016962369153370,2417851639229258349412352,false,108⟩,
  ⟨753456,1594323,91,36564642176067942136732892,77371252455336267181195264,true,115⟩,
  ⟨1284897,4782969,2,1299063742941250649940237,4835703278458516698824704,true,117⟩,
  ⟨2879220,4782969,92,46575437372172099459442182,77371252455336267181195264,false,119⟩,
  ⟨4473543,4782969,93,18091463714321047129960170,19342813113834066795298816,false,122⟩,
  ⟨399162,1594323,23,38742061038653098859601438,154742504910672534362390528,false,119⟩,
  ⟨930603,1594323,5,344554504428395374223,590295810358705651712,false,96⟩,
  ⟨1462044,1594323,23,541319774547963924793,590295810358705651712,false,101⟩,
  ⟨103917,177147,76,45387187248378499566213396,77371252455336267181195264,false,121⟩,
  ⟨162966,177147,28,17377344905637350738918,18889465931478580854784,true,99⟩,
  ⟨12063,59049,94,235531928359653797,1152921504606846976,false,86⟩,
  ⟨31746,59049,94,41596697633057838810514824,77371252455336267181195264,false,112⟩,
  ⟨51429,59049,95,514122887559279845206,590295810358705651712,false,100⟩,
  ⟨18624,19683,96,8936676993279948524261,9444732965739290427392,false,113⟩,
  ⟨1331,6561,92,61321608692331912536078,302231454903657293676544,false,111⟩,
  ⟨3518,59049,31,562727177060941008431,9444732965739290427392,false,107⟩,
  ⟨23201,59049,97,927742874743509454390,2361183241434822606848,false,105⟩,
  ⟨42884,531441,98,24388322918709812006018,302231454903657293676544,false,113⟩,
  ⟨220031,4782969,5,455592222610514502171548510,9903520314283042199192993792,false,120⟩,
  ⟨1814354,4782969,5,29349731724256733608613892,77371252455336267181195264,false,113⟩,
  ⟨3408677,4782969,20,220560596837475290676049256,309485009821345068724781056,false,114⟩,
  ⟨751472,1594323,99,569818128164781604766309,1208925819614629174706176,false,115⟩,
  ⟨1282913,4782969,100,83011703583544149020590846,309485009821345068724781056,true,116⟩,
  ⟨2877236,4782969,23,186173373523992505262184694,309485009821345068724781056,false,120⟩,
  ⟨4471559,4782969,5,9258721390862107568120908102,9903520314283042199192993792,false,120⟩,
  ⟨397178,4782969,31,3212458090967438333018757,38685626227668133590597632,false,119⟩,
  ⟨1991501,4782969,94,257722669336375725811487496,618970019642690137449562112,false,115⟩,
  ⟨3585824,4782969,79,116011502304318109573668640,154742504910672534362390528,true,120⟩,
  ⟨928619,4782969,2,60086888041222292078012455,309485009821345068724781056,true,123⟩,
  ⟨2522942,14348907,23,108832371987780432213070622,618970019642690137449562112,false,121⟩,
  ⟨7305911,14348907,100,2462153998974040192939516,4835703278458516698824704,false,110⟩,
  ⟨12088880,129140163,53,1810691151908242559650857,19342813113834066795298816,false,115⟩,
  ⟨55135601,129140163,92,132132728370980237196007382,309485009821345068724781056,false,121⟩,
  ⟨98182322,129140163,101,919118743404017943115629,1208925819614629174706176,false,111⟩,
  ⟨26437787,43046721,29,11879677827002749944052176,19342813113834066795298816,true,116⟩,
  ⟨40786694,43046721,102,37534273942079021484342847776,39614081257132168796771975168,false,121⟩,
  ⟨4117265,4782969,49,34918921394207982165845867991997,40564819207303340847894502572032,false,134⟩,
  ⟨1460060,4782969,5,47237055677352538745939604,154742504910672534362390528,false,114⟩,
  ⟨3054383,14348907,99,8432460001926546505961509186,39614081257132168796771975168,false,130⟩,
  ⟨7837352,43046721,103,440209020066404950050567,2417851639229258349412352,false,116⟩,
  ⟨22186259,43046721,104,311539891619039433297004,604462909807314587353088,false,106⟩,
  ⟨36535166,43046721,94,16810886044761378949738242016,19807040628566084398385987584,false,120⟩,
  ⟨12620321,14348907,0,35678051846841677520700920484462,40564819207303340847894502572032,false,132⟩,
  ⟨4648706,4782969,23,4928265441044099726951490612020,5070602400912917605986812821504,false,134⟩,
  ⟨101933,177147,42,89041298973362449362012467,154742504910672534362390528,false,114⟩,
  ⟨160982,177147,2,2249954143097386039725424660,2475880078570760549798248448,true,126⟩,
  ⟨10079,19683,105,154765627299069434701460,302231454903657293676544,false,105⟩,
  ⟨16640,531441,100,302826009600341964554939,9671406556917033397649408,true,111⟩,
  ⟨193787,531441,23,6887945693826861517783,18889465931478580854784,false,106⟩,
  ⟨370934,531441,36,843803797609795528706852,1208925819614629174706176,false,107⟩,
  ⟨75689,177147,24,64566878350625578534633,151115727451828646838272,false,95⟩,
  ⟨134738,531441,106,76625858334156751653815,302231454903657293676544,false,118⟩,
  ⟨311885,531441,28,2771401197427747649155,4722366482869645213696,true,97⟩,
  ⟨489032,531441,107,278113494936594947438177,302231454903657293676544,false,118⟩,
  ⟨36323,59049,108,23796945088168355254200946,38685626227668133590597632,true,127⟩,
  ⟨56006,177147,2,23888120983544531109626,75557863725914323419136,true,111⟩,
  ⟨115055,177147,109,1570370417883177778645758,2417851639229258349412352,false,108⟩,
  ⟨174104,531441,110,1584213976195287041188820,4835703278458516698824704,false,131⟩,
  ⟨351251,531441,111,399514383626849075932965,604462909807314587353088,false,101⟩,
  ⟨528398,531441,36,300501010114643635858661,302231454903657293676544,false,105⟩,
  ⟨5705,177147,112,1188192840778583027,36893488147419103232,false,94⟩,
  ⟨64754,177147,113,13486022223251617438,36893488147419103232,false,94⟩,
  ⟨123803,1594323,28,48064583077909924510009782,618970019642690137449562112,true,114⟩,
  ⟨655244,4782969,32,21198993579900553082766283,154742504910672534362390528,false,112⟩,
  ⟨2249567,4782969,101,1164477256801995699257011092,2475880078570760549798248448,false,122⟩,
  ⟨3843890,4782969,101,7772541470021806832772476,9671406556917033397649408,false,114⟩,
  ⟨1186685,1594323,38,921422525679406698952766164,1237940039285380274899124224,false,122⟩,
  ⟨300950,4782969,114,623141491759335975134594503,9903520314283042199192993792,false,125⟩,
  ⟨1895273,4782969,79,122634841557927605464550072,309485009821345068724781056,false,121⟩,
  ⟨3489596,4782969,42,441008811520265550207307,604462909807314587353088,false,106⟩,
  ⟨832391,4782969,2,861766318895392554189134607,4951760157141521099596496896,true,127⟩,
  ⟨2426714,4782969,114,38335465056496677460550,75557863725914323419136,false,108⟩,
  ⟨4021037,4782969,43,63521419631801451933595,75557863725914323419136,false,103⟩,
  ⟨1363832,1594323,5,16546428420833403759503499,19342813113834066795298816,false,111⟩,
  ⟨478097,4782969,115,241684213973751388236286,2417851639229258349412352,false,110⟩,
  ⟨2072420,4782969,49,8381078083068033370989896,19342813113834066795298816,false,113⟩,
  ⟨3666743,4782969,2,463396326698314238627796,604462909807314587353088,true,114⟩,
  ⟨1009538,1594323,116,24496051013296111165540960,38685626227668133590597632,false,119⟩,
  ⟨1540979,1594323,2,4673907469481519461967507,4835703278458516698824704,true,117⟩,
  ⟨25388,59049,23,2030388211815524287065,4722366482869645213696,false,104⟩,
  ⟨45071,531441,76,6408018440483684785122,75557863725914323419136,false,111⟩,
  ⟨222218,1594323,0,172545217963559372161938839,1237940039285380274899124224,false,117⟩,
  ⟨753659,1594323,117,36574493607834549820519749,77371252455336267181195264,false,120⟩,
  ⟨1285100,1594323,32,487225867913645616257171,604462909807314587353088,true,104⟩,
  ⟨399365,531441,92,56779927591093233731212,75557863725914323419136,false,109⟩,
  ⟨104120,4782969,20,6737162982855995365969318,309485009821345068724781056,false,114⟩,
  ⟨1698443,4782969,49,13737354115413043950945410,38685626227668133590597632,false,114⟩,
  ⟨3292766,4782969,28,53265125715938176962289110,77371252455336267181195264,true,111⟩,
  ⟨635561,1594323,118,30843289722254085584875656,77371252455336267181195264,false,115⟩,
  ⟨1167002,1594323,103,56633707207366174645274077,77371252455336267181195264,false,121⟩,
  ⟨281267,531441,119,19526021097439803425,36893488147419103232,false,94⟩,
  ⟨458414,1594323,45,695202621683855913481546,2417851639229258349412352,false,112⟩,
  ⟨989855,1594323,120,768590422063927652668924577,1237940039285380274899124224,false,125⟩,
  ⟨1521296,1594323,76,1126515485597344472537,1180591620717411303424,false,105⟩,
  ⟨163169,1594323,77,1979618544983057160574795,19342813113834066795298816,false,119⟩,
  ⟨694610,1594323,121,8427222916261079425674401,19342813113834066795298816,false,115⟩,
  ⟨1226051,1594323,38,118998618300312813526190172,154742504910672534362390528,false,119⟩,
  ⟨340316,1594323,76,516102500259466406117666,2417851639229258349412352,false,116⟩,
  ⟨871757,1594323,92,1322053046669219189255116,2417851639229258349412352,false,114⟩,
  ⟨1403198,4782969,32,22698704992842367705520611,77371252455336267181195264,true,111⟩,
  ⟨2997521,4782969,5,1551651919294542616509408628,2475880078570760549798248448,false,118⟩,
  ⟨4591844,4782969,5,2376945278818129466442144234,2475880078570760549798248448,false,118⟩,
  ⟨517463,531441,76,38572163845130682392419529812,39614081257132168796771975168,false,130⟩,
  ⟨12266,177147,104,2678711467607359535392780,38685626227668133590597632,false,112⟩,
  ⟨71315,177147,42,3893480052540851016397875,9671406556917033397649408,false,110⟩,
  ⟨130364,177147,5,455506063243511177532657255,618970019642690137449562112,false,116⟩,
  ⟨31949,177147,5,6977114381792707712126142,38685626227668133590597632,false,112⟩,
  ⟨90998,14348907,48,2058038626413542442592368863141,324518553658426726783156020576256,false,134⟩,
  ⟨4873967,14348907,5,51330258066714330593579,151115727451828646838272,false,104⟩,
  ⟨9656936,43046721,122,17357169871756608774770350,77371252455336267181195264,false,119⟩,
  ⟨24005843,43046721,114,22091564726716773291606410926,39614081257132168796771975168,false,127⟩,
  ⟨38354750,43046721,48,2154312651311899590486474,2417851639229258349412352,true,107⟩,
  ⟨1685321,14348907,28,2326395001194584206586963021,19807040628566084398385987584,true,119⟩,
  ⟨6468290,14348907,28,4464370938691639503024471949,9903520314283042199192993792,true,118⟩,
  ⟨11251259,43046721,94,1294257396130997817125913360,4951760157141521099596496896,false,118⟩,
  ⟨25600166,43046721,76,23006594649829464976495376,38685626227668133590597632,false,120⟩,
  ⟨39949073,43046721,123,35901803392385509506694619,38685626227668133590597632,false,118⟩,
  ⟨3279644,4782969,92,53052858905361122731339270,77371252455336267181195264,false,119⟩,
  ⟨622439,4782969,114,40275319054030563856034805,309485009821345068724781056,false,120⟩,
  ⟨2216762,4782969,42,35018796141230205101959,75557863725914323419136,false,103⟩,
  ⟨3811085,4782969,100,2020136213994924247770910004008,2535301200456458802993406410752,true,129⟩,
  ⟨1153880,4782969,124,298650169470053397079598414,1237940039285380274899124224,false,129⟩,
  ⟨2748203,4782969,2,11380749587709549152735570255,19807040628566084398385987584,true,129⟩,
  ⟨4342526,4782969,23,8780808820262814429783948,9671406556917033397649408,false,115⟩,
  ⟨268145,1594323,125,3253219408445382546273471,19342813113834066795298816,false,113⟩,
  ⟨799586,1594323,126,9700823779723404811373076,19342813113834066795298816,false,113⟩,
  ⟨1331027,1594323,127,16148428151001427076472682,19342813113834066795298816,false,113⟩,
  ⟨445292,4782969,127,28812911282869635384746874,309485009821345068724781056,false,117⟩,
  ⟨2039615,4782969,125,131974581223317991626340559,309485009821345068724781056,false,117⟩,
  ⟨3633938,4782969,126,235136251163766347867934244,309485009821345068724781056,false,117⟩,
  ⟨976733,4782969,5,126400269192704841597222646,618970019642690137449562112,true,116⟩,
  ⟨2571056,4782969,32,42588621961420998922292466915,79228162514264337593543950336,true,121⟩,
  ⟨4165379,4782969,28,16845217154828070830112277,19342813113834066795298816,true,109⟩,
  ⟨1508174,1594323,128,9148814804047050582419497,9671406556917033397649408,false,117⟩,
  ⟨150047,177147,28,65535063733809593545049158,77371252455336267181195264,true,111⟩,
  ⟨51632,59049,129,16516871039030355305935,18889465931478580854784,false,105⟩,
  ⟨18827,19683,130,70578788663906632134,73786976294838206464,false,95⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1128_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.leaf 3) (.leaf 4)) (.leaf 5) (.split (.leaf 6) (.split (.leaf 7) (.leaf 8) (.leaf 9)) (.leaf 10))) (.split (.leaf 11) (.leaf 12) (.leaf 13)) (.split (.split (.leaf 14) (.split (.leaf 15) (.leaf 16) (.leaf 17)) (.leaf 18)) (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.split (.leaf 22) (.leaf 23) (.leaf 24)))) (.split (.split (.leaf 25) (.split (.leaf 26) (.leaf 27) (.split (.split (.leaf 28) (.leaf 29) (.leaf 30)) (.split (.leaf 31) (.leaf 32) (.leaf 33)) (.leaf 34))) (.split (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.leaf 38) (.leaf 39))) (.split (.split (.leaf 40) (.split (.leaf 41) (.leaf 42) (.leaf 43)) (.split (.leaf 44) (.leaf 45) (.split (.leaf 46) (.leaf 47) (.leaf 48)))) (.split (.leaf 49) (.leaf 50) (.leaf 51)) (.split (.split (.split (.leaf 52) (.split (.leaf 53) (.leaf 54) (.leaf 55)) (.leaf 56)) (.leaf 57) (.leaf 58)) (.split (.leaf 59) (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.leaf 63)) (.leaf 64))) (.split (.leaf 65) (.split (.leaf 66) (.leaf 67) (.split (.leaf 68) (.leaf 69) (.leaf 70))) (.split (.leaf 71) (.leaf 72) (.leaf 73)))) (.leaf 74)) (.split (.split (.split (.leaf 75) (.split (.leaf 76) (.leaf 77) (.leaf 78)) (.split (.leaf 79) (.leaf 80) (.leaf 81))) (.leaf 82) (.leaf 83)) (.split (.leaf 84) (.split (.split (.split (.leaf 85) (.leaf 86) (.leaf 87)) (.leaf 88) (.split (.leaf 89) (.leaf 90) (.leaf 91))) (.leaf 92) (.leaf 93)) (.split (.leaf 94) (.split (.split (.leaf 95) (.leaf 96) (.leaf 97)) (.split (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.leaf 101) (.leaf 102)) (.split (.leaf 103) (.leaf 104) (.leaf 105))) (.leaf 106))) (.split (.leaf 107) (.split (.leaf 108) (.leaf 109) (.split (.leaf 110) (.leaf 111) (.leaf 112))) (.leaf 113))) (.split (.split (.leaf 114) (.leaf 115) (.split (.split (.leaf 116) (.split (.split (.leaf 117) (.leaf 118) (.leaf 119)) (.leaf 120) (.split (.leaf 121) (.leaf 122) (.leaf 123))) (.split (.leaf 124) (.leaf 125) (.leaf 126))) (.leaf 127) (.leaf 128))) (.split (.leaf 129) (.leaf 130) (.leaf 131)) (.leaf 132)))
theorem sector1128_2187 : Span 1128 2187 := section_paid cover1128_2187 paths (by decide +kernel)
private def cover1331_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 133) (.split (.split (.leaf 134) (.leaf 135) (.split (.split (.leaf 136) (.split (.split (.leaf 137) (.leaf 138) (.leaf 139)) (.leaf 140) (.split (.leaf 141) (.leaf 142) (.leaf 143))) (.split (.split (.leaf 144) (.leaf 145) (.leaf 146)) (.split (.leaf 147) (.split (.leaf 148) (.leaf 149) (.split (.split (.leaf 150) (.leaf 151) (.leaf 152)) (.leaf 153) (.leaf 154))) (.leaf 155)) (.split (.leaf 156) (.split (.leaf 157) (.split (.leaf 158) (.leaf 159) (.leaf 160)) (.leaf 161)) (.leaf 162)))) (.leaf 163) (.leaf 164))) (.leaf 165) (.split (.split (.split (.leaf 166) (.leaf 167) (.leaf 168)) (.leaf 169) (.split (.leaf 170) (.leaf 171) (.leaf 172))) (.leaf 173) (.split (.leaf 174) (.leaf 175) (.split (.leaf 176) (.leaf 177) (.leaf 178))))) (.split (.split (.split (.leaf 179) (.leaf 180) (.split (.split (.leaf 181) (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.leaf 185)) (.split (.split (.leaf 186) (.leaf 187) (.leaf 188)) (.split (.leaf 189) (.leaf 190) (.leaf 191)) (.leaf 192)) (.split (.split (.leaf 193) (.leaf 194) (.leaf 195)) (.leaf 196) (.leaf 197)))) (.leaf 198) (.split (.split (.leaf 199) (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203)) (.split (.split (.split (.leaf 204) (.leaf 205) (.leaf 206)) (.leaf 207) (.leaf 208)) (.leaf 209) (.split (.leaf 210) (.leaf 211) (.leaf 212))) (.split (.split (.leaf 213) (.leaf 214) (.leaf 215)) (.split (.leaf 216) (.leaf 217) (.split (.leaf 218) (.leaf 219) (.leaf 220))) (.leaf 221)))) (.split (.split (.leaf 222) (.leaf 223) (.leaf 224)) (.split (.leaf 225) (.split (.split (.split (.split (.leaf 226) (.leaf 227) (.split (.leaf 228) (.leaf 229) (.leaf 230))) (.split (.leaf 231) (.leaf 232) (.split (.leaf 233) (.leaf 234) (.leaf 235))) (.leaf 236)) (.split (.leaf 237) (.leaf 238) (.leaf 239)) (.split (.leaf 240) (.leaf 241) (.leaf 242))) (.split (.leaf 243) (.leaf 244) (.leaf 245)) (.split (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.split (.leaf 249) (.leaf 250) (.leaf 251)) (.leaf 252))) (.leaf 253)) (.leaf 254)) (.leaf 255)))
theorem sector1331_2187 : Span 1331 2187 := section_paid cover1331_2187 paths (by decide +kernel)
#print axioms sector1128_2187
end CollatzConjecture.Row314Shared32DirectPage1004
