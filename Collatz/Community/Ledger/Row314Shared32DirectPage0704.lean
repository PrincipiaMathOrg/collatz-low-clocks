import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C2
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C25
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C68
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C77
import Collatz.Community.Ledger.Row314Common34F20
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Exact30ComplementWallet025
import Collatz.Community.Ledger.Row314Exact30ComplementWallet172
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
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
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor020
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor024

namespace CollatzConjecture.Row314Shared32DirectPage0704
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p1 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p2 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p3 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p4 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p5 : Price := ⟨(787572370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry98 k⟩
private def p6 : Price := ⟨(4818878002,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet106 k⟩
private def p7 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p8 : Price := ⟨(6257575954,73383542784),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry25 k⟩
private def p9 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p10 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p11 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p12 : Price := ⟨(4324814866,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1413 k⟩
private def p13 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p14 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p15 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p16 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p17 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p18 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p19 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p20 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p21 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p22 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p23 : Price := ⟨(2303249554,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry604 k⟩
private def p24 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p25 : Price := ⟨(119566291762,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet257 k⟩
private def p26 : Price := ⟨(9824523058,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet324 k⟩
private def p27 : Price := ⟨(42256880434,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet256 k⟩
private def p28 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p29 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def p30 : Price := ⟨(835683634,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet938 k⟩
private def p31 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p32 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p33 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p34 : Price := ⟨(129755200978,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2260 k⟩
private def p35 : Price := ⟨(64611458866,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet101 k⟩
private def p36 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p37 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p38 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p39 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p40 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p41 : Price := ⟨(32766542926642,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet145 k⟩
private def p42 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p43 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p44 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p45 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p46 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p47 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p48 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p49 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p50 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p51 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p52 : Price := ⟨(23906129554,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2199 k⟩
private def p53 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p54 : Price := ⟨(18217313938,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1238 k⟩
private def p55 : Price := ⟨(3721799314,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1237 k⟩
private def p56 : Price := ⟨(16716800818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet111 k⟩
private def p57 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p58 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p59 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p60 : Price := ⟨(4328212114,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry72 k⟩
private def p61 : Price := ⟨(135769113298,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry809 k⟩
private def p62 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p63 : Price := ⟨(13205470258,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet453 k⟩
private def p64 : Price := ⟨(23655564946,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2198 k⟩
private def p65 : Price := ⟨(38151079570,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2482 k⟩
private def p66 : Price := ⟨(26822706706,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry144 k⟩
private def p67 : Price := ⟨(167690581714,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry442 k⟩
private def p68 : Price := ⟨(109708523218,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry167 k⟩
private def p69 : Price := ⟨(51726464722,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry166 k⟩
private def p70 : Price := ⟨(637502770,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet594 k⟩
private def p71 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p72 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p73 : Price := ⟨(8061289426,12230590464),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry547 k⟩
private def p74 : Price := ⟨(12138152914,12230590464),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry664 k⟩
private def p75 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p76 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p77 : Price := ⟨(46150059538,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry901 k⟩
private def p78 : Price := ⟨(373073554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry205 k⟩
private def p79 : Price := ⟨(826058386,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry256 k⟩
private def p80 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p81 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p82 : Price := ⟨(1974445986610,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet506 k⟩
private def p83 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p84 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p85 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p86 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p87 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p88 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p89 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p90 : Price := ⟨(3905648722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1816 k⟩
private def p91 : Price := ⟨(4643622802,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry253 k⟩
private def p92 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p93 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p94 : Price := ⟨(10365650578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1067 k⟩
private def p95 : Price := ⟨(638808477490,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray603 k⟩
private def p96 : Price := ⟨(10852246830898,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet854 k⟩
private def p97 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p98 : Price := ⟨(25394237650,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1094 k⟩
private def p99 : Price := ⟨(54515782450,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet488 k⟩
private def p100 : Price := ⟨(209134605106,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet489 k⟩
private def p101 : Price := ⟨(131825193778,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet665 k⟩
private def p102 : Price := ⟨(37160763922,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry329 k⟩
private def p103 : Price := ⟨(6509607634,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1817 k⟩
private def p104 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p105 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p106 : Price := ⟨(169389868690,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry496 k⟩
private def p107 : Price := ⟨(1442293138,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry355 k⟩
private def p108 : Price := ⟨(83338642,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry350 k⟩
private def p109 : Price := ⟨(294156082,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet216 k⟩
private def p110 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p111 : Price := ⟨(3804235282,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry480 k⟩
private def p112 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p113 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p114 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p115 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p116 : Price := ⟨(109714860946,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry278 k⟩
private def p117 : Price := ⟨(71060155282,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry195 k⟩
private def p118 : Price := ⟨(6970495762,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry98 k⟩
private def p119 : Price := ⟨(693358354,6879707136),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1730 k⟩
private def p120 : Price := ⟨(23623395922,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry69 k⟩
private def p121 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p122 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p123 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p124 : Price := ⟨(4692688786,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry33 k⟩
private def p125 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p126 : Price := ⟨(9878928274,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry404 k⟩
private def p127 : Price := ⟨(20589608779570,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4131 k⟩
private def p128 : Price := ⟨(47558585746,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry629 k⟩
private def p129 : Price := ⟨(29529477010,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry365 k⟩
private def p130 : Price := ⟨(29206162,191102976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry230 k⟩
private def p131 : Price := ⟨(4845318706,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet221 k⟩
private def p132 : Price := ⟨(729231922,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet109 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132]
private def entries : Array Entry := #[
  ⟨1789,177147,0,11924089725276375311,1180591620717411303424,false,94⟩,
  ⟨60838,4782969,1,492071752395329659125700,38685626227668133590597632,false,112⟩,
  ⟨1655161,4782969,2,3346820123737843547331185,9671406556917033397649408,false,115⟩,
  ⟨3249484,4782969,3,6570622309376854679881031,9671406556917033397649408,false,115⟩,
  ⟨592279,1594323,4,3592855999935508376893854,9671406556917033397649408,false,110⟩,
  ⟨1123720,1594323,5,13313785518700233416882,18889465931478580854784,false,98⟩,
  ⟨237985,531441,4,33835653347878928637364,75557863725914323419136,false,103⟩,
  ⟨415132,531441,6,7554765814167513998132428,9671406556917033397649408,true,112⟩,
  ⟨119887,1594323,7,727254057145276259071806,9671406556917033397649408,false,115⟩,
  ⟨651328,1594323,8,482306670261753831985,1180591620717411303424,false,95⟩,
  ⟨1182769,1594323,9,57398867427386388193371462,77371252455336267181195264,true,111⟩,
  ⟨297034,1594323,4,3603709571383226606510596,19342813113834066795298816,false,111⟩,
  ⟨828475,1594323,10,80410511541289990972881604,154742504910672534362390528,true,119⟩,
  ⟨1359916,1594323,7,4223723088368453410997710505,4951760157141521099596496896,false,124⟩,
  ⟨474181,531441,11,16854231528737990317022,18889465931478580854784,false,113⟩,
  ⟨21472,177147,12,71550468235827704512,590295810358705651712,false,99⟩,
  ⟨80521,1594323,13,250088394365998207617805351,4951760157141521099596496896,true,127⟩,
  ⟨611962,1594323,4,232016005055318836362702,604462909807314587353088,false,106⟩,
  ⟨1143403,4782969,14,4624038844349408342901952,19342813113834066795298816,false,113⟩,
  ⟨2737726,4782969,15,11071643215627430608001557,19342813113834066795298816,false,113⟩,
  ⟨4332049,4782969,16,17519247586905452873101163,19342813113834066795298816,false,113⟩,
  ⟨257668,531441,17,4689163871377281880310382,9671406556917033397649408,false,109⟩,
  ⟨434815,531441,18,30910023660219894581484,37778931862957161709568,false,102⟩,
  ⟨139570,1594323,19,1653621363466541531213,18889465931478580854784,false,100⟩,
  ⟨671011,1594323,14,32563650589871043172248695,77371252455336267181195264,false,115⟩,
  ⟨1202452,1594323,15,58354068074983132232647116,77371252455336267181195264,false,115⟩,
  ⟨316717,1594323,20,30740077866259300930632792,154742504910672534362390528,false,116⟩,
  ⟨848158,1594323,21,643132131535027180089294,1208925819614629174706176,false,109⟩,
  ⟨1379599,4782969,22,2789619745973076191088051,9671406556917033397649408,false,118⟩,
  ⟨2973922,4782969,4,192429501811586794356411250,309485009821345068724781056,false,115⟩,
  ⟨4568245,4782969,23,144331626832048413377932,151115727451828646838272,false,107⟩,
  ⟨493864,531441,24,4493783392781315028521704,4835703278458516698824704,false,117⟩,
  ⟨41155,1594323,25,7801679167090757482344,302231454903657293676544,false,111⟩,
  ⟨572596,1594323,26,55575294703774645951757198,154742504910672534362390528,false,117⟩,
  ⟨1104037,1594323,27,209289315769528953266707,302231454903657293676544,false,111⟩,
  ⟨218302,531441,28,63564214170875581613677909,154742504910672534362390528,false,113⟩,
  ⟨395449,531441,4,7196565571318734983403998,9671406556917033397649408,false,110⟩,
  ⟨100204,177147,29,333904161728585771939,590295810358705651712,false,96⟩,
  ⟨159253,177147,30,16981421819140938320341,18889465931478580854784,false,103⟩,
  ⟨8350,59049,13,170955894704341155478629,1208925819614629174706176,true,115⟩,
  ⟨28033,531441,31,996408277620169352512,18889465931478580854784,false,103⟩,
  ⟨205180,1594323,32,1274526113717090249740400849,9903520314283042199192993792,false,119⟩,
  ⟨736621,1594323,33,8727454284308314608519,18889465931478580854784,false,108⟩,
  ⟨1268062,4782969,16,328203041246074377050090866,1237940039285380274899124224,false,119⟩,
  ⟨2862385,4782969,14,740849721007867802016465607,1237940039285380274899124224,false,119⟩,
  ⟨4456708,4782969,9,36046762524051913343214038,38685626227668133590597632,true,110⟩,
  ⟨382327,531441,34,106167074728691848351,147573952589676412928,false,101⟩,
  ⟨87082,531441,7,396190441671965938167446,2417851639229258349412352,false,113⟩,
  ⟨264229,1594323,35,6411418603102499846959477,38685626227668133590597632,true,118⟩,
  ⟨795670,1594323,13,617812075061073420069076256,1237940039285380274899124224,true,125⟩,
  ⟨1327111,4782969,36,1373945006430489126713938314,4951760157141521099596496896,false,119⟩,
  ⟨2921434,4782969,4,48392507607642605225270939038,79228162514264337593543950336,false,123⟩,
  ⟨4515757,4782969,37,17834161546801897149829,18889465931478580854784,false,108⟩,
  ⟨441376,531441,13,15688215113214621128455,18889465931478580854784,true,109⟩,
  ⟨146131,177147,38,997260935712825298819902,1208925819614629174706176,false,112⟩,
  ⟨47716,59049,39,7632081571203858895438,9444732965739290427392,true,108⟩,
  ⟨14911,531441,1,135680438121170349334031,4835703278458516698824704,false,109⟩,
  ⟨192058,531441,4,447380871920813034395886614,1237940039285380274899124224,false,117⟩,
  ⟨369205,4782969,20,5972413553351433745571187,77371252455336267181195264,false,115⟩,
  ⟨1963528,4782969,9,2032821186461665459582058027,4951760157141521099596496896,false,117⟩,
  ⟨3557851,4782969,9,7366815811017678318895117638,9903520314283042199192993792,true,118⟩,
  ⟨900646,4782969,14,227644052839408282797459,1208925819614629174706176,false,109⟩,
  ⟨2494969,4782969,7,645754189869347506550972025,1237940039285380274899124224,false,122⟩,
  ⟨4089292,4782969,4,1058400869631140931517346767,1237940039285380274899124224,false,117⟩,
  ⟨1432087,4782969,32,185328201680742611620028128,618970019642690137449562112,false,115⟩,
  ⟨3026410,4782969,40,12239110673801228878225341,19342813113834066795298816,false,119⟩,
  ⟨4620733,4782969,41,72994980644840824778613,75557863725914323419136,false,119⟩,
  ⟨73960,1594323,19,57427695137650250361655552,1237940039285380274899124224,false,116⟩,
  ⟨605401,1594323,9,7344912107803807427000461,19342813113834066795298816,true,109⟩,
  ⟨1136842,1594323,42,862032279942614355756256,1208925819614629174706176,true,102⟩,
  ⟨251107,531441,1,36558110323421511003209062,77371252455336267181195264,false,113⟩,
  ⟨428254,4782969,43,443367308860683378230098192,4951760157141521099596496896,true,125⟩,
  ⟨2022577,4782969,44,63902405636836458682115,151115727451828646838272,false,102⟩,
  ⟨3616900,4782969,45,7489081493910061555922191636,9903520314283042199192993792,false,128⟩,
  ⟨959695,1594323,4,5821657510994577801866768,9671406556917033397649408,false,110⟩,
  ⟨1491136,4782969,13,23555884626649971183375,75557863725914323419136,true,111⟩,
  ⟨3085459,4782969,46,49911643342801659552175973,77371252455336267181195264,false,117⟩,
  ⟨4679782,4782969,4,75702060827913748612574338,77371252455336267181195264,false,113⟩,
  ⟨133009,531441,47,1210281166667507393517276,4835703278458516698824704,true,112⟩,
  ⟨310156,1594323,48,235181854957251079982680,1208925819614629174706176,false,107⟩,
  ⟨841597,4782969,16,871297198984024707824856434,4951760157141521099596496896,false,121⟩,
  ⟨2435920,4782969,14,2521883918031198407690355399,4951760157141521099596496896,false,121⟩,
  ⟨4030243,4782969,15,4172470637078372107555854364,4951760157141521099596496896,false,121⟩,
  ⟨1373038,1594323,49,4164529605468015452480535,4835703278458516698824704,true,110⟩,
  ⟨487303,1594323,40,2956055568204345684044733,9671406556917033397649408,false,118⟩,
  ⟨1018744,1594323,13,6328174339935597380192807247,9903520314283042199192993792,true,128⟩,
  ⟨1550185,4782969,17,1604891296338324129987300518,4951760157141521099596496896,false,118⟩,
  ⟨3144508,14348907,4,2170318676923665219901863298,9903520314283042199192993792,false,120⟩,
  ⟨7927477,14348907,50,85492064297156447181763510,154742504910672534362390528,false,107⟩,
  ⟨12710446,14348907,46,8567056204211289081410011,9671406556917033397649408,false,114⟩,
  ⟨4738831,4782969,13,613258091804083941214782503,618970019642690137449562112,true,124⟩,
  ⟨34594,59049,51,691656502907724294502,1180591620717411303424,false,95⟩,
  ⟨54277,59049,4,8889852257459088553112135,9671406556917033397649408,false,110⟩,
  ⟨3976,19683,1,15263593873527450336879,75557863725914323419136,false,103⟩,
  ⟨10537,19683,52,4937689019632839942,9223372036854775808,true,95⟩,
  ⟨17098,177147,53,3733930838706460403653429,38685626227668133590597632,false,103⟩,
  ⟨76147,531441,54,43305050992871106598571,302231454903657293676544,false,106⟩,
  ⟨253294,531441,55,144048869294090204490753,302231454903657293676544,false,106⟩,
  ⟨430441,1594323,56,326390250127079069843917,1208925819614629174706176,false,112⟩,
  ⟨961882,1594323,57,729365523331955461412642,1208925819614629174706176,false,106⟩,
  ⟨1493323,1594323,58,1132340796536831852981368,1208925819614629174706176,false,106⟩,
  ⟨135196,177147,59,29524348323818549464051850,38685626227668133590597632,false,103⟩,
  ⟨36781,177147,60,61281843207487553256,295147905179352825856,false,97⟩,
  ⟨95830,531441,61,425771942046058209443,2361183241434822606848,false,105⟩,
  ⟨272977,531441,62,19871056241038662233727780,38685626227668133590597632,false,103⟩,
  ⟨450124,531441,13,127993222592166823296579,151115727451828646838272,true,112⟩,
  ⟨154879,177147,63,4227843904750487205098154,4835703278458516698824704,false,113⟩,
  ⟨56464,177147,64,94076054894082311684,295147905179352825856,false,97⟩,
  ⟨115513,177147,65,192458689953866586969,295147905179352825856,false,97⟩,
  ⟨174562,177147,36,148910758406989241474680,151115727451828646838272,false,104⟩,
  ⟨6163,19683,66,369670501020245445227,1180591620717411303424,false,101⟩,
  ⟨12724,531441,67,883334538494655724,36893488147419103232,true,96⟩,
  ⟨189871,531441,68,13181163920967690135,36893488147419103232,true,96⟩,
  ⟨367018,531441,69,25478993303440724546,36893488147419103232,true,96⟩,
  ⟨71773,177147,36,15306580989907969623611,37778931862957161709568,false,102⟩,
  ⟨130822,177147,3,27899558277560356860134,37778931862957161709568,false,107⟩,
  ⟨32407,177147,70,884641638161883067639100,4835703278458516698824704,false,112⟩,
  ⟨91456,531441,4,52011306895445596539870,302231454903657293676544,false,105⟩,
  ⟨268603,1594323,45,203673500262219592576072,1208925819614629174706176,false,115⟩,
  ⟨800044,1594323,71,2426595093868383936579197,4835703278458516698824704,false,116⟩,
  ⟨1331485,4782969,36,657307322052065348771,2361183241434822606848,false,98⟩,
  ⟨2925808,4782969,3,1444368402530339551054,2361183241434822606848,false,103⟩,
  ⟨4520131,4782969,4,37437174425203842800308242282,39614081257132168796771975168,false,122⟩,
  ⟨445750,531441,72,1013995773991535169296947,1208925819614629174706176,true,112⟩,
  ⟨150505,531441,73,334346014306713395197,1180591620717411303424,false,94⟩,
  ⟨327652,531441,74,727876554545850496338,1180591620717411303424,false,94⟩,
  ⟨504799,4782969,75,510364828915478799919935,4835703278458516698824704,false,116⟩,
  ⟨2099122,4782969,76,66320810054218261443588,151115727451828646838272,false,112⟩,
  ⟨3693445,4782969,48,59746672232871838919515840,77371252455336267181195264,false,113⟩,
  ⟨1036240,1594323,38,392874447445742745754338,604462909807314587353088,false,111⟩,
  ⟨1567681,1594323,3,155808454160726344738721519047,158456325028528675187087900672,false,129⟩,
  ⟨52090,59049,77,1041461427564735051072,1180591620717411303424,false,101⟩,
  ⟨19285,59049,45,12634593487514497269872300,38685626227668133590597632,false,120⟩,
  ⟨38968,531441,19,177290293264378762500496,2417851639229258349412352,false,107⟩,
  ⟨216115,1594323,78,2621975572464350788367856,19342813113834066795298816,false,107⟩,
  ⟨747556,1594323,15,4643624931196095003375325764,9903520314283042199192993792,false,122⟩,
  ⟨1278997,1594323,79,15517184315020395318567066,19342813113834066795298816,false,107⟩,
  ⟨393262,531441,4,57254124354684298520807444,77371252455336267181195264,false,113⟩,
  ⟨98017,531441,80,13609023297148529771,73786976294838206464,true,92⟩,
  ⟨275164,531441,36,19560797215792434479433,37778931862957161709568,false,102⟩,
  ⟨452311,531441,48,16462732545763748718569718,19342813113834066795298816,false,111⟩,
  ⟨157066,1594323,81,243913611106149473140780174,2475880078570760549798248448,false,124⟩,
  ⟨688507,1594323,82,130518429031950234750186,302231454903657293676544,false,116⟩,
  ⟨1219948,4782969,83,1233398652443569774092627,4835703278458516698824704,false,114⟩,
  ⟨2814271,4782969,84,23308695513195113188290819790,39614081257132168796771975168,false,122⟩,
  ⟨4408594,14348907,16,24342259510381668524809871682,79228162514264337593543950336,false,125⟩,
  ⟨9191563,14348907,14,50751647015136447722657855127,79228162514264337593543950336,false,125⟩,
  ⟨13974532,129140163,32,16745016171851394731012551,154742504910672534362390528,false,113⟩,
  ⟨57021253,129140163,81,8540731392759446606476174,19342813113834066795298816,false,117⟩,
  ⟨100067974,129140163,85,239813372224599501945212470,309485009821345068724781056,false,117⟩,
  ⟨28323439,43046721,37,203631766971556724627668845,309485009821345068724781056,false,122⟩,
  ⟨42672346,129140163,86,6391529935666772518109639,19342813113834066795298816,false,116⟩,
  ⟨85719067,129140163,49,52589094121245879432025065562,79228162514264337593543950336,false,124⟩,
  ⟨128765788,129140163,7,19749620406500164657468262285,19807040628566084398385987584,false,126⟩,
  ⟨334213,531441,87,11600808745935822049,18446744073709551616,false,98⟩,
  ⟨511360,531441,7,297790944045702764910979957,309485009821345068724781056,false,120⟩,
  ⟨58651,59049,4,1200781592894580822820830,1208925819614629174706176,false,107⟩,
  ⟨1784,19683,45,224430718841879122717738532,2475880078570760549798248448,false,126⟩,
  ⟨8345,19683,88,1049724078365465972650488014,2475880078570760549798248448,false,124⟩,
  ⟨14906,177147,89,3255238607446272261429017,38685626227668133590597632,false,117⟩,
  ⟨73955,531441,62,2691741225000386131938137,19342813113834066795298816,false,102⟩,
  ⟨251102,1594323,90,1487523697310938866705,9444732965739290427392,false,100⟩,
  ⟨782543,1594323,91,74172288307584570813376,151115727451828646838272,false,107⟩,
  ⟨1313984,1594323,40,127533258197190778633694103,154742504910672534362390528,false,122⟩,
  ⟨428249,1594323,92,1268469235640985568207,4722366482869645213696,true,100⟩,
  ⟨959690,1594323,93,2842591396597533972773,4722366482869645213696,true,100⟩,
  ⟨1491131,1594323,94,8833427115108164754675,9444732965739290427392,false,99⟩,
  ⟨133004,4782969,9,8812667211490299849941329677,316912650057057350374175801344,true,123⟩,
  ⟨1727327,4782969,4,6985486891510584511800090,19342813113834066795298816,false,111⟩,
  ⟨3321650,4782969,44,13433091262788606776899727,19342813113834066795298816,true,109⟩,
  ⟨664445,1594323,95,16122503863951418010402282,38685626227668133590597632,false,123⟩,
  ⟨1195886,1594323,96,28337609967292443887306,37778931862957161709568,false,116⟩,
  ⟨310151,531441,4,22577094106742164970808527,38685626227668133590597632,false,112⟩,
  ⟨487298,531441,97,35472302849298209501007567,38685626227668133590597632,false,119⟩,
  ⟨34589,59049,3,21611141743559705080,36893488147419103232,false,97⟩,
  ⟨54272,177147,98,22605980750688492994,73786976294838206464,false,99⟩,
  ⟨113321,531441,99,8055746477334965216502,37778931862957161709568,false,108⟩,
  ⟨290468,531441,100,20648723764987352453024,37778931862957161709568,false,108⟩,
  ⟨467615,531441,101,33241701052639739689547,37778931862957161709568,false,108⟩,
  ⟨172370,531441,102,6126702786609547147671,18889465931478580854784,true,107⟩,
  ⟨349517,531441,103,12423191430435740765932,18889465931478580854784,false,102⟩,
  ⟨526664,531441,9,38337904792088441618829782,38685626227668133590597632,true,110⟩,
  ⟨3971,19683,104,975641612011213683650087,4835703278458516698824704,false,108⟩,
  ⟨10532,59049,31,26953569841986658853386,151115727451828646838272,false,106⟩,
  ⟨30215,59049,105,302052652314828936716,590295810358705651712,false,92⟩,
  ⟨49898,177147,106,20784080101433228636,73786976294838206464,false,97⟩,
  ⟨108947,177147,44,2904303287448275037331,4722366482869645213696,true,97⟩,
  ⟨167996,531441,107,186601060350200976745,590295810358705651712,false,92⟩,
  ⟨345143,531441,13,24535445150065249748247,37778931862957161709568,true,110⟩,
  ⟨522290,531441,108,580131600589338077887,590295810358705651712,false,92⟩,
  ⟨17093,59049,31,349953649804185401349939,1208925819614629174706176,false,109⟩,
  ⟨36776,59049,109,752928923009061792918713,1208925819614629174706176,false,106⟩,
  ⟨56459,531441,110,128433799579326464943049,1208925819614629174706176,true,108⟩,
  ⟨233606,531441,92,531409072784202856511774,1208925819614629174706176,true,108⟩,
  ⟨410753,531441,93,934384345989079248080500,1208925819614629174706176,true,108⟩,
  ⟨115508,531441,24,262758890647618595465951,1208925819614629174706176,false,115⟩,
  ⟨292655,531441,18,81266377423400266971,147573952589676412928,true,94⟩,
  ⟨469802,531441,111,16698584954021427790678,18889465931478580854784,true,105⟩,
  ⟨174557,177147,13,2382503890295464355933193,2417851639229258349412352,true,116⟩,
  ⟨6158,4782969,112,194565583369905119050,151115727451828646838272,false,109⟩,
  ⟨1600481,4782969,44,103560140255189921925409428,309485009821345068724781056,true,113⟩,
  ⟨3194804,4782969,113,826887240782553112668016481,1237940039285380274899124224,false,122⟩,
  ⟨537599,1594323,9,52178540442336526646521814,154742504910672534362390528,true,112⟩,
  ⟨1069040,1594323,71,25331878762832203312333,37778931862957161709568,false,109⟩,
  ⟨183305,531441,7,54654926219838693066723701236,158456325028528675187087900672,false,129⟩,
  ⟨360452,1594323,84,34164969517182747987879,151115727451828646838272,false,104⟩,
  ⟨891893,1594323,114,21134219666948074233492,37778931862957161709568,false,102⟩,
  ⟨1423334,4782969,115,23024433121007248363530537,77371252455336267181195264,false,120⟩,
  ⟨3017657,4782969,7,12203712651529834355982161,19342813113834066795298816,false,116⟩,
  ⟨4611980,4782969,4,298421072364925705937309518,309485009821345068724781056,false,115⟩,
  ⟨65207,1594323,116,386285971538867966391,9444732965739290427392,false,105⟩,
  ⟨596648,1594323,117,3534530293451964775522,9444732965739290427392,false,105⟩,
  ⟨1128089,1594323,2,54745289649070584501481443,77371252455336267181195264,false,118⟩,
  ⟨242354,531441,13,68913635784475211332911,151115727451828646838272,true,112⟩,
  ⟨419501,531441,105,15268549751690849315712676,19342813113834066795298816,false,107⟩,
  ⟨124256,177147,62,105997089052206536106556,151115727451828646838272,false,95⟩,
  ⟨25841,59049,118,32290879591587824018,73786976294838206464,false,98⟩,
  ⟨45524,531441,31,3236211959838372570424,37778931862957161709568,false,104⟩,
  ⟨222671,1594323,119,21105585663321013075931,151115727451828646838272,true,97⟩,
  ⟨754112,1594323,36,71477494813930562022019,151115727451828646838272,false,104⟩,
  ⟨1285553,1594323,120,243698807929080221936224,302231454903657293676544,false,110⟩,
  ⟨399818,531441,121,1819018658249161410782147,2417851639229258349412352,false,112⟩,
  ⟨104573,1594323,122,19823656148593337731377,302231454903657293676544,false,103⟩,
  ⟨636014,1594323,72,15070934306226554452944,37778931862957161709568,true,107⟩,
  ⟨1167455,1594323,123,221311292751031533515740,302231454903657293676544,false,103⟩,
  ⟨281720,531441,124,640859146987996444345254,1208925819614629174706176,false,106⟩,
  ⟨458867,1594323,84,10873275210342425374103,37778931862957161709568,false,102⟩,
  ⟨990308,4782969,125,31288336663993083480835,151115727451828646838272,false,111⟩,
  ⟨2584631,4782969,126,163320491629205264853852,302231454903657293676544,false,108⟩,
  ⟨4178954,4782969,127,1031501210665720166976,1180591620717411303424,false,110⟩,
  ⟨1521749,1594323,45,144236919142588799388596,151115727451828646838272,false,112⟩,
  ⟨163622,177147,128,8723647613704973046080,9444732965739290427392,false,106⟩,
  ⟨12719,177147,62,347204785455987530224026,4835703278458516698824704,false,100⟩,
  ⟨71768,177147,31,7836423513101972385995869,19342813113834066795298816,false,113⟩,
  ⟨130817,177147,48,28568055768759989302190946,38685626227668133590597632,false,112⟩,
  ⟨32402,177147,13,442252574864578026157641,2417851639229258349412352,true,116⟩,
  ⟨91451,177147,129,38092136269358240029,73786976294838206464,false,98⟩,
  ⟨150500,177147,43,128384604230255224527047,151115727451828646838272,true,110⟩,
  ⟨52085,531441,130,473935171334108191469098,4835703278458516698824704,false,100⟩,
  ⟨229232,1594323,9,177991361207775040660822402,1237940039285380274899124224,true,115⟩,
  ⟨760673,1594323,4,604813353952838108802237763050,1267650600228229401496703205376,false,127⟩,
  ⟨1292114,4782969,9,334428240243787296864523954,1237940039285380274899124224,true,115⟩,
  ⟨2886437,4782969,45,22798917236498435114468,37778931862957161709568,false,110⟩,
  ⟨4480760,4782969,15,144965199970921768349659179,154742504910672534362390528,false,116⟩,
  ⟨406379,531441,32,462217169621639915502362,604462909807314587353088,false,105⟩,
  ⟨111134,177147,97,94803331463182191896320,151115727451828646838272,false,111⟩,
  ⟨170183,531441,9,387133974970111308913094,1208925819614629174706176,true,105⟩,
  ⟨347330,1594323,13,134845311688531234215558035,618970019642690137449562112,true,124⟩,
  ⟨878771,4782969,4,7278264566814462862906694516,39614081257132168796771975168,false,122⟩,
  ⟨2473094,4782969,7,20482958319191852461830686238,39614081257132168796771975168,false,127⟩,
  ⟨4067417,4782969,1,2056131107883864871872232,2417851639229258349412352,true,108⟩,
  ⟨1410212,1594323,131,4177032405474278710799,4722366482869645213696,true,97⟩,
  ⟨524477,531441,17,1193084521379864092050524,1208925819614629174706176,false,106⟩,
  ⟨19280,59049,43,192738613359513075288,590295810358705651712,true,102⟩,
  ⟨38963,59049,50,3116031067832653006872,4722366482869645213696,false,92⟩,
  ⟨58646,59049,132,1200679226570035561328408,1208925819614629174706176,false,108⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1789_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.split (.split (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.leaf 4) (.leaf 5)) (.leaf 6) (.leaf 7)) (.split (.split (.leaf 8) (.leaf 9) (.leaf 10)) (.split (.leaf 11) (.leaf 12) (.leaf 13)) (.leaf 14))) (.split (.leaf 15) (.split (.split (.leaf 16) (.leaf 17) (.split (.leaf 18) (.leaf 19) (.leaf 20))) (.leaf 21) (.leaf 22)) (.split (.split (.leaf 23) (.leaf 24) (.leaf 25)) (.split (.leaf 26) (.leaf 27) (.split (.leaf 28) (.leaf 29) (.leaf 30))) (.leaf 31))) (.split (.split (.split (.leaf 32) (.leaf 33) (.leaf 34)) (.leaf 35) (.leaf 36)) (.leaf 37) (.leaf 38))) (.split (.leaf 39) (.split (.split (.leaf 40) (.split (.leaf 41) (.leaf 42) (.split (.leaf 43) (.leaf 44) (.leaf 45))) (.leaf 46)) (.split (.leaf 47) (.split (.leaf 48) (.leaf 49) (.split (.leaf 50) (.leaf 51) (.leaf 52))) (.leaf 53)) (.leaf 54)) (.leaf 55)) (.split (.split (.split (.leaf 56) (.leaf 57) (.split (.split (.leaf 58) (.leaf 59) (.leaf 60)) (.split (.leaf 61) (.leaf 62) (.leaf 63)) (.split (.leaf 64) (.leaf 65) (.leaf 66)))) (.split (.split (.leaf 67) (.leaf 68) (.leaf 69)) (.leaf 70) (.split (.split (.leaf 71) (.leaf 72) (.leaf 73)) (.leaf 74) (.split (.leaf 75) (.leaf 76) (.leaf 77)))) (.split (.leaf 78) (.split (.leaf 79) (.split (.leaf 80) (.leaf 81) (.leaf 82)) (.leaf 83)) (.split (.leaf 84) (.leaf 85) (.split (.leaf 86) (.split (.leaf 87) (.leaf 88) (.leaf 89)) (.leaf 90))))) (.leaf 91) (.leaf 92))) (.split (.leaf 93) (.leaf 94) (.split (.split (.leaf 95) (.split (.leaf 96) (.leaf 97) (.split (.leaf 98) (.leaf 99) (.leaf 100))) (.leaf 101)) (.split (.leaf 102) (.split (.leaf 103) (.leaf 104) (.leaf 105)) (.leaf 106)) (.split (.leaf 107) (.leaf 108) (.leaf 109)))) (.split (.leaf 110) (.split (.split (.split (.leaf 111) (.leaf 112) (.leaf 113)) (.leaf 114) (.leaf 115)) (.split (.leaf 116) (.split (.leaf 117) (.split (.leaf 118) (.leaf 119) (.split (.leaf 120) (.leaf 121) (.leaf 122))) (.leaf 123)) (.split (.leaf 124) (.leaf 125) (.split (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.leaf 129) (.leaf 130)))) (.leaf 131)) (.split (.leaf 132) (.split (.split (.leaf 133) (.split (.leaf 134) (.leaf 135) (.leaf 136)) (.leaf 137)) (.split (.leaf 138) (.leaf 139) (.leaf 140)) (.split (.split (.leaf 141) (.leaf 142) (.split (.leaf 143) (.leaf 144) (.split (.leaf 145) (.leaf 146) (.split (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.leaf 150) (.split (.leaf 151) (.leaf 152) (.leaf 153)))))) (.leaf 154) (.leaf 155))) (.leaf 156))))
theorem sector1789_2187 : Span 1789 2187 := section_paid cover1789_2187 paths (by decide +kernel)
private def cover1784_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 157) (.leaf 158) (.split (.split (.leaf 159) (.split (.leaf 160) (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.split (.leaf 164) (.leaf 165) (.leaf 166))) (.split (.split (.split (.leaf 167) (.leaf 168) (.leaf 169)) (.leaf 170) (.leaf 171)) (.leaf 172) (.leaf 173))) (.leaf 174) (.split (.leaf 175) (.split (.leaf 176) (.leaf 177) (.leaf 178)) (.split (.leaf 179) (.leaf 180) (.leaf 181))))) (.split (.leaf 182) (.split (.leaf 183) (.leaf 184) (.split (.leaf 185) (.leaf 186) (.split (.leaf 187) (.leaf 188) (.leaf 189)))) (.split (.leaf 190) (.leaf 191) (.split (.split (.leaf 192) (.leaf 193) (.leaf 194)) (.split (.leaf 195) (.leaf 196) (.leaf 197)) (.leaf 198)))) (.split (.split (.split (.split (.split (.split (.leaf 199) (.leaf 200) (.leaf 201)) (.leaf 202) (.leaf 203)) (.leaf 204) (.split (.leaf 205) (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209)))) (.split (.split (.leaf 210) (.leaf 211) (.leaf 212)) (.leaf 213) (.leaf 214)) (.leaf 215)) (.leaf 216) (.split (.split (.leaf 217) (.split (.leaf 218) (.leaf 219) (.leaf 220)) (.leaf 221)) (.split (.split (.leaf 222) (.leaf 223) (.leaf 224)) (.leaf 225) (.split (.leaf 226) (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.leaf 230))) (.leaf 231))) (.split (.split (.leaf 232) (.leaf 233) (.leaf 234)) (.split (.leaf 235) (.leaf 236) (.leaf 237)) (.split (.split (.leaf 238) (.split (.leaf 239) (.leaf 240) (.split (.leaf 241) (.leaf 242) (.leaf 243))) (.leaf 244)) (.leaf 245) (.split (.leaf 246) (.split (.leaf 247) (.split (.leaf 248) (.leaf 249) (.leaf 250)) (.leaf 251)) (.leaf 252)))) (.split (.leaf 253) (.leaf 254) (.leaf 255))))
theorem sector1784_2187 : Span 1784 2187 := section_paid cover1784_2187 paths (by decide +kernel)
#print axioms sector1789_2187
end CollatzConjecture.Row314Shared32DirectPage0704
