import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C2
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C50
import Collatz.Community.Ledger.Row314Common34C53
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C82
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Common34F48
import Collatz.Community.Ledger.Row314Exact30ComplementWallet019
import Collatz.Community.Ledger.Row314Exact30ComplementWallet025
import Collatz.Community.Ledger.Row314Exact30ComplementWallet075
import Collatz.Community.Ledger.Row314Exact30ComplementWallet077
import Collatz.Community.Ledger.Row314Exact30ComplementWallet199
import Collatz.Community.Ledger.Row314Exact30ComplementWallet201
import Collatz.Community.Ledger.Row314Exact30PositiveWallet006
import Collatz.Community.Ledger.Row314Exact30PositiveWallet007
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314Shared32DirectPage0921
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p1 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p2 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p3 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p4 : Price := ⟨(27627298393906,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1358 k⟩
private def p5 : Price := ⟨(47418507693874,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1359 k⟩
private def p6 : Price := ⟨(7836089093938,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1357 k⟩
private def p7 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p8 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p9 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p10 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p11 : Price := ⟨(65563582258,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet194 k⟩
private def p12 : Price := ⟨(5875910290,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry478 k⟩
private def p13 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p14 : Price := ⟨(2043299681074,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet42 k⟩
private def p15 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p16 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p17 : Price := ⟨(44563026322,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry194 k⟩
private def p18 : Price := ⟨(75697796818,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry474 k⟩
private def p19 : Price := ⟨(5095868050,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry473 k⟩
private def p20 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p21 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p22 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p23 : Price := ⟨(135013846834,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet98 k⟩
private def p24 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p25 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p26 : Price := ⟨(43299063442,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry217 k⟩
private def p27 : Price := ⟨(14308034194,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry216 k⟩
private def p28 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p29 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p30 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p31 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p32 : Price := ⟨(28970190226,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry41 k⟩
private def p33 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p34 : Price := ⟨(4491888274,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry65 k⟩
private def p35 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p36 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p37 : Price := ⟨(7080472594,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry140 k⟩
private def p38 : Price := ⟨(18988377490,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry258 k⟩
private def p39 : Price := ⟨(6303827602,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry476 k⟩
private def p40 : Price := ⟨(2679948946,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry66 k⟩
private def p41 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p42 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p43 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p44 : Price := ⟨(6860145682,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry247 k⟩
private def p45 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p46 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p47 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p48 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p49 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p50 : Price := ⟨(19089582994,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1723 k⟩
private def p51 : Price := ⟨(96398994322,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1722 k⟩
private def p52 : Price := ⟨(9412230610,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry65 k⟩
private def p53 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p54 : Price := ⟨(1146843154,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry323 k⟩
private def p55 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p56 : Price := ⟨(14261709394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry538 k⟩
private def p57 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p58 : Price := ⟨(6095077954354,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet362 k⟩
private def p59 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p60 : Price := ⟨(447096466,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry216 k⟩
private def p61 : Price := ⟨(220604050,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry122 k⟩
private def p62 : Price := ⟨(638808477490,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray603 k⟩
private def p63 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p64 : Price := ⟨(2228007826,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry63 k⟩
private def p65 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p66 : Price := ⟨(4485271730482,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray465 k⟩
private def p67 : Price := ⟨(10181292562,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry103 k⟩
private def p68 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p69 : Price := ⟨(4871711314,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry232 k⟩
private def p70 : Price := ⟨(85268089234,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 k⟩
private def p71 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p72 : Price := ⟨(11668571794,24461180928),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry984 k⟩
private def p73 : Price := ⟨(380372626,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry643 k⟩
private def p74 : Price := ⟨(833357458,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry642 k⟩
private def p75 : Price := ⟨(531367570,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry391 k⟩
private def p76 : Price := ⟨(984352402,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry395 k⟩
private def p77 : Price := ⟨(2796291730,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2654 k⟩
private def p78 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p79 : Price := ⟨(14408894098,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry673 k⟩
private def p80 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p81 : Price := ⟨(4362825106,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry76 k⟩
private def p82 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p83 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p84 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p85 : Price := ⟨(30344832658,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry649 k⟩
private def p86 : Price := ⟨(1353803410,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry650 k⟩
private def p87 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p88 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p89 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p90 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p91 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p92 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p93 : Price := ⟨(3097042066,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry14 k⟩
private def p94 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p95 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p96 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p97 : Price := ⟨(14984407954,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry660 k⟩
private def p98 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p99 : Price := ⟨(9728286227506,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1551 k⟩
private def p100 : Price := ⟨(285398175538,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet46 k⟩
private def p101 : Price := ⟨(594635820850,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet45 k⟩
private def p102 : Price := ⟨(903873466162,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet364 k⟩
private def p103 : Price := ⟨(938567314,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry201 k⟩
private def p104 : Price := ⟨(485582482,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry99 k⟩
private def p105 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p106 : Price := ⟨(77883416722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry369 k⟩
private def p107 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p108 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p109 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p110 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p111 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p112 : Price := ⟨(98786610155314,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray169 k⟩
private def p113 : Price := ⟨(19621772955442,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray152 k⟩
private def p114 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p115 : Price := ⟨(181334092206898,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1822 k⟩
private def p116 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p117 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p118 : Price := ⟨(10221141394,36691771392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry882 k⟩
private def p119 : Price := ⟨(3295407826,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1609 k⟩
private def p120 : Price := ⟨(4671631378,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1698 k⟩
private def p121 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p122 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p123 : Price := ⟨(4365893170,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet548 k⟩
private def p124 : Price := ⟨(469288594,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry264 k⟩
private def p125 : Price := ⟨(922273426,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry265 k⟩
private def p126 : Price := ⟨(76929613714,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1756 k⟩
private def p127 : Price := ⟨(6391318834,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet392 k⟩
private def p128 : Price := ⟨(4643622802,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry253 k⟩
private def p129 : Price := ⟨(24569605522,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry566 k⟩
private def p130 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p131 : Price := ⟨(14915418418,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet314 k⟩
private def p132 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p133 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p134 : Price := ⟨(97204457170,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry315 k⟩
private def p135 : Price := ⟨(18560346706,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2710 k⟩
private def p136 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p137 : Price := ⟨(1006058386,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1188 k⟩
private def p138 : Price := ⟨(1285436019216178,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4830 k⟩
private def p139 : Price := ⟨(18798624018226,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4782 k⟩
private def p140 : Price := ⟨(652117321617202,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1871 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140]
private def entries : Array Entry := #[
  ⟨305,59049,0,781059813876926745897,151115727451828646838272,false,95⟩,
  ⟨19988,59049,1,204611875857945902767952,604462909807314587353088,false,105⟩,
  ⟨39671,59049,2,12995184398732291153674132,19342813113834066795298816,false,115⟩,
  ⟨6866,177147,3,93715713052871696326676,2417851639229258349412352,false,101⟩,
  ⟨65915,531441,4,2287969613298096922,18446744073709551616,false,105⟩,
  ⟨243062,531441,5,8436884304534614127,18446744073709551616,false,105⟩,
  ⟨420209,531441,6,14585798995771131333,18446744073709551616,false,105⟩,
  ⟨124964,177147,7,106601050367023578912601,151115727451828646838272,false,95⟩,
  ⟨26549,59049,8,135887210696045984014704,302231454903657293676544,true,108⟩,
  ⟨46232,59049,9,1893048231978120655254934,2417851639229258349412352,false,108⟩,
  ⟨13427,59049,10,17181166290474979688307,75557863725914323419136,false,103⟩,
  ⟨33110,177147,11,3530593405481646180113,18889465931478580854784,false,115⟩,
  ⟨92159,531441,12,409461752054493324932,2361183241434822606848,false,99⟩,
  ⟨269306,531441,13,38288730641048560870877,75557863725914323419136,false,108⟩,
  ⟨446453,531441,14,15868671304088333835980,18889465931478580854784,true,112⟩,
  ⟨151208,531441,15,1375878032480770851552910,4835703278458516698824704,false,114⟩,
  ⟨328355,531441,10,2987779125300276417827811,4835703278458516698824704,false,109⟩,
  ⟨505502,531441,16,71870003408121593501600,75557863725914323419136,false,111⟩,
  ⟨52793,59049,15,67553075441084528634398,75557863725914323419136,false,108⟩,
  ⟨2492,19683,1,153070526601338372424456,1208925819614629174706176,false,106⟩,
  ⟨9053,59049,9,23724620791731829930376084,154742504910672534362390528,false,114⟩,
  ⟨28736,59049,9,18385121035633791028118,37778931862957161709568,false,102⟩,
  ⟨48419,59049,17,3872262290410772283079,4722366482869645213696,false,104⟩,
  ⟨15614,531441,18,554989046881418492801,18889465931478580854784,false,107⟩,
  ⟨192761,531441,19,6851477690707612111063,18889465931478580854784,false,100⟩,
  ⟨369908,1594323,20,140244974235027261112796,604462909807314587353088,false,97⟩,
  ⟨901349,1594323,21,170866305418732728448576,302231454903657293676544,false,107⟩,
  ⟨1432790,4782969,22,724293663253204870242010,2417851639229258349412352,true,106⟩,
  ⟨3027113,4782969,23,24483907354607322454071682,38685626227668133590597632,false,123⟩,
  ⟨4621436,4782969,24,4672389512145420873033824,4835703278458516698824704,false,114⟩,
  ⟨74663,4782969,9,38649034540078174222163055,2475880078570760549798248448,false,118⟩,
  ⟨1668986,4782969,13,863942394063665024154912537,2475880078570760549798248448,false,123⟩,
  ⟨3263309,4782969,25,26394308649800810532619714,38685626227668133590597632,false,112⟩,
  ⟨606104,1594323,26,28724379368402751849341,75557863725914323419136,false,105⟩,
  ⟨1137545,1594323,27,53910333943707526322387,75557863725914323419136,false,105⟩,
  ⟨251810,531441,28,1145639326547158611261760,2417851639229258349412352,true,103⟩,
  ⟨428957,1594323,10,2602119830609215192532284,9671406556917033397649408,false,110⟩,
  ⟨960398,1594323,25,364120126015514145317642,604462909807314587353088,false,106⟩,
  ⟨1491839,4782969,29,48265195743398599774037870,154742504910672534362390528,false,113⟩,
  ⟨3086162,4782969,30,25560583862687431141077668071,39614081257132168796771975168,false,130⟩,
  ⟨4680485,4782969,31,38765277615064820740001659794,39614081257132168796771975168,false,124⟩,
  ⟨133712,177147,32,28515888856593285429857,37778931862957161709568,false,106⟩,
  ⟨35297,59049,33,184998134837394801516202224,309485009821345068724781056,false,123⟩,
  ⟨54980,177147,34,5862626236528384557246,18889465931478580854784,false,100⟩,
  ⟨114029,1594323,35,5404051057935368078002,75557863725914323419136,true,100⟩,
  ⟨645470,4782969,15,1305173573684912748844758,9671406556917033397649408,false,115⟩,
  ⟨2239793,4782969,36,72463612149182782102312703,154742504910672534362390528,true,122⟩,
  ⟨3834116,4782969,2,1938194486240733753486083,2417851639229258349412352,false,112⟩,
  ⟨1176911,1594323,37,27887980104272458512047,37778931862957161709568,false,107⟩,
  ⟨291176,531441,38,323422716789928739898,590295810358705651712,false,97⟩,
  ⟨468323,531441,39,16646015581103913295025,18889465931478580854784,false,100⟩,
  ⟨173078,177147,40,18455603524180771793769,18889465931478580854784,false,100⟩,
  ⟨4679,531441,41,1330535266989030106237,151115727451828646838272,false,102⟩,
  ⟨181826,531441,42,51702444417598579052328,151115727451828646838272,false,102⟩,
  ⟨358973,531441,43,13065517256730640383797662,19342813113834066795298816,false,106⟩,
  ⟨63728,177147,44,6795439368947079908100,18889465931478580854784,false,105⟩,
  ⟨122777,531441,45,34911808034062062736964,151115727451828646838272,false,102⟩,
  ⟨299924,531441,9,87330526397103730363448914,154742504910672534362390528,false,114⟩,
  ⟨477071,531441,46,135655626335281160629145,151115727451828646838272,false,102⟩,
  ⟨24362,531441,47,221677249968038470763158,4835703278458516698824704,false,111⟩,
  ⟨201509,531441,48,1833578342787544037038059,4835703278458516698824704,false,111⟩,
  ⟨378656,531441,49,3445479435607049603312960,4835703278458516698824704,false,111⟩,
  ⟨83411,1594323,50,1976504203753143210560,37778931862957161709568,false,107⟩,
  ⟨614852,1594323,51,14569481491405530447082,37778931862957161709568,false,107⟩,
  ⟨1146293,1594323,25,27814357789755307708011989,38685626227668133590597632,false,112⟩,
  ⟨260558,531441,52,148179919191294534945626,302231454903657293676544,false,109⟩,
  ⟨437705,531441,53,15557733593282102052362,18889465931478580854784,false,101⟩,
  ⟨142460,531441,54,79118528962059052425,295147905179352825856,false,95⟩,
  ⟨319607,531441,22,727044767833470270305414,1208925819614629174706176,true,105⟩,
  ⟨496754,1594323,55,753346694025564441249375,2417851639229258349412352,true,106⟩,
  ⟨1028195,1594323,10,97456077527207326524179,151115727451828646838272,false,104⟩,
  ⟨1559636,1594323,56,1182623893422535003762162,1208925819614629174706176,false,111⟩,
  ⟨44045,59049,22,230847765922038515401354973,309485009821345068724781056,true,113⟩,
  ⟨11240,1594323,24,532693588637736801322,75557863725914323419136,false,108⟩,
  ⟨542681,4782969,57,548664494164106907186549,4835703278458516698824704,true,110⟩,
  ⟨2137004,4782969,9,4321131173967224946922900,9671406556917033397649408,false,110⟩,
  ⟨3731327,4782969,36,60359466876849888635781082,77371252455336267181195264,true,121⟩,
  ⟨1074122,4782969,58,135745607304659428659772,604462909807314587353088,false,117⟩,
  ⟨2668445,4782969,28,10791463805027123982212299,19342813113834066795298816,true,106⟩,
  ⟨4262768,4782969,59,4309767044076286561827983,4835703278458516698824704,false,107⟩,
  ⟨188387,1594323,60,142848188486495919344093,1208925819614629174706176,false,103⟩,
  ⟨719828,1594323,1,1091646923382744621825638,2417851639229258349412352,false,107⟩,
  ⟨1251269,1594323,61,948798734896248702481544,1208925819614629174706176,false,103⟩,
  ⟨365534,531441,9,13304317418629826393614836,19342813113834066795298816,false,111⟩,
  ⟨70289,1594323,15,6822160355110549204755710,154742504910672534362390528,false,119⟩,
  ⟨601730,1594323,62,3564635945149824665866,9444732965739290427392,false,111⟩,
  ⟨1133171,1594323,63,53703042136503371799973,75557863725914323419136,false,102⟩,
  ⟨247436,1594323,64,375246437685186592370122,2417851639229258349412352,false,109⟩,
  ⟨778877,1594323,25,4724787936379757502030316,9671406556917033397649408,false,110⟩,
  ⟨1310318,1594323,65,1987147530504692158645016,2417851639229258349412352,false,105⟩,
  ⟨424583,531441,66,14737624049875736696,18446744073709551616,false,105⟩,
  ⟨129338,177147,67,220664605793396720632031,302231454903657293676544,false,108⟩,
  ⟨30923,177147,9,1688263742657009839308698,9671406556917033397649408,false,110⟩,
  ⟨89972,177147,9,2398469691550791490164,4722366482869645213696,false,99⟩,
  ⟨149021,531441,49,1355978018989172017401298,4835703278458516698824704,false,111⟩,
  ⟨326168,531441,47,2967879111808677583676200,4835703278458516698824704,false,111⟩,
  ⟨503315,531441,48,4579780204628183149951101,4835703278458516698824704,false,111⟩,
  ⟨50606,177147,9,353646652314028401086906186,1237940039285380274899124224,false,117⟩,
  ⟨109655,177147,9,5986666656842358016041748,9671406556917033397649408,false,110⟩,
  ⟨168704,531441,68,5996398985990474706114,18889465931478580854784,false,100⟩,
  ⟨345851,531441,69,98343101038533346595004,151115727451828646838272,false,106⟩,
  ⟨522998,531441,70,4647344068410715485658,4722366482869645213696,false,105⟩,
  ⟨17801,177147,29,485931628479725904926584,4835703278458516698824704,false,108⟩,
  ⟨76850,177147,71,262229090162403933900185,604462909807314587353088,false,104⟩,
  ⟨135899,531441,55,1236577938039579012492131,4835703278458516698824704,true,107⟩,
  ⟨313046,531441,1,1390858901786662391976,2361183241434822606848,false,97⟩,
  ⟨490193,531441,10,278773757729911884065120,302231454903657293676544,false,105⟩,
  ⟨37484,1594323,21,1819079098227367870254540,77371252455336267181195264,false,115⟩,
  ⟨568925,1594323,22,13804748291669728465326467,38685626227668133590597632,true,110⟩,
  ⟨1100366,1594323,72,417186828659777703055089,604462909807314587353088,false,104⟩,
  ⟨214631,531441,73,7628821967723191570107,18889465931478580854784,false,98⟩,
  ⟨391778,531441,74,13925310611549385188368,18889465931478580854784,false,98⟩,
  ⟨96533,531441,75,3431162871839062491266,18889465931478580854784,false,98⟩,
  ⟨273680,531441,76,9727651515665256109527,18889465931478580854784,false,98⟩,
  ⟨450827,1594323,77,5341380053163816575929,18889465931478580854784,false,98⟩,
  ⟨982268,1594323,78,186205899151840163107059,302231454903657293676544,false,107⟩,
  ⟨1513709,1594323,79,286949717453059260999241,302231454903657293676544,false,107⟩,
  ⟨155582,4782969,15,5033521989205221403932469,154742504910672534362390528,false,119⟩,
  ⟨1749905,4782969,55,3538397309964337470295507,9671406556917033397649408,true,108⟩,
  ⟨3344228,4782969,80,27048797982413394411381539,38685626227668133590597632,true,115⟩,
  ⟨687023,1594323,36,65118555603359221027923,151115727451828646838272,true,112⟩,
  ⟨1218464,1594323,9,30275132392464389236068084446,39614081257132168796771975168,false,122⟩,
  ⟨332729,531441,81,92394383309432192569,147573952589676412928,true,96⟩,
  ⟨509876,4782969,63,515497805011442183600645,4835703278458516698824704,false,108⟩,
  ⟨2104199,4782969,82,1115369713345991933886749688115,2535301200456458802993406410752,false,128⟩,
  ⟨3698522,4782969,22,1914521595213032097869029554,2475880078570760549798248448,true,116⟩,
  ⟨1041317,1594323,83,6316789015707664234153677,9671406556917033397649408,false,117⟩,
  ⟨1572758,4782969,84,101766306147697870578170436,309485009821345068724781056,false,122⟩,
  ⟨3167081,4782969,9,1639423808705169814558111092,2475880078570760549798248448,false,118⟩,
  ⟨4761404,4782969,9,2464717168228756664490861722,2475880078570760549798248448,false,118⟩,
  ⟨57167,531441,85,253992896651377433123,2361183241434822606848,false,101⟩,
  ⟨234314,531441,86,1041053977129651635406,2361183241434822606848,false,101⟩,
  ⟨411461,4782969,49,3327981900427584102743316,38685626227668133590597632,false,114⟩,
  ⟨2005784,4782969,87,16223190642983628632942402,38685626227668133590597632,false,119⟩,
  ⟨3600107,4782969,47,29118399385539673163141738,38685626227668133590597632,false,114⟩,
  ⟨942902,1594323,9,1464265884405682997659498974,2475880078570760549798248448,false,118⟩,
  ⟨1474343,1594323,29,139743606196854849096206,151115727451828646838272,false,103⟩,
  ⟨116216,177147,88,12392318163459252013218,18889465931478580854784,false,100⟩,
  ⟨175265,177147,89,4784334542665074081659672,4835703278458516698824704,false,114⟩,
  ⟨436,1594323,90,10336199321876464203,37778931862957161709568,false,102⟩,
  ⟨531877,1594323,91,12603313486974263700726,37778931862957161709568,false,102⟩,
  ⟨1063318,1594323,92,6450250438304422639935735,9671406556917033397649408,false,122⟩,
  ⟨177583,531441,93,394499558925563019660,1180591620717411303424,true,98⟩,
  ⟨354730,1594323,94,8405654391090134621885,37778931862957161709568,false,102⟩,
  ⟨886171,1594323,13,2687824854879042797876233,4835703278458516698824704,false,114⟩,
  ⟨1417612,1594323,95,33591608966394909094930,37778931862957161709568,false,102⟩,
  ⟨59485,4782969,96,3849027305335246822012538,309485009821345068724781056,false,122⟩,
  ⟨1653808,4782969,21,209005268058171099733605,604462909807314587353088,false,108⟩,
  ⟨3248131,4782969,21,420344734372463918610402525,618970019642690137449562112,false,118⟩,
  ⟨590926,1594323,97,56010132742409226908026,151115727451828646838272,false,107⟩,
  ⟨1122367,4782969,1,141842722524025034472152,604462909807314587353088,false,105⟩,
  ⟨2716690,4782969,9,343330359126463230256514,604462909807314587353088,false,106⟩,
  ⟨4311013,4782969,36,544817995728901426040876,604462909807314587353088,true,114⟩,
  ⟨236632,531441,98,17225364461058197204965288,38685626227668133590597632,false,122⟩,
  ⟨413779,531441,13,117658489076618131777988,151115727451828646838272,false,109⟩,
  ⟨118534,177147,99,197492034134387989459,295147905179352825856,false,108⟩,
  ⟨20119,531441,100,44694634268552263090,1180591620717411303424,true,105⟩,
  ⟨197266,531441,101,438225174507689364231,1180591620717411303424,true,105⟩,
  ⟨374413,531441,102,831755714746826465372,1180591620717411303424,true,105⟩,
  ⟨79168,531441,103,45023099139822411981857,302231454903657293676544,false,102⟩,
  ⟨256315,531441,8,1166135339528332078992312,2417851639229258349412352,true,111⟩,
  ⟨433462,531441,104,246510735742260607766220,302231454903657293676544,false,102⟩,
  ⟨138217,531441,55,10061359604082616910410522,38685626227668133590597632,true,110⟩,
  ⟨315364,1594323,21,7472841258671439271031,37778931862957161709568,false,104⟩,
  ⟨846805,1594323,105,160526548370590612060436,302231454903657293676544,false,107⟩,
  ⟨1378246,1594323,16,16721303466995821436967552,19342813113834066795298816,false,119⟩,
  ⟨492511,531441,9,35011501063666705049618,37778931862957161709568,false,102⟩,
  ⟨39802,177147,96,34768256965284439390268696,154742504910672534362390528,false,121⟩,
  ⟨98851,177147,24,5396818245969288594441588,9671406556917033397649408,true,115⟩,
  ⟨157900,177147,106,2104643660060620050534,2361183241434822606848,true,104⟩,
  ⟨6997,59049,36,2292089076518294329516839,19342813113834066795298816,true,119⟩,
  ⟨26680,59049,29,273115420243634893581786,604462909807314587353088,false,105⟩,
  ⟨46363,177147,13,1265608151589528238309668,4835703278458516698824704,false,114⟩,
  ⟨105412,1594323,107,624459471442932683286,9444732965739290427392,false,105⟩,
  ⟨636853,1594323,10,61811978950345187203764556,154742504910672534362390528,false,114⟩,
  ⟨1168294,4782969,59,4724700580023723555190052,19342813113834066795298816,false,109⟩,
  ⟨2762617,4782969,9,1430055033766623464997076943,2475880078570760549798248448,false,118⟩,
  ⟨4356940,4782969,13,2255348393290210314929826425,2475880078570760549798248448,false,123⟩,
  ⟨282559,1594323,108,13712377818431200894949820,77371252455336267181195264,false,119⟩,
  ⟨814000,4782969,9,205743725539287968517430,1208925819614629174706176,false,107⟩,
  ⟨2408323,4782969,8,2493313018856097218912922608,4951760157141521099596496896,true,122⟩,
  ⟨4002646,4782969,83,4046777087796163006619561,4835703278458516698824704,false,116⟩,
  ⟨1345441,1594323,108,32646606394327689507873424,38685626227668133590597632,false,118⟩,
  ⟨459706,1594323,2,5577295911700474312103932,19342813113834066795298816,false,115⟩,
  ⟨991147,4782969,109,1002075023581541381433636,4835703278458516698824704,false,114⟩,
  ⟨2585470,4782969,9,1306988058200523473854268,2417851639229258349412352,true,108⟩,
  ⟨4179793,4782969,36,4126833212129445814436,4722366482869645213696,true,107⟩,
  ⟨1522588,4782969,9,100884505418446268237432169878,316912650057057350374175801344,false,125⟩,
  ⟨3116911,4782969,9,3226907116210396641075372180,4951760157141521099596496896,false,119⟩,
  ⟨4711234,4782969,110,76210841175899536577201167,77371252455336267181195264,false,117⟩,
  ⟨164461,531441,111,5985880449638052494479298,19342813113834066795298816,true,116⟩,
  ⟨341608,4782969,112,2634998919363249621,36893488147419103232,false,107⟩,
  ⟨1935931,4782969,9,1957275671178285420707652,4835703278458516698824704,false,109⟩,
  ⟨3530254,4782969,113,27230657684309318443,36893488147419103232,false,107⟩,
  ⟨873049,1594323,114,84736794492667044146340951,154742504910672534362390528,false,114⟩,
  ⟨1404490,4782969,9,5816218857083358816731214618,19807040628566084398385987584,false,121⟩,
  ⟨2998813,4782969,1,97020044791187918876508944,154742504910672534362390528,false,113⟩,
  ⟨4593136,4782969,9,37150219940353024249326540,38685626227668133590597632,false,112⟩,
  ⟨518755,4782969,22,4296496740623723411837964621,39614081257132168796771975168,true,120⟩,
  ⟨2113078,4782969,13,8750595246500556505380902665,19807040628566084398385987584,false,126⟩,
  ⟨3707401,4782969,55,3748276885422180494346431,4835703278458516698824704,true,107⟩,
  ⟨1050196,4782969,9,16988401024901406142212205,77371252455336267181195264,false,113⟩,
  ⟨2644519,4782969,9,1368922192320431846483539988,2475880078570760549798248448,false,118⟩,
  ⟨4238842,4782969,115,32696359632075111514,36893488147419103232,false,110⟩,
  ⟨1581637,4782969,116,1599075428329506405979896,4835703278458516698824704,false,111⟩,
  ⟨3175960,4782969,10,401372065143626496531849,604462909807314587353088,false,106⟩,
  ⟨4770283,4782969,117,9645755227937035077059322,9671406556917033397649408,false,109⟩,
  ⟨13558,1594323,55,82246120992795711442083,9671406556917033397649408,true,108⟩,
  ⟨544999,1594323,107,26448386453054454751936698,77371252455336267181195264,false,118⟩,
  ⟨1076440,4782969,48,4457711269390211738652612587,19807040628566084398385987584,false,123⟩,
  ⟨2670763,4782969,9,345626817049340829316081578,618970019642690137449562112,false,116⟩,
  ⟨4265086,4782969,47,17662405021767601337576604310,19807040628566084398385987584,false,123⟩,
  ⟨190705,531441,118,6778399509018355989993,18889465931478580854784,true,98⟩,
  ⟨367852,4782969,48,2975263437447293066411791,38685626227668133590597632,false,114⟩,
  ⟨1962175,4782969,47,15870472180003337596611002,38685626227668133590597632,false,114⟩,
  ⟨3556498,4782969,49,28765680922559382126810212,38685626227668133590597632,false,114⟩,
  ⟨899293,1594323,29,1331848086846797102626,2361183241434822606848,false,97⟩,
  ⟨1430734,4782969,47,11572069265817989419877928,38685626227668133590597632,false,114⟩,
  ⟨3025057,4782969,49,24467278008374033950077138,38685626227668133590597632,false,114⟩,
  ⟨4619380,4782969,48,37362486750930078480276349,38685626227668133590597632,false,114⟩,
  ⟨72607,531441,55,10570712732197793428081300,77371252455336267181195264,true,111⟩,
  ⟨249754,1594323,119,5779446000625273782,36893488147419103232,false,96⟩,
  ⟨781195,1594323,120,148089039938341340715722,302231454903657293676544,false,107⟩,
  ⟨1312636,1594323,121,62208214559890109651976,75557863725914323419136,false,103⟩,
  ⟨426901,1594323,21,10358591283736995258146408,38685626227668133590597632,false,114⟩,
  ⟨958342,1594323,122,1453362501643314986771600,2417851639229258349412352,true,114⟩,
  ⟨1489783,1594323,55,36149008768849084318544811,38685626227668133590597632,false,110⟩,
  ⟨131656,531441,123,36559140320908526957,147573952589676412928,true,95⟩,
  ⟨308803,1594323,124,114333943801067552800,590295810358705651712,false,93⟩,
  ⟨840244,1594323,83,637131190109462739703849,1208925819614629174706176,false,114⟩,
  ⟨1371685,1594323,125,507864484040204653941,590295810358705651712,false,93⟩,
  ⟨485950,1594323,126,11515031499152452458063,37778931862957161709568,false,105⟩,
  ⟨1017391,1594323,47,49373201995376311694513073,77371252455336267181195264,false,115⟩,
  ⟨1548832,1594323,1,2405235823375628824157166928,2475880078570760549798248448,false,117⟩,
  ⟨33241,177147,13,232296424637631801236985736,1237940039285380274899124224,false,122⟩,
  ⟨92290,177147,9,644943104399425226203360478,1237940039285380274899124224,false,117⟩,
  ⟨151339,177147,22,16137539431170938891139,18889465931478580854784,true,99⟩,
  ⟨52924,1594323,127,1254087042546803598675,37778931862957161709568,false,109⟩,
  ⟨584365,1594323,36,14519699327102946729208272513,39614081257132168796771975168,true,130⟩,
  ⟨1115806,1594323,9,110897572317921345312529091220,158456325028528675187087900672,false,124⟩,
  ⟨230071,1594323,128,681468267303866584689,4722366482869645213696,false,102⟩,
  ⟨761512,1594323,114,1154862299269332474498470,2417851639229258349412352,false,108⟩,
  ⟨1292953,1594323,129,7659425178433926787640,9444732965739290427392,false,106⟩,
  ⟨407218,531441,130,14821486439907934857763942,19342813113834066795298816,true,119⟩,
  ⟨111973,531441,21,509434894305570551991261,2417851639229258349412352,false,110⟩,
  ⟨289120,1594323,131,3425482918529487851898,18889465931478580854784,false,108⟩,
  ⟨820561,1594323,132,9721971562355681470159,18889465931478580854784,true,102⟩,
  ⟨1352002,1594323,133,16018460206181875088420,18889465931478580854784,true,102⟩,
  ⟨466267,1594323,134,1381078116617888097829,4722366482869645213696,false,106⟩,
  ⟨997708,1594323,135,1477600138787218251197,2361183241434822606848,false,103⟩,
  ⟨1529149,1594323,136,296833675331566626862550357,309485009821345068724781056,false,122⟩,
  ⟨171022,531441,137,11872636054110028275,36893488147419103232,false,95⟩,
  ⟨348169,531441,21,1584035622851907596174693,2417851639229258349412352,false,110⟩,
  ⟨525316,1594323,138,1555980578946393476114,4722366482869645213696,false,118⟩,
  ⟨1056757,1594323,139,3130102739902941880680,4722366482869645213696,false,118⟩,
  ⟨1588198,1594323,140,4704224900859490285245,4722366482869645213696,false,118⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover305_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.split (.leaf 3) (.split (.leaf 4) (.leaf 5) (.leaf 6)) (.leaf 7)) (.leaf 8) (.leaf 9)) (.split (.leaf 10) (.split (.leaf 11) (.split (.leaf 12) (.leaf 13) (.leaf 14)) (.split (.leaf 15) (.leaf 16) (.leaf 17))) (.leaf 18))) (.split (.leaf 19) (.split (.leaf 20) (.leaf 21) (.leaf 22)) (.split (.split (.split (.leaf 23) (.leaf 24) (.split (.leaf 25) (.leaf 26) (.split (.leaf 27) (.leaf 28) (.leaf 29)))) (.split (.split (.split (.leaf 30) (.leaf 31) (.leaf 32)) (.leaf 33) (.leaf 34)) (.leaf 35) (.split (.leaf 36) (.leaf 37) (.split (.leaf 38) (.leaf 39) (.leaf 40)))) (.leaf 41)) (.leaf 42) (.split (.leaf 43) (.split (.split (.leaf 44) (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.leaf 48)) (.leaf 49) (.leaf 50)) (.leaf 51)))) (.split (.split (.split (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55) (.split (.leaf 56) (.leaf 57) (.leaf 58))) (.split (.split (.leaf 59) (.leaf 60) (.leaf 61)) (.split (.split (.leaf 62) (.leaf 63) (.leaf 64)) (.leaf 65) (.leaf 66)) (.split (.leaf 67) (.leaf 68) (.split (.leaf 69) (.leaf 70) (.leaf 71)))) (.leaf 72)) (.split (.split (.split (.split (.leaf 73) (.split (.leaf 74) (.leaf 75) (.leaf 76)) (.split (.leaf 77) (.leaf 78) (.leaf 79))) (.split (.leaf 80) (.leaf 81) (.leaf 82)) (.leaf 83)) (.split (.split (.leaf 84) (.leaf 85) (.leaf 86)) (.split (.leaf 87) (.leaf 88) (.leaf 89)) (.leaf 90)) (.leaf 91)) (.split (.leaf 92) (.leaf 93) (.split (.leaf 94) (.leaf 95) (.leaf 96))) (.split (.leaf 97) (.leaf 98) (.split (.leaf 99) (.leaf 100) (.leaf 101)))) (.split (.split (.leaf 102) (.leaf 103) (.split (.leaf 104) (.leaf 105) (.leaf 106))) (.split (.split (.split (.leaf 107) (.leaf 108) (.leaf 109)) (.leaf 110) (.leaf 111)) (.split (.leaf 112) (.leaf 113) (.split (.leaf 114) (.leaf 115) (.leaf 116))) (.split (.split (.split (.leaf 117) (.leaf 118) (.leaf 119)) (.leaf 120) (.leaf 121)) (.leaf 122) (.split (.split (.leaf 123) (.leaf 124) (.leaf 125)) (.leaf 126) (.split (.leaf 127) (.leaf 128) (.leaf 129))))) (.split (.split (.leaf 130) (.leaf 131) (.split (.split (.leaf 132) (.leaf 133) (.leaf 134)) (.leaf 135) (.leaf 136))) (.leaf 137) (.leaf 138)))))
theorem sector305_2187 : Span 305 2187 := section_paid cover305_2187 paths (by decide +kernel)
private def cover436_6561 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.leaf 139) (.leaf 140) (.leaf 141)) (.leaf 142) (.split (.leaf 143) (.leaf 144) (.leaf 145))) (.split (.split (.split (.leaf 146) (.leaf 147) (.leaf 148)) (.leaf 149) (.split (.leaf 150) (.leaf 151) (.leaf 152))) (.leaf 153) (.leaf 154)) (.leaf 155)) (.split (.split (.leaf 156) (.leaf 157) (.leaf 158)) (.split (.leaf 159) (.leaf 160) (.leaf 161)) (.split (.leaf 162) (.split (.leaf 163) (.leaf 164) (.leaf 165)) (.leaf 166))) (.split (.leaf 167) (.leaf 168) (.leaf 169))) (.split (.leaf 170) (.leaf 171) (.split (.leaf 172) (.split (.split (.leaf 173) (.leaf 174) (.split (.leaf 175) (.leaf 176) (.leaf 177))) (.split (.leaf 178) (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.leaf 182)) (.split (.leaf 183) (.split (.leaf 184) (.leaf 185) (.leaf 186)) (.split (.leaf 187) (.leaf 188) (.leaf 189)))) (.split (.leaf 190) (.split (.split (.leaf 191) (.leaf 192) (.leaf 193)) (.leaf 194) (.split (.leaf 195) (.leaf 196) (.leaf 197))) (.split (.split (.leaf 198) (.leaf 199) (.leaf 200)) (.split (.leaf 201) (.leaf 202) (.leaf 203)) (.split (.leaf 204) (.leaf 205) (.leaf 206)))))) (.split (.split (.split (.split (.leaf 207) (.leaf 208) (.split (.leaf 209) (.leaf 210) (.leaf 211))) (.leaf 212) (.split (.split (.leaf 213) (.leaf 214) (.leaf 215)) (.leaf 216) (.split (.leaf 217) (.leaf 218) (.leaf 219)))) (.split (.leaf 220) (.split (.leaf 221) (.leaf 222) (.leaf 223)) (.split (.leaf 224) (.leaf 225) (.leaf 226))) (.split (.leaf 227) (.split (.leaf 228) (.leaf 229) (.leaf 230)) (.split (.leaf 231) (.leaf 232) (.leaf 233)))) (.split (.leaf 234) (.leaf 235) (.leaf 236)) (.split (.split (.split (.leaf 237) (.leaf 238) (.leaf 239)) (.split (.leaf 240) (.leaf 241) (.leaf 242)) (.leaf 243)) (.split (.leaf 244) (.split (.leaf 245) (.leaf 246) (.leaf 247)) (.split (.leaf 248) (.leaf 249) (.leaf 250))) (.split (.leaf 251) (.leaf 252) (.split (.leaf 253) (.leaf 254) (.leaf 255))))))
theorem sector436_6561 : Span 436 6561 := section_paid cover436_6561 paths (by decide +kernel)
#print axioms sector305_2187
end CollatzConjecture.Row314Shared32DirectPage0921
