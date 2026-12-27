import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13CarryCompact11
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C40
import Collatz.Community.Ledger.Row314Common34C42
import Collatz.Community.Ledger.Row314Common34C47
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C63
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C91
import Collatz.Community.Ledger.Row314Common34C95
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F24
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Exact30ComplementWallet027
import Collatz.Community.Ledger.Row314Exact30ComplementWallet033
import Collatz.Community.Ledger.Row314Exact30ComplementWallet065
import Collatz.Community.Ledger.Row314Exact30ComplementWallet080
import Collatz.Community.Ledger.Row314Exact30ComplementWallet098
import Collatz.Community.Ledger.Row314Exact30ComplementWallet107
import Collatz.Community.Ledger.Row314Exact30ComplementWallet115
import Collatz.Community.Ledger.Row314Exact30ComplementWallet124
import Collatz.Community.Ledger.Row314Exact30ComplementWallet175
import Collatz.Community.Ledger.Row314Exact30PositiveWallet019
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Carry022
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
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor024
import Collatz.Community.Ledger.Row314Shared54Floor025

namespace CollatzConjecture.Row314Shared32DirectPage0603
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p1 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p2 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p3 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p4 : Price := ⟨(101322818866,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet205 k⟩
private def p5 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p6 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p7 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p8 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p9 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p10 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def p11 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p12 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p13 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p14 : Price := ⟨(12497787154,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2930 k⟩
private def p15 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p16 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p17 : Price := ⟨(8756107570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet399 k⟩
private def p18 : Price := ⟨(11032602418,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet193 k⟩
private def p19 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p20 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p21 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p22 : Price := ⟨(1371974980402,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet142 k⟩
private def p23 : Price := ⟨(2608925561650,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet66 k⟩
private def p24 : Price := ⟨(135024399154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray805 k⟩
private def p25 : Price := ⟨(1297148626,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry114 k⟩
private def p26 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p27 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p28 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p29 : Price := ⟨(153684396946,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2102 k⟩
private def p30 : Price := ⟨(129307152178,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet352 k⟩
private def p31 : Price := ⟨(4972708882,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry92 k⟩
private def p32 : Price := ⟨(747782442802,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet620 k⟩
private def p33 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p34 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p35 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p36 : Price := ⟨(23225583250,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry551 k⟩
private def p37 : Price := ⟨(4057777810,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry218 k⟩
private def p38 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p39 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p40 : Price := ⟨(32889259666,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1291 k⟩
private def p41 : Price := ⟨(47384774290,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1292 k⟩
private def p42 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p43 : Price := ⟨(7577430418,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2027 k⟩
private def p44 : Price := ⟨(401573170,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet111 k⟩
private def p45 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p46 : Price := ⟨(100574447122,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1942 k⟩
private def p47 : Price := ⟨(11400715666,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1972 k⟩
private def p48 : Price := ⟨(832594387762,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet592 k⟩
private def p49 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p50 : Price := ⟨(72032599286578,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4204 k⟩
private def p51 : Price := ⟨(7930357138,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1306 k⟩
private def p52 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p53 : Price := ⟨(47681708338,48922361856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet222 k⟩
private def p54 : Price := ⟨(3109870162738,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray653 k⟩
private def p55 : Price := ⟨(8057672487730,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1573 k⟩
private def p56 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p57 : Price := ⟨(13881001618,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1505 k⟩
private def p58 : Price := ⟨(67278556306,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2093 k⟩
private def p59 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p60 : Price := ⟨(11022738706,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry420 k⟩
private def p61 : Price := ⟨(4057302034,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry20 k⟩
private def p62 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p63 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p64 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p65 : Price := ⟨(104015127250,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry31 k⟩
private def p66 : Price := ⟨(719350354,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry940 k⟩
private def p67 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p68 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p69 : Price := ⟨(79753013650,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry353 k⟩
private def p70 : Price := ⟨(12443497316146,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet781 k⟩
private def p71 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p72 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p73 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p74 : Price := ⟨(11885009554,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2357 k⟩
private def p75 : Price := ⟨(16716847762,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry3041 k⟩
private def p76 : Price := ⟨(9531049618,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry464 k⟩
private def p77 : Price := ⟨(4939778962,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry406 k⟩
private def p78 : Price := ⟨(75205404370,97844723712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry310 k⟩
private def p79 : Price := ⟨(9975588562,97844723712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry309 k⟩
private def p80 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p81 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p82 : Price := ⟨(6351709906,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry962 k⟩
private def p83 : Price := ⟨(311912146,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry963 k⟩
private def p84 : Price := ⟨(3471492754,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1550 k⟩
private def p85 : Price := ⟨(29342349010,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry789 k⟩
private def p86 : Price := ⟨(133272949395250,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2777 k⟩
private def p87 : Price := ⟨(54108112195378,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2976 k⟩
private def p88 : Price := ⟨(212437786595122,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2572 k⟩
private def p89 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p90 : Price := ⟨(64611458866,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet101 k⟩
private def p91 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p92 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p93 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p94 : Price := ⟨(4704077458,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry30 k⟩
private def p95 : Price := ⟨(1080198802,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry29 k⟩
private def p96 : Price := ⟨(5308057234,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry237 k⟩
private def p97 : Price := ⟨(410579619634,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet157 k⟩
private def p98 : Price := ⟨(3496117906,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry236 k⟩
private def p99 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p100 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p101 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p102 : Price := ⟨(46151141842,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry141 k⟩
private def p103 : Price := ⟨(226791576370,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet239 k⟩
private def p104 : Price := ⟨(72172753714,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet518 k⟩
private def p105 : Price := ⟨(149482165042,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet238 k⟩
private def p106 : Price := ⟨(217779065650,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet436 k⟩
private def p107 : Price := ⟨(63160242994,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2363 k⟩
private def p108 : Price := ⟨(140469654322,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet435 k⟩
private def p109 : Price := ⟨(22565029906,24461180928),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry26 k⟩
private def p110 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p111 : Price := ⟨(909930622733291314,1459166279268040704),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray465 k⟩
private def p112 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p113 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p114 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p115 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p116 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p117 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p118 : Price := ⟨(31882839058,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1370 k⟩
private def p119 : Price := ⟨(787572370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry98 k⟩
private def p120 : Price := ⟨(334587538,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry321 k⟩
private def p121 : Price := ⟨(12544425874,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry579 k⟩
private def p122 : Price := ⟨(7930263250,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry83 k⟩
private def p123 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p124 : Price := ⟨(3138391954,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry317 k⟩
private def p125 : Price := ⟨(32265045010,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry440 k⟩
private def p126 : Price := ⟨(26822706706,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry144 k⟩
private def p127 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p128 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p129 : Price := ⟨(1589599309058866,5066549580791808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet826 k⟩
private def p130 : Price := ⟨(3083585665330,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet825 k⟩
private def p131 : Price := ⟨(3791472274,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry106 k⟩
private def p132 : Price := ⟨(7415350930,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry255 k⟩
private def p133 : Price := ⟨(46150059538,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry901 k⟩
private def p134 : Price := ⟨(1852272658,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry361 k⟩
private def p135 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p136 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136]
private def entries : Array Entry := #[
  ⟨1173,4782969,0,19433667153321526116729689,79228162514264337593543950336,false,128⟩,
  ⟨1595496,4782969,1,3226174459461438076655844,9671406556917033397649408,false,126⟩,
  ⟨3189819,4782969,2,3302388042291429995113293536,4951760157141521099596496896,true,114⟩,
  ⟨532614,4782969,3,68926272151600895250515988,618970019642690137449562112,true,124⟩,
  ⟨2126937,4782969,4,8601550376015550241678224,19342813113834066795298816,false,119⟩,
  ⟨3721260,4782969,5,60196618989174290027111343,77371252455336267181195264,false,112⟩,
  ⟨1064055,1594323,6,206551078167849699117367794,309485009821345068724781056,false,120⟩,
  ⟨178320,1594323,7,540858775006808938250700,4835703278458516698824704,false,109⟩,
  ⟨709761,1594323,8,275553263081768256579277346,618970019642690137449562112,false,116⟩,
  ⟨1241202,4782969,3,627443493440970011800083,2417851639229258349412352,true,116⟩,
  ⟨2835525,4782969,9,22934304637611564719000553,38685626227668133590597632,false,111⟩,
  ⟨4429848,4782969,10,286636107041340873993598156,309485009821345068724781056,false,121⟩,
  ⟨355467,531441,11,50538709653748943453546,75557863725914323419136,false,103⟩,
  ⟨60222,531441,3,35070438174341745316405833,309485009821345068724781056,true,123⟩,
  ⟨237369,1594323,2,89994862053899805701818,604462909807314587353088,true,101⟩,
  ⟨768810,1594323,0,1165929994625352005944737,2417851639229258349412352,false,113⟩,
  ⟨1300251,4782969,12,336534279003324550670026856,1237940039285380274899124224,false,119⟩,
  ⟨2894574,4782969,3,23411904961409936738637549,38685626227668133590597632,true,120⟩,
  ⟨4488897,4782969,13,1161827638526911400602776338,1237940039285380274899124224,false,119⟩,
  ⟨414516,531441,14,230211046271551568793,295147905179352825856,true,97⟩,
  ⟨119271,531441,15,8478718443337955411409,37778931862957161709568,false,108⟩,
  ⟨296418,531441,16,2633961966373792830991,4722366482869645213696,true,97⟩,
  ⟨473565,531441,17,1052021031832585308889,1180591620717411303424,true,102⟩,
  ⟨20856,531441,9,759101414501243023364341,19342813113834066795298816,false,110⟩,
  ⟨198003,531441,18,7206705785779265288463937,19342813113834066795298816,false,115⟩,
  ⟨375150,1594323,19,4551436719019095851187845,19342813113834066795298816,false,118⟩,
  ⟨906591,1594323,11,87992328722376944930297560,154742504910672534362390528,false,114⟩,
  ⟨1438032,1594323,5,4361661365393785095346653,4835703278458516698824704,false,108⟩,
  ⟨79905,177147,0,8724908614781751335192628,19342813113834066795298816,false,116⟩,
  ⟨138954,177147,11,15172512986059773600292234,19342813113834066795298816,false,111⟩,
  ⟨40539,177147,13,276656606287275197403716,1208925819614629174706176,false,109⟩,
  ⟨99588,177147,12,679631879492151588972442,1208925819614629174706176,false,109⟩,
  ⟨158637,177147,20,4228934190222765548988,4722366482869645213696,false,101⟩,
  ⟨7734,19683,11,463899502501069158974,1180591620717411303424,false,97⟩,
  ⟨14295,59049,21,37461690187348104975300314,154742504910672534362390528,true,119⟩,
  ⟨33978,1594323,22,6290190319313634455,295147905179352825856,true,105⟩,
  ⟨565419,1594323,23,104672825379097909740,295147905179352825856,true,105⟩,
  ⟨1096860,1594323,24,203055460438882185026,295147905179352825856,true,105⟩,
  ⟨211125,14348907,15,34741690671918571452,2361183241434822606848,false,104⟩,
  ⟨4994094,14348907,25,52595377353612337519036,151115727451828646838272,false,105⟩,
  ⟨9777063,14348907,26,1647476584067550183442035,2417851639229258349412352,false,112⟩,
  ⟨1805448,4782969,26,14602832322462186154221638,38685626227668133590597632,false,116⟩,
  ⟨3399771,4782969,26,1718627566563639417776286,2417851639229258349412352,false,112⟩,
  ⟨742566,1594323,19,18018079482274469402266501,38685626227668133590597632,false,119⟩,
  ⟨1274007,4782969,15,5152214704138418988744136,19342813113834066795298816,false,117⟩,
  ⟨2868330,4782969,27,1484776841653304480492013678,2475880078570760549798248448,false,117⟩,
  ⟨4462653,4782969,3,18480561609415130643398139951,19807040628566084398385987584,true,129⟩,
  ⟨388272,531441,28,53908960269377363484,73786976294838206464,true,91⟩,
  ⟨93027,177147,11,9919638267750847064554,18889465931478580854784,false,101⟩,
  ⟨152076,177147,29,253376982993391260668,295147905179352825856,false,102⟩,
  ⟨53661,177147,30,45775833374933743885707,151115727451828646838272,false,113⟩,
  ⟨112710,177147,31,24036935631385823207949,37778931862957161709568,false,105⟩,
  ⟨171759,177147,32,146519651676152841777888,151115727451828646838272,false,113⟩,
  ⟨3360,4782969,33,108711984684515849346649,154742504910672534362390528,false,122⟩,
  ⟨1597683,4782969,13,206758187819634775880573760,618970019642690137449562112,false,118⟩,
  ⟨3192006,4782969,34,413081527700531488363761131,618970019642690137449562112,false,118⟩,
  ⟨534801,4782969,26,8651161820712954278139394,77371252455336267181195264,false,117⟩,
  ⟨2129124,4782969,11,2204261075572802773666424726,4951760157141521099596496896,false,119⟩,
  ⟨3723447,4782969,35,120463993581874264797872615,154742504910672534362390528,false,121⟩,
  ⟨1066242,1594323,20,103487805894501903789633632,154742504910672534362390528,false,116⟩,
  ⟨180507,4782969,36,11406085684111289228497,302231454903657293676544,false,107⟩,
  ⟨1774830,4782969,37,3588796927530572387861704,9671406556917033397649408,false,108⟩,
  ⟨3369153,4782969,38,109001585810713336326584376,154742504910672534362390528,false,119⟩,
  ⟨711948,1594323,39,4318786411313694898485440,9671406556917033397649408,false,109⟩,
  ⟨1243389,4782969,40,78568631218257354489951,302231454903657293676544,false,107⟩,
  ⟨2837712,4782969,41,179312449519476452382132,302231454903657293676544,false,107⟩,
  ⟨4432035,4782969,42,9176883783948551791388732068,9903520314283042199192993792,false,128⟩,
  ⟨357654,531441,43,12712411841138793809291,18889465931478580854784,false,106⟩,
  ⟨62409,531441,44,567875609965688604720364,4835703278458516698824704,true,109⟩,
  ⟨239556,1594323,45,726592234261731390331759,4835703278458516698824704,false,107⟩,
  ⟨770997,4782969,46,24359305490429551631319,151115727451828646838272,false,107⟩,
  ⟨2365320,4782969,47,597849717128312804619280,1208925819614629174706176,false,102⟩,
  ⟨3959643,4782969,48,125103123791648649523500,151115727451828646838272,false,114⟩,
  ⟨1302438,1594323,49,3950394419900742522881562,4835703278458516698824704,false,107⟩,
  ⟨416703,531441,50,3702810347270214587177,4722366482869645213696,false,115⟩,
  ⟨121458,531441,51,8431823533926827444,36893488147419103232,false,94⟩,
  ⟨298605,531441,52,679269266764590673271728,1208925819614629174706176,false,114⟩,
  ⟨475752,4782969,34,3847980586558105119432687,38685626227668133590597632,false,114⟩,
  ⟨2070075,4782969,12,16743189329114149649631898,38685626227668133590597632,false,114⟩,
  ⟨3664398,4782969,13,29638398071670194179831108,38685626227668133590597632,false,114⟩,
  ⟨1007193,1594323,53,381861726597349373257769,604462909807314587353088,true,105⟩,
  ⟨1538634,1594323,2,9333589811196601104674122,9671406556917033397649408,true,105⟩,
  ⟨23043,59049,11,58971197001630822185415,151115727451828646838272,false,104⟩,
  ⟨42726,531441,54,379663563028612399762,4722366482869645213696,false,111⟩,
  ⟨219873,531441,55,1953785723985160804327,4722366482869645213696,false,111⟩,
  ⟨397020,531441,56,57801242786884963678500633,77371252455336267181195264,false,125⟩,
  ⟨101775,177147,11,22225820467547222866755338,38685626227668133590597632,false,112⟩,
  ⟨160824,4782969,57,5081167420443181047013,151115727451828646838272,false,108⟩,
  ⟨1755147,4782969,58,27726538285526364996551,75557863725914323419136,false,109⟩,
  ⟨3349470,4782969,59,6614061607603892433698,9444732965739290427392,true,93⟩,
  ⟨692265,1594323,60,262461645647756368348519,604462909807314587353088,false,105⟩,
  ⟨1223706,1594323,11,1855797129000778256531474,2417851639229258349412352,false,108⟩,
  ⟨337971,531441,61,46925007780565516781,73786976294838206464,false,95⟩,
  ⟨515118,1594323,11,3124785601817764849393046,9671406556917033397649408,false,110⟩,
  ⟨1046559,1594323,62,396786736716048498871426,604462909807314587353088,false,104⟩,
  ⟨1578000,1594323,63,598274373318486694655789,604462909807314587353088,false,104⟩,
  ⟨9921,177147,64,67706464625487438812531,1208925819614629174706176,false,112⟩,
  ⟨68970,177147,65,114912533649991169526,295147905179352825856,false,102⟩,
  ⟨128019,531441,5,582438007356826814633301,2417851639229258349412352,false,107⟩,
  ⟨305166,531441,11,347097138441644899442692,604462909807314587353088,false,106⟩,
  ⟨482313,531441,5,2142909277515949590730,2361183241434822606848,true,97⟩,
  ⟨29604,531441,66,32882740184534435113,590295810358705651712,false,98⟩,
  ⟨206751,531441,67,235159562551401457340266,604462909807314587353088,false,106⟩,
  ⟨383898,531441,68,1746588796615358612498525,2417851639229258349412352,false,109⟩,
  ⟨88653,531441,69,6302154467694332926084,37778931862957161709568,false,108⟩,
  ⟨265800,531441,70,9447565877673360081303,18889465931478580854784,false,113⟩,
  ⟨442947,1594323,71,5373970610005180996118244,19342813113834066795298816,false,117⟩,
  ⟨974388,1594323,42,11821574981283203261217850,19342813113834066795298816,false,119⟩,
  ⟨1505829,1594323,72,4676909914255673734737262550,4951760157141521099596496896,true,117⟩,
  ⟨147702,531441,59,1343976136138043136630512,4835703278458516698824704,false,102⟩,
  ⟨324849,531441,73,189176142653283116985946743,309485009821345068724781056,false,115⟩,
  ⟨501996,1594323,0,6090371095702739025573732,19342813113834066795298816,false,116⟩,
  ⟨1033437,1594323,74,48976466667893598791692,75557863725914323419136,false,105⟩,
  ⟨1564878,1594323,75,74162421243198373264737,75557863725914323419136,false,105⟩,
  ⟨49287,59049,76,31533435633944221861719,37778931862957161709568,false,100⟩,
  ⟨16482,1594323,77,6248971943421378647416,604462909807314587353088,false,106⟩,
  ⟨547923,4782969,78,34622768090976595738629,302231454903657293676544,true,105⟩,
  ⟨2142246,4782969,79,135366586392195693630811,302231454903657293676544,true,105⟩,
  ⟨3736569,4782969,3,3868432870496907944312709523,4951760157141521099596496896,true,127⟩,
  ⟨1079364,1594323,80,13095175844745528646916538,19342813113834066795298816,false,110⟩,
  ⟨193629,531441,81,27529319054087791465826,75557863725914323419136,false,101⟩,
  ⟨370776,531441,82,210861094517570263755486,302231454903657293676544,true,105⟩,
  ⟨75531,531441,83,42954730682205100601851,302231454903657293676544,true,105⟩,
  ⟨252678,1594323,84,11974879081952016541169,75557863725914323419136,false,101⟩,
  ⟨784119,1594323,85,37160833657256791014214,75557863725914323419136,false,108⟩,
  ⟨1315560,4782969,86,10391131372093594247876,37778931862957161709568,false,118⟩,
  ⟨2909883,4782969,87,22984108659745981484399,37778931862957161709568,false,118⟩,
  ⟨4504206,4782969,88,35577085947398368720921,37778931862957161709568,false,118⟩,
  ⟨429825,531441,89,15277647955290206024137,18889465931478580854784,false,108⟩,
  ⟨134580,177147,90,918432041391337598790933,1208925819614629174706176,true,113⟩,
  ⟨36165,531441,91,1285450969009775761335,18889465931478580854784,true,106⟩,
  ⟨213312,1594323,2,5175937442362688429804698,38685626227668133590597632,true,107⟩,
  ⟨744753,1594323,92,2258893273114841620000486,4835703278458516698824704,false,117⟩,
  ⟨1276194,4782969,11,660615571786128586457665102,2475880078570760549798248448,false,118⟩,
  ⟨2870517,4782969,59,2834146368617468712596,4722366482869645213696,true,92⟩,
  ⟨4464840,4782969,27,9244809163333209145292665018,9903520314283042199192993792,false,119⟩,
  ⟨390459,531441,11,7105755267411027454903326,9671406556917033397649408,false,110⟩,
  ⟨95214,1594323,72,1155167749786228155991346,19342813113834066795298816,true,109⟩,
  ⟨626655,4782969,26,40548117979009335579151724,309485009821345068724781056,false,119⟩,
  ⟨2220978,4782969,8,4598713213422646138263850164,9903520314283042199192993792,false,120⟩,
  ⟨3815301,4782969,27,1974971662879248384498712758,2475880078570760549798248448,false,117⟩,
  ⟨1158096,4782969,64,38366894741755965948424336890,158456325028528675187087900672,false,129⟩,
  ⟨2752419,4782969,11,1424776089863523817876879770,2475880078570760549798248448,false,118⟩,
  ⟨4346742,4782969,0,2250069449387110667809629252,2475880078570760549798248448,false,123⟩,
  ⟨272361,1594323,11,3226923053592677973005,18889465931478580854784,false,101⟩,
  ⟨803802,1594323,3,312063154501021584302638921,618970019642690137449562112,true,124⟩,
  ⟨1335243,1594323,8,4049894487358736693639162,4835703278458516698824704,false,109⟩,
  ⟨449508,531441,16,2144431242204247359248562886243,2535301200456458802993406410752,true,126⟩,
  ⟨154263,531441,34,44917637651610868450724097,154742504910672534362390528,false,116⟩,
  ⟨331410,531441,12,96498472621835046571520940,154742504910672534362390528,false,116⟩,
  ⟨508557,531441,93,18076087352546292076698,18889465931478580854784,false,109⟩,
  ⟨55848,1594323,15,84695928248482017044286,2417851639229258349412352,false,114⟩,
  ⟨587289,1594323,94,6958175583267459376419,18889465931478580854784,false,100⟩,
  ⟨1118730,1594323,95,13254664227093652994681,18889465931478580854784,false,100⟩,
  ⟨232995,1594323,96,2760516487383330297578,18889465931478580854784,false,100⟩,
  ⟨764436,1594323,97,72456041049676191326722,151115727451828646838272,false,114⟩,
  ⟨1295877,1594323,98,15353493775035717534101,18889465931478580854784,false,100⟩,
  ⟨410142,531441,99,466497219391237904351941,604462909807314587353088,false,113⟩,
  ⟨114897,1594323,100,348491977921353541452462,4835703278458516698824704,false,104⟩,
  ⟨646338,1594323,33,15683144565926872861818847,38685626227668133590597632,false,120⟩,
  ⟨1177779,1594323,11,114313413233931669568072460,154742504910672534362390528,true,114⟩,
  ⟨292044,531441,101,42518032425337059050116676,77371252455336267181195264,false,104⟩,
  ⟨469191,531441,7,66707470615672996201674,75557863725914323419136,false,103⟩,
  ⟨173946,177147,102,579629991956993095623,590295810358705651712,false,103⟩,
  ⟨5547,6561,3,130831871805236232294515455,154742504910672534362390528,true,122⟩,
  ⟨1166,19683,103,1092954693498662245,18446744073709551616,false,97⟩,
  ⟨7727,19683,104,7241869384735179451,18446744073709551616,false,97⟩,
  ⟨14288,19683,105,13390784075971696656,18446744073709551616,false,97⟩,
  ⟨3353,59049,8,1124777819403170936014726370,19807040628566084398385987584,false,121⟩,
  ⟨23036,531441,106,3275182383046411190234,75557863725914323419136,false,109⟩,
  ⟨200183,531441,107,28461136958351185663280,75557863725914323419136,false,109⟩,
  ⟨377330,531441,108,53647091533655960136325,75557863725914323419136,false,109⟩,
  ⟨82085,1594323,5,1945083429135778224652,37778931862957161709568,true,101⟩,
  ⟨613526,1594323,11,238191586783857302915898034,618970019642690137449562112,false,116⟩,
  ⟨1144967,1594323,109,13247577150605738621,18446744073709551616,false,89⟩,
  ⟨259232,531441,110,8998157995634629839,18446744073709551616,false,88⟩,
  ⟨436379,1594323,111,10098048457914098029,36893488147419103232,false,119⟩,
  ⟨967820,4782969,11,3913963333726962964284949,19342813113834066795298816,true,111⟩,
  ⟨2562143,4782969,73,339527850557603355996473685555,633825300114114700748351602688,false,126⟩,
  ⟨4156466,4782969,16,2151574025764224959293969891,2475880078570760549798248448,true,116⟩,
  ⟨1499261,1594323,112,142105424784835243421518,151115727451828646838272,false,103⟩,
  ⟨141134,531441,3,321053100265326840089491,1208925819614629174706176,true,115⟩,
  ⟨318281,4782969,3,80447597052244803517587,1208925819614629174706176,true,115⟩,
  ⟨1912604,4782969,11,120855717564280298771578,302231454903657293676544,false,105⟩,
  ⟨3506927,4782969,113,3545592573847990346620157,4835703278458516698824704,false,108⟩,
  ⟨849722,1594323,38,644318064361610802121464,1208925819614629174706176,false,112⟩,
  ⟨1381163,4782969,0,349097779188829064563404,1208925819614629174706176,false,112⟩,
  ⟨2975486,4782969,7,23502282887303295504128,37778931862957161709568,false,102⟩,
  ⟨4569809,4782969,114,1155048325598581847700847,1208925819614629174706176,false,113⟩,
  ⟨495428,4782969,3,2003562038533474885736851,19342813113834066795298816,true,119⟩,
  ⟨2089751,4782969,3,69231955229175784659652958207,158456325028528675187087900672,true,132⟩,
  ⟨3684074,4782969,11,119190166248716155327487986,154742504910672534362390528,false,114⟩,
  ⟨1026869,4782969,38,16611053982504595896413300,77371252455336267181195264,false,118⟩,
  ⟨2621192,4782969,115,1325045983363021404900384,2417851639229258349412352,false,116⟩,
  ⟨4215515,4782969,72,2182140446487320768550738390,2475880078570760549798248448,true,116⟩,
  ⟨1558310,4782969,21,393872809544926441404366,1208925819614629174706176,true,112⟩,
  ⟨3152633,4782969,16,50998277295987381310277859,77371252455336267181195264,true,111⟩,
  ⟨4746956,4782969,8,2457238232995183051861659743,2475880078570760549798248448,true,118⟩,
  ⟨42719,177147,116,4448453452369993097,18446744073709551616,false,89⟩,
  ⟨101768,177147,117,10597368143606510303,18446744073709551616,false,89⟩,
  ⟨160817,177147,118,2143524202859907521077,2361183241434822606848,false,104⟩,
  ⟨9914,59049,89,25372010127762368793497,151115727451828646838272,false,111⟩,
  ⟨29597,59049,38,9695221667631605470667360,19342813113834066795298816,true,116⟩,
  ⟨49280,177147,119,656853273067611805654,2361183241434822606848,false,95⟩,
  ⟨108329,177147,120,1443914353545886007937,2361183241434822606848,false,95⟩,
  ⟨167378,531441,13,726228982429739651,2305843009213693952,false,90⟩,
  ⟨344525,531441,34,1494843318834304302,2305843009213693952,false,90⟩,
  ⟨521672,531441,12,2263457655238868953,2305843009213693952,false,90⟩,
  ⟨16475,177147,93,439194234492696719883,4722366482869645213696,true,107⟩,
  ⟨75524,531441,99,2748847985253369343248121,19342813113834066795298816,false,118⟩,
  ⟨252671,531441,121,2245227626106296779381,4722366482869645213696,false,98⟩,
  ⟨429818,531441,122,3819349787062845183947,4722366482869645213696,false,105⟩,
  ⟨134573,531441,123,153064045073313857237959,604462909807314587353088,false,113⟩,
  ⟨311720,531441,124,22159480104734503313895,37778931862957161709568,false,106⟩,
  ⟨488867,531441,125,17376228696193445275208,18889465931478580854784,false,106⟩,
  ⟨36158,59049,126,11295722126697806891,18446744073709551616,false,95⟩,
  ⟨55841,531441,56,8129789998223245255170644,77371252455336267181195264,false,125⟩,
  ⟨232988,531441,127,258790645472223925137,590295810358705651712,true,95⟩,
  ⟨410135,531441,128,455555915591792475707,590295810358705651712,true,95⟩,
  ⟨114890,531441,129,127613798725844891423,590295810358705651712,false,118⟩,
  ⟨292037,531441,130,10136845901419170062,18446744073709551616,false,104⟩,
  ⟨469184,1594323,131,22235491795839231682758,75557863725914323419136,false,103⟩,
  ⟨1000625,1594323,132,47421446371144006155803,75557863725914323419136,false,103⟩,
  ⟨1532066,1594323,101,297399914276654205455765266,309485009821345068724781056,true,106⟩,
  ⟨173939,177147,133,18112708321784475776,18446744073709551616,false,95⟩,
  ⟨5540,19683,134,1298057788580751762,4611686018427387904,false,91⟩,
  ⟨12101,59049,73,30968888922274540898611,151115727451828646838272,false,104⟩,
  ⟨31784,177147,0,6941081435552775666748916,38685626227668133590597632,false,117⟩,
  ⟨90833,531441,2,51657005672158385929552,302231454903657293676544,true,100⟩,
  ⟨267980,531441,16,4762525749168046369428,9444732965739290427392,true,98⟩,
  ⟨445127,531441,0,247211564721285724329,295147905179352825856,false,100⟩,
  ⟨149882,531441,3,698271976974183780845641107,2475880078570760549798248448,true,126⟩,
  ⟨327029,1594323,11,495952257974534710539895,2417851639229258349412352,false,108⟩,
  ⟨858470,4782969,12,27773926493531466531783318,154742504910672534362390528,false,116⟩,
  ⟨2452793,4782969,13,79354761463755644652580160,154742504910672534362390528,false,116⟩,
  ⟨4047116,4782969,34,130935596433979822773377003,154742504910672534362390528,false,116⟩,
  ⟨1389911,1594323,3,1079220915606548621729169311,1237940039285380274899124224,true,125⟩,
  ⟨504176,531441,19,8960184845052175448269,9444732965739290427392,false,107⟩,
  ⟨51467,531441,135,58538980988219395018135,604462909807314587353088,false,111⟩,
  ⟨228614,1594323,72,177511504275222248654504074,1237940039285380274899124224,true,115⟩,
  ⟨760055,4782969,7,6147481083718913266884092,38685626227668133590597632,false,112⟩,
  ⟨2354378,4782969,26,311995430113688908547414093400,633825300114114700748351602688,false,130⟩,
  ⟨3948701,4782969,11,998059330275968822727578,1208925819614629174706176,false,107⟩,
  ⟨1291496,1594323,0,7834412998428196082712926,9671406556917033397649408,false,115⟩,
  ⟨405761,1594323,11,1230704677848255430898290,4835703278458516698824704,false,109⟩,
  ⟨937202,4782969,8,1895070513778507331448797,9671406556917033397649408,false,110⟩,
  ⟨2531525,4782969,136,327607852762721181695910420,618970019642690137449562112,false,121⟩,
  ⟨4125848,4782969,8,266965596321808947089548792,309485009821345068724781056,false,115⟩,
  ⟨1468643,4782969,64,6081886704281281281294382956,19807040628566084398385987584,false,126⟩,
  ⟨3062966,4782969,11,50736934321879904323025250270,79228162514264337593543950336,false,123⟩,
  ⟨4657289,4782969,20,150676409817645866251706722,154742504910672534362390528,false,116⟩,
  ⟨110516,177147,5,12067346546147084186839557,19342813113834066795298816,false,110⟩,
  ⟨169565,531441,13,3013501125882992586578,9444732965739290427392,false,102⟩,
  ⟨346712,531441,34,6161745447796089395709,9444732965739290427392,false,102⟩,
  ⟨523859,531441,12,9309989769709186204840,9444732965739290427392,false,102⟩,
  ⟨18662,19683,11,9169828858715722985084402,9671406556917033397649408,false,110⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1173_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.leaf 6)) (.split (.leaf 7) (.leaf 8) (.split (.leaf 9) (.leaf 10) (.leaf 11))) (.leaf 12)) (.split (.leaf 13) (.split (.leaf 14) (.leaf 15) (.split (.leaf 16) (.leaf 17) (.leaf 18))) (.leaf 19)) (.split (.leaf 20) (.leaf 21) (.leaf 22))) (.split (.split (.leaf 23) (.leaf 24) (.split (.leaf 25) (.leaf 26) (.leaf 27))) (.leaf 28) (.leaf 29)) (.split (.leaf 30) (.leaf 31) (.leaf 32))) (.leaf 33) (.split (.leaf 34) (.split (.split (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.split (.split (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.leaf 41) (.leaf 42)) (.leaf 43) (.split (.leaf 44) (.leaf 45) (.leaf 46))) (.leaf 47)) (.leaf 48) (.leaf 49)) (.split (.leaf 50) (.leaf 51) (.leaf 52)))) (.split (.split (.split (.split (.split (.split (.leaf 53) (.leaf 54) (.leaf 55)) (.split (.leaf 56) (.leaf 57) (.leaf 58)) (.leaf 59)) (.split (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.leaf 63) (.split (.leaf 64) (.leaf 65) (.leaf 66))) (.leaf 67)) (.split (.leaf 68) (.split (.leaf 69) (.split (.leaf 70) (.leaf 71) (.leaf 72)) (.leaf 73)) (.leaf 74)) (.split (.leaf 75) (.leaf 76) (.split (.split (.leaf 77) (.leaf 78) (.leaf 79)) (.leaf 80) (.leaf 81)))) (.leaf 82) (.split (.split (.leaf 83) (.leaf 84) (.leaf 85)) (.leaf 86) (.split (.split (.split (.leaf 87) (.leaf 88) (.leaf 89)) (.leaf 90) (.leaf 91)) (.leaf 92) (.split (.leaf 93) (.leaf 94) (.leaf 95))))) (.split (.split (.leaf 96) (.leaf 97) (.split (.leaf 98) (.leaf 99) (.leaf 100))) (.split (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.split (.leaf 104) (.leaf 105) (.split (.leaf 106) (.leaf 107) (.leaf 108))) (.split (.leaf 109) (.leaf 110) (.split (.leaf 111) (.leaf 112) (.leaf 113)))) (.leaf 114)) (.split (.split (.split (.split (.leaf 115) (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.leaf 119)) (.leaf 120) (.leaf 121)) (.split (.leaf 122) (.split (.leaf 123) (.leaf 124) (.split (.leaf 125) (.leaf 126) (.leaf 127))) (.leaf 128)) (.leaf 129)) (.split (.split (.leaf 130) (.split (.leaf 131) (.leaf 132) (.split (.leaf 133) (.leaf 134) (.leaf 135))) (.leaf 136)) (.split (.split (.leaf 137) (.split (.leaf 138) (.leaf 139) (.leaf 140)) (.split (.leaf 141) (.leaf 142) (.leaf 143))) (.split (.leaf 144) (.leaf 145) (.leaf 146)) (.leaf 147)) (.split (.leaf 148) (.leaf 149) (.leaf 150))) (.split (.split (.split (.leaf 151) (.leaf 152) (.leaf 153)) (.split (.leaf 154) (.leaf 155) (.leaf 156)) (.leaf 157)) (.split (.split (.leaf 158) (.leaf 159) (.leaf 160)) (.leaf 161) (.leaf 162)) (.leaf 163)))) (.leaf 164))
theorem sector1173_2187 : Span 1173 2187 := section_paid cover1173_2187 paths (by decide +kernel)
private def cover1166_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 165) (.leaf 166) (.leaf 167)) (.split (.split (.leaf 168) (.split (.split (.leaf 169) (.leaf 170) (.leaf 171)) (.split (.split (.leaf 172) (.leaf 173) (.leaf 174)) (.leaf 175) (.split (.leaf 176) (.split (.leaf 177) (.leaf 178) (.leaf 179)) (.leaf 180))) (.split (.leaf 181) (.split (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.leaf 185) (.split (.leaf 186) (.leaf 187) (.leaf 188))) (.split (.split (.leaf 189) (.leaf 190) (.leaf 191)) (.split (.leaf 192) (.leaf 193) (.leaf 194)) (.split (.leaf 195) (.leaf 196) (.leaf 197))))) (.split (.leaf 198) (.leaf 199) (.leaf 200))) (.split (.leaf 201) (.leaf 202) (.split (.leaf 203) (.leaf 204) (.split (.leaf 205) (.leaf 206) (.leaf 207)))) (.split (.split (.leaf 208) (.split (.leaf 209) (.leaf 210) (.leaf 211)) (.split (.leaf 212) (.leaf 213) (.leaf 214))) (.leaf 215) (.split (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.split (.leaf 219) (.leaf 220) (.split (.leaf 221) (.leaf 222) (.leaf 223))) (.leaf 224)))) (.split (.leaf 225) (.split (.leaf 226) (.split (.leaf 227) (.split (.leaf 228) (.leaf 229) (.leaf 230)) (.split (.leaf 231) (.split (.leaf 232) (.split (.leaf 233) (.leaf 234) (.leaf 235)) (.leaf 236)) (.leaf 237))) (.split (.split (.leaf 238) (.split (.leaf 239) (.split (.leaf 240) (.leaf 241) (.leaf 242)) (.leaf 243)) (.split (.leaf 244) (.split (.leaf 245) (.leaf 246) (.leaf 247)) (.split (.leaf 248) (.leaf 249) (.leaf 250)))) (.leaf 251) (.split (.leaf 252) (.leaf 253) (.leaf 254)))) (.leaf 255)))
theorem sector1166_2187 : Span 1166 2187 := section_paid cover1166_2187 paths (by decide +kernel)
#print axioms sector1173_2187
end CollatzConjecture.Row314Shared32DirectPage0603
