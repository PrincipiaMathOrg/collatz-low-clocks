import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry0
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C45
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C57
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C72
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F27
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet095
import Collatz.Community.Ledger.Row314Exact30ComplementWallet114
import Collatz.Community.Ledger.Row314Exact30ComplementWallet170
import Collatz.Community.Ledger.Row314Exact30ComplementWallet171
import Collatz.Community.Ledger.Row314Exact30PositiveWallet017
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry020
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
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor025

namespace CollatzConjecture.Row314Shared32DirectPage0930
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(5675886226,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry283 k⟩
private def p1 : Price := ⟨(9299764882,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry351 k⟩
private def p2 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p3 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p4 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p5 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p6 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p7 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p8 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p9 : Price := ⟨(1430746619698,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet76 k⟩
private def p10 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p11 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p12 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def p13 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p14 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p15 : Price := ⟨(2052007570,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry177 k⟩
private def p16 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p17 : Price := ⟨(3259967122,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry123 k⟩
private def p18 : Price := ⟨(135013846834,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet98 k⟩
private def p19 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p20 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p21 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p22 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p23 : Price := ⟨(148789896850,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry490 k⟩
private def p24 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p25 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p26 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p27 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p28 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p29 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p30 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p31 : Price := ⟨(4057777810,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry218 k⟩
private def p32 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p33 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p34 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p35 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p36 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p37 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p38 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p39 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p40 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p41 : Price := ⟨(12833732242,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1040 k⟩
private def p42 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p43 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p44 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p45 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p46 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p47 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p48 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p49 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p50 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p51 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p52 : Price := ⟨(42692626,75497472),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry489 k⟩
private def p53 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p54 : Price := ⟨(90143143570,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1860 k⟩
private def p55 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p56 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p57 : Price := ⟨(25571048338,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry49 k⟩
private def p58 : Price := ⟨(38934660754,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1844 k⟩
private def p59 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p60 : Price := ⟨(24439146130,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry399 k⟩
private def p61 : Price := ⟨(9943631506,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry261 k⟩
private def p62 : Price := ⟨(5111793298,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1053 k⟩
private def p63 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p64 : Price := ⟨(541241106554674,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet191 k⟩
private def p65 : Price := ⟨(201709227826,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet879 k⟩
private def p66 : Price := ⟨(47090405170,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2303 k⟩
private def p67 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p68 : Price := ⟨(9757149490,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet333 k⟩
private def p69 : Price := ⟨(16312121650,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet333 k⟩
private def p70 : Price := ⟨(14775469714,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry873 k⟩
private def p71 : Price := ⟨(43766498962,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry400 k⟩
private def p72 : Price := ⟨(2430748306,2293235712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry534 k⟩
private def p73 : Price := ⟨(144859239502642,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet181 k⟩
private def p74 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p75 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p76 : Price := ⟨(2703173266,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry468 k⟩
private def p77 : Price := ⟨(4515112594,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry467 k⟩
private def p78 : Price := ⟨(86291555986,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2329 k⟩
private def p79 : Price := ⟨(144273614482,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2328 k⟩
private def p80 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p81 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p82 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p83 : Price := ⟨(101986291090,146767085568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry0.carry104 k⟩
private def p84 : Price := ⟨(432277138,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry279 k⟩
private def p85 : Price := ⟨(885261970,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry309 k⟩
private def p86 : Price := ⟨(83484000658,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry472 k⟩
private def p87 : Price := ⟨(658769554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry52 k⟩
private def p88 : Price := ⟨(12650494258,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet224 k⟩
private def p89 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p90 : Price := ⟨(280265881632562,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2740 k⟩
private def p91 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p92 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p93 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p94 : Price := ⟨(143451364114,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2327 k⟩
private def p95 : Price := ⟨(4447673989426,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4112 k⟩
private def p96 : Price := ⟨(1715734162,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry304 k⟩
private def p97 : Price := ⟨(1974445986610,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet506 k⟩
private def p98 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p99 : Price := ⟨(485159042098,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet248 k⟩
private def p100 : Price := ⟨(16215226573971250,30399297484750848),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray410 k⟩
private def p101 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p102 : Price := ⟨(211915262098,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry164 k⟩
private def p103 : Price := ⟨(9552578194,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2256 k⟩
private def p104 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p105 : Price := ⟨(24048092818,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2255 k⟩
private def p106 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p107 : Price := ⟨(3220664338,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry599 k⟩
private def p108 : Price := ⟨(3298453138,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1447 k⟩
private def p109 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p110 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p111 : Price := ⟨(3168231395122,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet49 k⟩
private def p112 : Price := ⟨(694330232626,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet109 k⟩
private def p113 : Price := ⟨(1931280813874,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet110 k⟩
private def p114 : Price := ⟨(20148913810,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry635 k⟩
private def p115 : Price := ⟨(56287104274,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry418 k⟩
private def p116 : Price := ⟨(5372607538,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet623 k⟩
private def p117 : Price := ⟨(51554707858,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry136 k⟩
private def p118 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p119 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p120 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p121 : Price := ⟨(9660442258,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1423 k⟩
private def p122 : Price := ⟨(380372626,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry643 k⟩
private def p123 : Price := ⟨(14915418418,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet314 k⟩
private def p124 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p125 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p126 : Price := ⟨(24569605522,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry566 k⟩
private def p127 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p128 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p129 : Price := ⟨(18108213778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry313 k⟩
private def p130 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p131 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p132 : Price := ⟨(29206162,191102976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry230 k⟩
private def p133 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p134 : Price := ⟨(6883845778,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry217 k⟩
private def p135 : Price := ⟨(3474352018,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4085 k⟩
private def p136 : Price := ⟨(3640158802,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1910 k⟩
private def p137 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p138 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p139 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p140 : Price := ⟨(36541304722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 k⟩
private def p141 : Price := ⟨(1011609298,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141]
private def entries : Array Entry := #[
  ⟨1684,177147,0,718356475429136116921,75557863725914323419136,false,103⟩,
  ⟨60733,531441,1,8634770350244636863322,75557863725914323419136,false,103⟩,
  ⟨237880,4782969,2,1008742413071158031401046076387,20282409603651670423947251286016,true,129⟩,
  ⟨1832203,4782969,3,248625459657228208193603794405458,649037107316853453566312041152512,true,136⟩,
  ⟨3426526,4782969,4,886862110321387022747754177,1237940039285380274899124224,false,122⟩,
  ⟨769321,4782969,5,379786766150915745678,2361183241434822606848,false,100⟩,
  ⟨2363644,4782969,6,2447057295254098957747349769,4951760157141521099596496896,false,124⟩,
  ⟨3957967,4782969,3,4097644014301272657612848735,4951760157141521099596496896,false,119⟩,
  ⟨1300762,1594323,7,123290968251585372116422,151115727451828646838272,true,102⟩,
  ⟨415027,4782969,8,13112595444634263513202,151115727451828646838272,false,109⟩,
  ⟨2009350,4782969,9,130016265411059327916633140,309485009821345068724781056,false,128⟩,
  ⟨3603673,4782969,10,113856413745853361405384,151115727451828646838272,true,107⟩,
  ⟨946468,1594323,2,367450912704562542533424099,618970019642690137449562112,true,114⟩,
  ⟨1477909,4782969,11,23907260524394135625692083,77371252455336267181195264,true,121⟩,
  ⟨3072232,4782969,11,12722605570433593519639184591,19807040628566084398385987584,true,129⟩,
  ⟨4666555,14348907,12,402603175971297673314607930,1237940039285380274899124224,false,123⟩,
  ⟨9449524,14348907,13,6369139497914774205320172,9671406556917033397649408,false,118⟩,
  ⟨14232493,14348907,14,1227896535494884523247357412,1237940039285380274899124224,false,125⟩,
  ⟨119782,177147,15,51090265626038685063012,75557863725914323419136,false,103⟩,
  ⟨21367,59049,16,54682048003184365647613,151115727451828646838272,false,111⟩,
  ⟨41050,531441,17,182385342280892212836,2361183241434822606848,false,98⟩,
  ⟨218197,1594323,18,41363047371057767045073,302231454903657293676544,false,116⟩,
  ⟨749638,4782969,19,378951641792738306499352,2417851639229258349412352,false,115⟩,
  ⟨2343961,4782969,20,9479217505619928717094426,19342813113834066795298816,false,116⟩,
  ⟨3938284,4782969,11,31853643753795901964387773,38685626227668133590597632,true,120⟩,
  ⟨1281079,1594323,21,948635484271468604802,1180591620717411303424,false,97⟩,
  ⟨395344,1594323,3,153485967642891877736040394,618970019642690137449562112,false,116⟩,
  ⟨926785,1594323,6,359809307523788590219227764,618970019642690137449562112,false,121⟩,
  ⟨1458226,1594323,22,4422911307849103927362651,4835703278458516698824704,false,109⟩,
  ⟨100099,531441,23,889478071547300560526,4722366482869645213696,false,102⟩,
  ⟨277246,531441,0,1231800116251924482546,2361183241434822606848,false,98⟩,
  ⟨454393,531441,15,2018861196730198684829,2361183241434822606848,false,98⟩,
  ⟨159148,1594323,24,15084644891016711417416,151115727451828646838272,false,102⟩,
  ⟨690589,1594323,25,65456554041626260363507,151115727451828646838272,false,102⟩,
  ⟨1222030,4782969,11,19768057718141578122170815,77371252455336267181195264,true,121⟩,
  ⟨2816353,4782969,26,22779237601626833591284921,38685626227668133590597632,true,118⟩,
  ⟨4410676,4782969,27,71348892688365756242968252,77371252455336267181195264,false,117⟩,
  ⟨336295,1594323,28,31875281274553227732780,151115727451828646838272,false,102⟩,
  ⟨867736,1594323,29,82247190425162776678871,151115727451828646838272,false,102⟩,
  ⟨1399177,1594323,30,33154774893943081406240,37778931862957161709568,false,110⟩,
  ⟨513442,531441,31,291995505948538464288861,302231454903657293676544,false,103⟩,
  ⟨8245,59049,32,337612403777781328270257,2417851639229258349412352,true,110⟩,
  ⟨27928,59049,33,1143562950187534111407708,2417851639229258349412352,true,110⟩,
  ⟨47611,59049,34,1949513496597286894545159,2417851639229258349412352,true,110⟩,
  ⟨14806,1594323,35,44908339697360414023408,4835703278458516698824704,false,109⟩,
  ⟨546247,4782969,16,282762143149545127304244878,2475880078570760549798248448,false,125⟩,
  ⟨2140570,4782969,36,1082085451829230446520502,2417851639229258349412352,false,110⟩,
  ⟨3734893,4782969,11,3866697724393437654339489839,4951760157141521099596496896,true,127⟩,
  ⟨1077688,1594323,4,12768400489595201353801,18889465931478580854784,false,106⟩,
  ⟨191953,531441,6,6986504447646347233380559,19342813113834066795298816,false,116⟩,
  ⟨369100,531441,37,819952930842551849272,1180591620717411303424,false,104⟩,
  ⟨73855,1594323,27,1792067688973999371097957,38685626227668133590597632,false,116⟩,
  ⟨605296,1594323,6,114744347121328467978886,302231454903657293676544,false,110⟩,
  ⟨1136737,1594323,27,27582485174086088431496596,38685626227668133590597632,false,116⟩,
  ⟨251002,4782969,5,2030156867719782515943675,38685626227668133590597632,false,114⟩,
  ⟨1845325,4782969,27,15283574384922446895250422260,39614081257132168796771975168,false,126⟩,
  ⟨3439648,4782969,38,911624580393594767813581497240,1267650600228229401496703205376,true,126⟩,
  ⟨782443,1594323,3,1215083478125785092993953214,2475880078570760549798248448,false,118⟩,
  ⟨1313884,4782969,5,10626962696090478869409888,38685626227668133590597632,false,114⟩,
  ⟨2908207,4782969,3,376354743018344374393745822,618970019642690137449562112,false,116⟩,
  ⟨4502530,4782969,2,36417380181202567929808067,38685626227668133590597632,true,110⟩,
  ⟨428149,531441,39,7978654861320726316465522412,9903520314283042199192993792,false,125⟩,
  ⟨132904,177147,40,1813988621457627429380240,2417851639229258349412352,false,107⟩,
  ⟨34489,59049,41,43097324594852245253,73786976294838206464,false,95⟩,
  ⟨54172,4782969,3,14020985228540025082250077,1237940039285380274899124224,false,117⟩,
  ⟨1648495,4782969,42,426667664990333450048628815,1237940039285380274899124224,false,121⟩,
  ⟨3242818,4782969,6,26228573273503964844218692,38685626227668133590597632,false,117⟩,
  ⟨585613,1594323,3,55506547295826843287736,151115727451828646838272,false,104⟩,
  ⟨1117054,1594323,43,1694055303142982275741234,2417851639229258349412352,false,113⟩,
  ⟨231319,1594323,21,1436894791516409735217740864,9903520314283042199192993792,false,120⟩,
  ⟨762760,4782969,40,98709754783557440311432528,618970019642690137449562112,false,115⟩,
  ⟨2357083,4782969,20,305033094664454152794619719,618970019642690137449562112,false,121⟩,
  ⟨3951406,4782969,3,7989944289771107269965722,9671406556917033397649408,false,110⟩,
  ⟨1294201,1594323,44,61334546414986454274594,75557863725914323419136,false,102⟩,
  ⟨408466,1594323,45,634321484386964717115357375,2475880078570760549798248448,false,126⟩,
  ⟨939907,1594323,46,1425405121006398014695417,2417851639229258349412352,false,115⟩,
  ⟨1471348,1594323,20,35701690678658412765325880,38685626227668133590597632,false,117⟩,
  ⟨113221,177147,39,1582426561864748204374449208,2475880078570760549798248448,false,123⟩,
  ⟨172270,177147,3,2407719921388335054306928478,2475880078570760549798248448,false,118⟩,
  ⟨3871,19683,47,29721052941260966419944,151115727451828646838272,false,97⟩,
  ⟨10432,177147,48,1139099905306602885205925,19342813113834066795298816,false,102⟩,
  ⟨69481,531441,3,5057802851056416766870308,38685626227668133590597632,false,112⟩,
  ⟨246628,1594323,49,2992168598935410216178224,19342813113834066795298816,true,119⟩,
  ⟨778069,1594323,50,4719886485106716240638920,9671406556917033397649408,false,110⟩,
  ⟨1309510,4782969,16,661974055895477281099061,2417851639229258349412352,false,115⟩,
  ⟨2903833,4782969,3,187894349095069448222271172,309485009821345068724781056,false,115⟩,
  ⟨4498156,4782969,51,582112038071035608927733882,618970019642690137449562112,false,115⟩,
  ⟨423775,531441,52,14709577720722439683,18446744073709551616,false,87⟩,
  ⟨128530,177147,53,14034308647862647415405136,19342813113834066795298816,false,102⟩,
  ⟨30115,59049,54,37631622647086452181,73786976294838206464,false,95⟩,
  ⟨49798,59049,55,127441472331842603014192,151115727451828646838272,false,97⟩,
  ⟨16993,59049,56,43488290414160021437370,151115727451828646838272,false,109⟩,
  ⟨36676,59049,57,1466565618199524537241,2361183241434822606848,false,103⟩,
  ⟨56359,59049,50,1153856869723032954636408,1208925819614629174706176,false,107⟩,
  ⟨6058,177147,3,2523420644791530096,73786976294838206464,false,93⟩,
  ⟨65107,177147,58,54238158819475197835,147573952589676412928,false,96⟩,
  ⟨124156,177147,59,827435810794938683823,1180591620717411303424,true,98⟩,
  ⟨25741,59049,60,64331841398641318220,147573952589676412928,false,96⟩,
  ⟨45424,59049,61,113523158928533455863,147573952589676412928,false,96⟩,
  ⟨12619,177147,62,10512543237348853264,147573952589676412928,false,96⟩,
  ⟨71668,531441,39,652125369873650930010312,4835703278458516698824704,false,114⟩,
  ⟨248815,531441,3,144897693612362015762254926,309485009821345068724781056,false,115⟩,
  ⟨425962,531441,63,248059363552810372003847686,309485009821345068724781056,true,120⟩,
  ⟨130717,177147,64,55754331288132161817279,75557863725914323419136,false,121⟩,
  ⟨32302,177147,65,861108770580679439304,4722366482869645213696,false,106⟩,
  ⟨91351,177147,32,155854779618382582007659,302231454903657293676544,false,107⟩,
  ⟨150400,177147,66,4009353092493776248435,4722366482869645213696,false,106⟩,
  ⟨51985,177147,67,22173058521059129186550,75557863725914323419136,false,94⟩,
  ⟨111034,177147,68,3030976838167289834214263,4835703278458516698824704,false,114⟩,
  ⟨170083,1594323,3,67616810685589027414754104222,633825300114114700748351602688,false,126⟩,
  ⟨701524,4782969,3,709258806161568351739343,4835703278458516698824704,false,109⟩,
  ⟨2295847,4782969,7,74277116767394365376457037,154742504910672534362390528,true,112⟩,
  ⟨3890170,4782969,6,3933060991800579484289145,4835703278458516698824704,false,114⟩,
  ⟨1232965,1594323,11,7658859543151023352817736068,9903520314283042199192993792,true,128⟩,
  ⟨347230,531441,69,197470441863444002069038,302231454903657293676544,false,114⟩,
  ⟨524377,531441,3,312700316066421774704936411282,316912650057057350374175801344,false,125⟩,
  ⟨19180,59049,70,47934735555343939006,147573952589676412928,false,96⟩,
  ⟨38863,59049,71,97126053085236076648,147573952589676412928,false,96⟩,
  ⟨58546,177147,72,49942995836630430478225,151115727451828646838272,false,97⟩,
  ⟨117595,1594323,13,89168804433102203932724,1208925819614629174706176,false,115⟩,
  ⟨649036,1594323,3,251977767750645040896742538,618970019642690137449562112,false,116⟩,
  ⟨1180477,1594323,73,28643819226971359586245657,38685626227668133590597632,false,129⟩,
  ⟨294742,1594323,44,57214437248356949620642037,309485009821345068724781056,false,114⟩,
  ⟨826183,1594323,3,20047013398600663232779294,38685626227668133590597632,false,112⟩,
  ⟨1357624,4782969,35,10980740713718902587659563,38685626227668133590597632,false,112⟩,
  ⟨2951947,4782969,11,46632713781787006089567,75557863725914323419136,true,111⟩,
  ⟨4546270,4782969,74,9192789549707747912014498,9671406556917033397649408,false,118⟩,
  ⟨471889,1594323,5,357818986569686464978541,1208925819614629174706176,false,109⟩,
  ⟨1003330,4782969,2,1038737762678869820139203555,4951760157141521099596496896,true,117⟩,
  ⟨2597653,4782969,5,21514595853808348160037621384,39614081257132168796771975168,false,124⟩,
  ⟨4191976,4782969,3,8476389064010189882558987,9671406556917033397649408,false,110⟩,
  ⟨1534771,4782969,11,6355733342778377547044145935,19807040628566084398385987584,true,129⟩,
  ⟨3129094,4782969,75,1581796901729378948548108,2417851639229258349412352,false,112⟩,
  ⟨4723417,4782969,10,9780213547577883572984061424,9903520314283042199192993792,true,123⟩,
  ⟨176644,531441,5,6583607367558737794188627901,19807040628566084398385987584,false,123⟩,
  ⟨353791,1594323,34,549414760156143024735441893,2475880078570760549798248448,false,120⟩,
  ⟨885232,1594323,20,167811049765592025716325,302231454903657293676544,false,110⟩,
  ⟨1416673,1594323,50,268554868066811123608506,302231454903657293676544,false,105⟩,
  ⟨530938,531441,51,316612817918978038289801949168,316912650057057350374175801344,false,124⟩,
  ⟨1482,6561,5,279664232223467237190796173,1237940039285380274899124224,false,119⟩,
  ⟨3669,19683,48,220079711909376990685,1180591620717411303424,false,88⟩,
  ⟨10230,531441,76,5817934242593318796586,302231454903657293676544,false,104⟩,
  ⟨187377,531441,77,106561752543812416688767,302231454903657293676544,false,104⟩,
  ⟨364524,1594323,78,16870570544029257371,73786976294838206464,false,97⟩,
  ⟨895965,1594323,79,41466229308975326192,73786976294838206464,false,97⟩,
  ⟨1427406,1594323,32,1108334565584003211173939052,1237940039285380274899124224,false,119⟩,
  ⟨69279,531441,44,615612609526036741051,4722366482869645213696,false,98⟩,
  ⟨246426,4782969,80,249143156108240798790213,4835703278458516698824704,false,116⟩,
  ⟨1840749,4782969,3,1861044248927746365065110,4835703278458516698824704,false,109⟩,
  ⟨3435072,4782969,51,54264770964800811427187,75557863725914323419136,false,102⟩,
  ⟨777867,4782969,7,100664770608820393072876238,618970019642690137449562112,true,114⟩,
  ⟨2372190,4782969,22,314355825141470316089409422267,633825300114114700748351602688,false,126⟩,
  ⟨3966513,4782969,3,3916255572285566849054,4722366482869645213696,true,99⟩,
  ⟨1309308,4782969,27,330935971163644460743370,1208925819614629174706176,false,111⟩,
  ⟨2903631,4782969,6,45869452773032553269505,75557863725914323419136,false,108⟩,
  ⟨4497954,4782969,40,9095092140587177951046567,9671406556917033397649408,false,109⟩,
  ⟨423573,531441,81,117620529107472923443,147573952589676412928,false,92⟩,
  ⟨128328,531441,21,1167687676427830144928651,4835703278458516698824704,false,109⟩,
  ⟨305475,531441,82,84826317420878165014,147573952589676412928,false,92⟩,
  ⟨482622,531441,83,536070539803081210629,590295810358705651712,false,95⟩,
  ⟨29913,531441,84,8505845915808831503408,151115727451828646838272,false,100⟩,
  ⟨207060,1594323,85,19625918355472793483166,151115727451828646838272,false,100⟩,
  ⟨738501,1594323,20,71677775366228318647561269,154742504910672534362390528,false,119⟩,
  ⟨1269942,1594323,86,470194283815202700684,590295810358705651712,false,99⟩,
  ⟨384207,531441,87,109249664217027929395589,151115727451828646838272,false,100⟩,
  ⟨88962,531441,88,25296482299345347818778,151115727451828646838272,false,112⟩,
  ⟨266109,531441,89,75668391449954896764868,151115727451828646838272,false,110⟩,
  ⟨443256,1594323,90,1344429873072687420916899,4835703278458516698824704,false,126⟩,
  ⟨974697,1594323,3,1513641454536802809442170334,2475880078570760549798248448,false,118⟩,
  ⟨1506138,1594323,33,571029007338962319183335,604462909807314587353088,false,108⟩,
  ⟨148011,531441,91,344777676250168230986883172,1237940039285380274899124224,true,120⟩,
  ⟨325158,531441,92,757424356011961655953257913,1237940039285380274899124224,true,120⟩,
  ⟨502305,531441,93,1170071035773755080919632654,1237940039285380274899124224,true,120⟩,
  ⟨49596,177147,38,42308174130963010825605,151115727451828646838272,false,103⟩,
  ⟨108645,1594323,94,10297787031285839974632,151115727451828646838272,false,111⟩,
  ⟨640086,1594323,95,3791856011368461807545,9444732965739290427392,false,114⟩,
  ⟨1171527,4782969,96,74027736888336625244542,302231454903657293676544,false,101⟩,
  ⟨2765850,4782969,51,11453828640902723871488327270,19807040628566084398385987584,false,120⟩,
  ⟨4360173,4782969,97,137757686745387410514452,151115727451828646838272,false,115⟩,
  ⟨285792,1594323,87,54176846829644712579992,302231454903657293676544,false,101⟩,
  ⟨817233,1594323,20,9682541570678988154510,18889465931478580854784,false,106⟩,
  ⟨1348674,1594323,98,1022657933728331633457422,1208925819614629174706176,false,104⟩,
  ⟨462939,531441,99,16849558962569807080458306,19342813113834066795298816,false,120⟩,
  ⟨167694,531441,70,47683997477394036239262,151115727451828646838272,false,106⟩,
  ⟨344841,531441,71,98055906628003585185352,151115727451828646838272,false,106⟩,
  ⟨521988,531441,44,4749690104915620292206197,4835703278458516698824704,false,108⟩,
  ⟨16791,19683,100,245883982516516404,288230376151711744,false,108⟩,
  ⟨5856,177147,101,4995648834215196791464,151115727451828646838272,false,112⟩,
  ⟨64905,531441,102,4613963165402062144795,37778931862957161709568,true,109⟩,
  ⟨242052,1594323,6,91770349082957063367028,604462909807314587353088,false,111⟩,
  ⟨773493,1594323,103,572769503291787615530,1180591620717411303424,false,99⟩,
  ⟨1304934,4782969,20,337746344815160971902812295,1237940039285380274899124224,false,122⟩,
  ⟨2899257,4782969,38,48025153572925081399627980269,79228162514264337593543950336,false,122⟩,
  ⟨4493580,14348907,50,6057498460097644905393548,19342813113834066795298816,false,111⟩,
  ⟨9276549,43046721,3,4268408433109561060861663310,19807040628566084398385987584,true,121⟩,
  ⟨23625456,43046721,10,21741510618596511720647319920,39614081257132168796771975168,true,125⟩,
  ⟨37974363,129140163,6,23297469580649267546380872773,79228162514264337593543950336,false,128⟩,
  ⟨81021084,129140163,3,49706857085404046744228856219,79228162514264337593543950336,false,123⟩,
  ⟨124067805,129140163,22,38058122295079412971038419949,39614081257132168796771975168,false,122⟩,
  ⟨14059518,129140163,19,1078198454195409887891496566,9903520314283042199192993792,false,127⟩,
  ⟨57106239,129140163,104,70069950276636116601959954199,158456325028528675187087900672,false,132⟩,
  ⟨100152960,129140163,44,15361090660768209374706990453,19807040628566084398385987584,false,120⟩,
  ⟨28408425,43046721,74,209144601621778466028975841238,316912650057057350374175801344,false,133⟩,
  ⟨42757332,43046721,46,19673884477549848926272987616,19807040628566084398385987584,false,128⟩,
  ⟨419199,531441,105,931247429397088644307,1180591620717411303424,false,99⟩,
  ⟨123954,177147,106,6608716695964643417727,9444732965739290427392,false,107⟩,
  ⟨25539,177147,107,2723285652218964138353,18889465931478580854784,true,103⟩,
  ⟨84588,177147,108,281867946751411179893,590295810358705651712,false,94⟩,
  ⟨143637,531441,3,653493885434510991994706,2417851639229258349412352,true,108⟩,
  ⟨320784,531441,20,46702221819016440804229575,77371252455336267181195264,false,118⟩,
  ⟨497931,531441,109,4530789956508033116539166,4835703278458516698824704,false,111⟩,
  ⟨45222,59049,30,948066425273259526279811236,1237940039285380274899124224,false,125⟩,
  ⟨12417,59049,110,260321959003603818002518875,1237940039285380274899124224,false,119⟩,
  ⟨32100,59049,3,10515134980709331921388957,19342813113834066795298816,false,111⟩,
  ⟨51783,531441,111,460143754122920849242,4722366482869645213696,false,109⟩,
  ⟨228930,531441,112,2034265915079469253808,4722366482869645213696,false,109⟩,
  ⟨406077,531441,113,3608388076036017658373,4722366482869645213696,false,109⟩,
  ⟨110832,531441,114,1969702282216873968195,9444732965739290427392,false,101⟩,
  ⟨287979,531441,115,79967915689530793395,147573952589676412928,true,100⟩,
  ⟨465126,531441,116,1033273865755383448307,1180591620717411303424,false,102⟩,
  ⟨169881,177147,117,283042224017616209803,295147905179352825856,false,101⟩,
  ⟨18978,59049,2,397870852257534959657936355,1237940039285380274899124224,true,115⟩,
  ⟨38661,1594323,4,14657796803011581029809,604462909807314587353088,false,111⟩,
  ⟨570102,1594323,118,432290866810899553628343,1208925819614629174706176,true,107⟩,
  ⟨1101543,1594323,119,835266140015775945197068,1208925819614629174706176,true,107⟩,
  ⟨215808,1594323,120,1278442849018088223300,9444732965739290427392,false,100⟩,
  ⟨747249,4782969,3,24175614202845511857120130,154742504910672534362390528,false,114⟩,
  ⟨2341572,4782969,21,4734778073316855623619810,9671406556917033397649408,false,110⟩,
  ⟨3935895,4782969,121,994822532369483344521201,1208925819614629174706176,true,107⟩,
  ⟨1278690,1594323,122,946866436605535230195,1180591620717411303424,false,94⟩,
  ⟨392955,1594323,123,2327857622989120493011,9444732965739290427392,false,107⟩,
  ⟨924396,1594323,124,700941048947483814674160,1208925819614629174706176,true,107⟩,
  ⟨1455837,1594323,125,1103916322152360206242885,1208925819614629174706176,true,107⟩,
  ⟨97710,177147,21,166703903914771212526267,302231454903657293676544,true,105⟩,
  ⟨156759,1594323,126,7429103394888619733847,75557863725914323419136,false,109⟩,
  ⟨688200,1594323,127,130460231880773576827570,302231454903657293676544,false,103⟩,
  ⟨1219641,1594323,128,231204050181992674719751,302231454903657293676544,false,103⟩,
  ⟨333906,531441,129,94946529519941267349173,151115727451828646838272,false,108⟩,
  ⟨511053,1594323,130,96878959113700544196843,302231454903657293676544,false,103⟩,
  ⟨1042494,1594323,3,12647857754554857093697354,19342813113834066795298816,false,111⟩,
  ⟨1573935,1594323,131,298366595716138739981205,302231454903657293676544,false,103⟩,
  ⟨58344,1594323,132,176962414898889150693103,4835703278458516698824704,false,100⟩,
  ⟨589785,1594323,133,1788863507718394716967940,4835703278458516698824704,false,107⟩,
  ⟨1121226,1594323,134,425095575067237535405362,604462909807314587353088,false,106⟩,
  ⟨235491,1594323,3,365702542936093528465733066,2475880078570760549798248448,false,118⟩,
  ⟨766932,1594323,135,1135822203120880487822,2361183241434822606848,false,103⟩,
  ⟨1298373,1594323,136,480720820899788672526,590295810358705651712,false,100⟩,
  ⟨412638,531441,63,15018757721342714338516470,19342813113834066795298816,true,116⟩,
  ⟨117393,177147,7,50071294170461061289262,75557863725914323419136,true,101⟩,
  ⟨176442,1594323,137,17125205047925381293467469,154742504910672534362390528,false,124⟩,
  ⟨707883,1594323,51,4294127501134347463391520,9671406556917033397649408,false,109⟩,
  ⟨1239324,1594323,11,939741210846669824492639,1208925819614629174706176,true,115⟩,
  ⟨353589,531441,138,6434778132125020125074887,9671406556917033397649408,false,105⟩,
  ⟨530736,1594323,139,6288138227710957850016,18889465931478580854784,false,98⟩,
  ⟨1062177,1594323,140,100677014972297211746219,151115727451828646838272,true,110⟩,
  ⟨1593618,1594323,141,151048924122906760692309,151115727451828646838272,false,105⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1684_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.split (.leaf 1) (.split (.split (.leaf 2) (.leaf 3) (.leaf 4)) (.split (.leaf 5) (.leaf 6) (.leaf 7)) (.leaf 8)) (.split (.split (.leaf 9) (.leaf 10) (.leaf 11)) (.leaf 12) (.split (.leaf 13) (.leaf 14) (.split (.leaf 15) (.leaf 16) (.leaf 17))))) (.leaf 18)) (.leaf 19) (.split (.split (.leaf 20) (.split (.leaf 21) (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.leaf 25)) (.split (.leaf 26) (.leaf 27) (.leaf 28))) (.split (.leaf 29) (.leaf 30) (.leaf 31)) (.split (.split (.leaf 32) (.leaf 33) (.split (.leaf 34) (.leaf 35) (.leaf 36))) (.split (.leaf 37) (.leaf 38) (.leaf 39)) (.leaf 40)))) (.split (.leaf 41) (.leaf 42) (.leaf 43)) (.split (.split (.split (.split (.leaf 44) (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.leaf 48)) (.leaf 49) (.leaf 50)) (.split (.split (.leaf 51) (.leaf 52) (.leaf 53)) (.split (.split (.leaf 54) (.leaf 55) (.leaf 56)) (.leaf 57) (.split (.leaf 58) (.leaf 59) (.leaf 60))) (.leaf 61)) (.leaf 62)) (.leaf 63) (.split (.split (.split (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.leaf 67) (.leaf 68)) (.split (.leaf 69) (.split (.leaf 70) (.leaf 71) (.leaf 72)) (.leaf 73)) (.split (.leaf 74) (.leaf 75) (.leaf 76))) (.leaf 77) (.leaf 78)))) (.split (.leaf 79) (.split (.split (.leaf 80) (.split (.leaf 81) (.split (.leaf 82) (.leaf 83) (.split (.leaf 84) (.leaf 85) (.leaf 86))) (.leaf 87)) (.leaf 88)) (.leaf 89) (.leaf 90)) (.split (.leaf 91) (.leaf 92) (.leaf 93))) (.split (.split (.split (.leaf 94) (.leaf 95) (.leaf 96)) (.leaf 97) (.leaf 98)) (.split (.split (.leaf 99) (.split (.leaf 100) (.leaf 101) (.leaf 102)) (.leaf 103)) (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.split (.leaf 107) (.leaf 108) (.split (.split (.leaf 109) (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.leaf 113)) (.leaf 114) (.leaf 115)))) (.split (.leaf 116) (.leaf 117) (.split (.leaf 118) (.split (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.split (.leaf 122) (.leaf 123) (.split (.leaf 124) (.leaf 125) (.leaf 126))) (.split (.leaf 127) (.split (.leaf 128) (.leaf 129) (.leaf 130)) (.split (.leaf 131) (.leaf 132) (.leaf 133)))) (.split (.leaf 134) (.split (.leaf 135) (.leaf 136) (.leaf 137)) (.leaf 138))))))
theorem sector1684_2187 : Span 1684 2187 := section_paid cover1684_2187 paths (by decide +kernel)
private def cover1482_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 139) (.split (.leaf 140) (.split (.split (.split (.leaf 141) (.leaf 142) (.split (.leaf 143) (.leaf 144) (.leaf 145))) (.split (.leaf 146) (.split (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.split (.leaf 150) (.leaf 151) (.leaf 152)) (.split (.leaf 153) (.leaf 154) (.leaf 155))) (.leaf 156)) (.split (.leaf 157) (.leaf 158) (.leaf 159))) (.split (.split (.leaf 160) (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.leaf 164)) (.split (.leaf 165) (.leaf 166) (.split (.leaf 167) (.leaf 168) (.leaf 169))) (.split (.leaf 170) (.leaf 171) (.leaf 172))) (.split (.leaf 173) (.split (.split (.leaf 174) (.leaf 175) (.split (.leaf 176) (.leaf 177) (.leaf 178))) (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.leaf 182)) (.split (.leaf 183) (.leaf 184) (.leaf 185)))) (.leaf 186)) (.split (.split (.split (.leaf 187) (.split (.leaf 188) (.split (.leaf 189) (.leaf 190) (.split (.leaf 191) (.leaf 192) (.split (.leaf 193) (.split (.leaf 194) (.leaf 195) (.split (.leaf 196) (.leaf 197) (.leaf 198))) (.split (.split (.leaf 199) (.leaf 200) (.leaf 201)) (.leaf 202) (.leaf 203))))) (.leaf 204)) (.leaf 205)) (.split (.leaf 206) (.leaf 207) (.split (.leaf 208) (.leaf 209) (.leaf 210))) (.leaf 211)) (.split (.leaf 212) (.leaf 213) (.split (.split (.leaf 214) (.leaf 215) (.leaf 216)) (.split (.leaf 217) (.leaf 218) (.leaf 219)) (.leaf 220))) (.split (.leaf 221) (.split (.split (.split (.leaf 222) (.leaf 223) (.leaf 224)) (.split (.leaf 225) (.split (.leaf 226) (.leaf 227) (.leaf 228)) (.leaf 229)) (.split (.leaf 230) (.leaf 231) (.leaf 232))) (.leaf 233) (.split (.split (.leaf 234) (.leaf 235) (.leaf 236)) (.leaf 237) (.split (.leaf 238) (.leaf 239) (.leaf 240)))) (.split (.split (.split (.leaf 241) (.leaf 242) (.leaf 243)) (.split (.leaf 244) (.leaf 245) (.leaf 246)) (.leaf 247)) (.leaf 248) (.split (.split (.leaf 249) (.leaf 250) (.leaf 251)) (.leaf 252) (.split (.leaf 253) (.leaf 254) (.leaf 255)))))))
theorem sector1482_2187 : Span 1482 2187 := section_paid cover1482_2187 paths (by decide +kernel)
#print axioms sector1684_2187
end CollatzConjecture.Row314Shared32DirectPage0930
