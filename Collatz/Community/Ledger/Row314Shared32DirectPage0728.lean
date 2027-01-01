import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13CarryCompact11
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C45
import Collatz.Community.Ledger.Row314Common34C49
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C60
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C80
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F21
import Collatz.Community.Ledger.Row314Common34F27
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet022
import Collatz.Community.Ledger.Row314Exact30ComplementWallet030
import Collatz.Community.Ledger.Row314Exact30ComplementWallet031
import Collatz.Community.Ledger.Row314Exact30ComplementWallet171
import Collatz.Community.Ledger.Row314Exact30PositiveWallet002
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry020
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
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0728
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(58701221650,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry248 k⟩
private def p1 : Price := ⟨(211915262098,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry164 k⟩
private def p2 : Price := ⟨(143524433170,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1456 k⟩
private def p3 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p4 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p5 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p6 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p7 : Price := ⟨(26627542930,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry865 k⟩
private def p8 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p9 : Price := ⟨(3927426706,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry111 k⟩
private def p10 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p11 : Price := ⟨(932935762,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry59 k⟩
private def p12 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p13 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p14 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p15 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p16 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p17 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p18 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p19 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p20 : Price := ⟨(3909138130,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry15 k⟩
private def p21 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p22 : Price := ⟨(8069318290,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1732 k⟩
private def p23 : Price := ⟨(15317075602,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2438 k⟩
private def p24 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p25 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p26 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p27 : Price := ⟨(405570545860402,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet886 k⟩
private def p28 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p29 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p30 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p31 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p32 : Price := ⟨(42216800050,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet372 k⟩
private def p33 : Price := ⟨(135654221458,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry728 k⟩
private def p34 : Price := ⟨(96999515794,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry731 k⟩
private def p35 : Price := ⟨(39017457298,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry730 k⟩
private def p36 : Price := ⟨(4444333714,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry540 k⟩
private def p37 : Price := ⟨(11692091026,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry541 k⟩
private def p38 : Price := ⟨(2028414610,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1463 k⟩
private def p39 : Price := ⟨(5652293266,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray731 k⟩
private def p40 : Price := ⟨(86129362,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray536 k⟩
private def p41 : Price := ⟨(687961663282,4174708211712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet185 k⟩
private def p42 : Price := ⟨(32186581714,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry229 k⟩
private def p43 : Price := ⟨(116740630162,110075314176),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2366 k⟩
private def p44 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p45 : Price := ⟨(300199487122,110075314176),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2367 k⟩
private def p46 : Price := ⟨(55587677842,36691771392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2368 k⟩
private def p47 : Price := ⟨(121658286898,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet866 k⟩
private def p48 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p49 : Price := ⟨(182656042642,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4115 k⟩
private def p50 : Price := ⟨(3548488978,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry164 k⟩
private def p51 : Price := ⟨(1006058386,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1188 k⟩
private def p52 : Price := ⟨(592510767922,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet385 k⟩
private def p53 : Price := ⟨(283273122610,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet674 k⟩
private def p54 : Price := ⟨(901748413234,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet386 k⟩
private def p55 : Price := ⟨(106825515922,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1453 k⟩
private def p56 : Price := ⟨(61816809106,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1454 k⟩
private def p57 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p58 : Price := ⟨(3029483314,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 k⟩
private def p59 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p60 : Price := ⟨(114743191186,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry754 k⟩
private def p61 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p62 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p63 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p64 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p65 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p66 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p67 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p68 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p69 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p70 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p71 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p72 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p73 : Price := ⟨(10802599570,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry525 k⟩
private def p74 : Price := ⟨(51433768594,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1939 k⟩
private def p75 : Price := ⟨(70761121426,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1450 k⟩
private def p76 : Price := ⟨(41770092178,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry290 k⟩
private def p77 : Price := ⟨(3669893938,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet168 k⟩
private def p78 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p79 : Price := ⟨(206052591250,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1569 k⟩
private def p80 : Price := ⟨(135013846834,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet98 k⟩
private def p81 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p82 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p83 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p84 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p85 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p86 : Price := ⟨(348436878130,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet133 k⟩
private def p87 : Price := ⟨(193818055474,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet132 k⟩
private def p88 : Price := ⟨(39199232818,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet131 k⟩
private def p89 : Price := ⟨(3138391954,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry317 k⟩
private def p90 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p91 : Price := ⟨(2666778418,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet225 k⟩
private def p92 : Price := ⟨(135698435794,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry322 k⟩
private def p93 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p94 : Price := ⟨(42692626,75497472),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry489 k⟩
private def p95 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p96 : Price := ⟨(909708562,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry319 k⟩
private def p97 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p98 : Price := ⟨(55751129468722,89060441849856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def p99 : Price := ⟨(3119517586,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry745 k⟩
private def p100 : Price := ⟨(1011609298,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k⟩
private def p101 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p102 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p103 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p104 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p105 : Price := ⟨(8459554274866,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray60 k⟩
private def p106 : Price := ⟨(2453893138,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2563 k⟩
private def p107 : Price := ⟨(58880421586,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1655 k⟩
private def p108 : Price := ⟨(45757184914,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1047 k⟩
private def p109 : Price := ⟨(755614798642,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet517 k⟩
private def p110 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p111 : Price := ⟨(3619538578,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry4 k⟩
private def p112 : Price := ⟨(10867295890,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry123 k⟩
private def p113 : Price := ⟨(705907090,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1083 k⟩
private def p114 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p115 : Price := ⟨(56287104274,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry418 k⟩
private def p116 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p117 : Price := ⟨(182736809362,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry231 k⟩
private def p118 : Price := ⟨(542354770,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry414 k⟩
private def p119 : Price := ⟨(431550157618,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet155 k⟩
private def p120 : Price := ⟨(276931334962,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet154 k⟩
private def p121 : Price := ⟨(122312512306,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet156 k⟩
private def p122 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p123 : Price := ⟨(3220664338,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry599 k⟩
private def p124 : Price := ⟨(2405410066,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry3 k⟩
private def p125 : Price := ⟨(637170844978,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray759 k⟩
private def p126 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126]
private def entries : Array Entry := #[
  ⟨1697,177147,0,2827739523471371540,295147905179352825856,false,101⟩,
  ⟨60746,177147,1,404841498333022587303,1180591620717411303424,true,104⟩,
  ⟨119795,177147,2,24949126205379990263,36893488147419103232,true,99⟩,
  ⟨21380,4782969,3,21615927726878647163534,4835703278458516698824704,false,108⟩,
  ⟨1615703,4782969,4,3345442858078994869121917855,9903520314283042199192993792,true,128⟩,
  ⟨3210026,4782969,5,207706759255416945901653618,309485009821345068724781056,false,115⟩,
  ⟨552821,4782969,4,8733067062500737019611,75557863725914323419136,true,111⟩,
  ⟨2147144,4782969,5,555729250513805500295697812,1237940039285380274899124224,false,117⟩,
  ⟨3741467,4782969,6,3782718477639058301804937,4835703278458516698824704,true,116⟩,
  ⟨1084262,1594323,7,205540623051227942127525,302231454903657293676544,true,111⟩,
  ⟨198527,1594323,8,301074073726902231791063,2417851639229258349412352,false,113⟩,
  ⟨729968,1594323,9,4324314922408808652064,9444732965739290427392,false,99⟩,
  ⟨1261409,1594323,10,62684370257392690727027270629,79228162514264337593543950336,false,123⟩,
  ⟨375674,531441,11,213646595948807434813851,302231454903657293676544,false,104⟩,
  ⟨80429,4782969,12,2602110982453604787781087,154742504910672534362390528,false,126⟩,
  ⟨1674752,4782969,3,54182945952677782908577914,154742504910672534362390528,false,113⟩,
  ⟨3269075,4782969,13,6610236307681372564335853,9671406556917033397649408,false,115⟩,
  ⟨611870,4782969,14,19795722639194997494713438,154742504910672534362390528,false,113⟩,
  ⟨2206193,4782969,15,142753115218838351231019530,309485009821345068724781056,false,117⟩,
  ⟨3800516,4782969,16,61478696289821676868153550,77371252455336267181195264,false,118⟩,
  ⟨1143311,4782969,17,1155916696748012193801428,4835703278458516698824704,false,108⟩,
  ⟨2737634,4782969,18,354280677064642273289765334,618970019642690137449562112,true,114⟩,
  ⟨4331957,4782969,19,8759437764774046652702388,9671406556917033397649408,false,116⟩,
  ⟨257576,531441,20,4577626575458167798512,9444732965739290427392,false,103⟩,
  ⟨434723,1594323,21,5274194532605449972151004,19342813113834066795298816,false,116⟩,
  ⟨966164,1594323,22,183153107873179253707040,302231454903657293676544,false,106⟩,
  ⟨1497605,1594323,23,283896926174398351599221,302231454903657293676544,false,106⟩,
  ⟨139478,177147,24,1903716117132367302982410,2417851639229258349412352,false,108⟩,
  ⟨41063,59049,5,6567951638079445286174,9444732965739290427392,false,100⟩,
  ⟨8258,19683,25,63402132874765629005908,151115727451828646838272,true,102⟩,
  ⟨14819,19683,5,56887021012687588975994,75557863725914323419136,false,103⟩,
  ⟨3884,59049,26,9940286702564198791727,151115727451828646838272,false,104⟩,
  ⟨23567,177147,27,9816438127144164670,73786976294838206464,false,110⟩,
  ⟨82616,177147,28,70475974435000798192029,151115727451828646838272,false,111⟩,
  ⟨141665,1594323,29,429681363859947900935540,4835703278458516698824704,false,117⟩,
  ⟨673106,14348907,30,232286715071084483380387983,4951760157141521099596496896,false,121⟩,
  ⟨5456075,14348907,13,117679589632391136452867933,309485009821345068724781056,false,120⟩,
  ⟨10239044,14348907,4,3450644680825617073350959,4835703278458516698824704,true,117⟩,
  ⟨2267429,4782969,31,293430858032553393750832686,618970019642690137449562112,false,123⟩,
  ⟨3861752,4782969,21,124938549478362526558503978,154742504910672534362390528,false,119⟩,
  ⟨1204547,1594323,32,14271420115230308724552,18889465931478580854784,false,108⟩,
  ⟨318812,1594323,29,966981728133116423027072,4835703278458516698824704,false,117⟩,
  ⟨850253,1594323,33,2518440254836544911427,4722366482869645213696,false,103⟩,
  ⟨1381694,1594323,10,8381567827544255111153749,9671406556917033397649408,false,110⟩,
  ⟨495959,1594323,34,1469025480865512641717,4722366482869645213696,false,103⟩,
  ⟨1027400,4782969,4,265914298472600790305595539,1237940039285380274899124224,true,125⟩,
  ⟨2621723,4782969,5,1357121956468788430543942782,2475880078570760549798248448,false,118⟩,
  ⟨4216046,4782969,17,4364830631984750560953383696,4951760157141521099596496896,false,118⟩,
  ⟨1558841,1594323,35,4617269802778609450848,4722366482869645213696,false,103⟩,
  ⟨43250,1594323,36,32026650753409518716,1180591620717411303424,false,97⟩,
  ⟨574691,1594323,16,3486164508610941909874403,9671406556917033397649408,false,115⟩,
  ⟨1106132,1594323,37,819087731231683720998,1180591620717411303424,false,97⟩,
  ⟨220397,1594323,38,163203497499788552430,1180591620717411303424,false,97⟩,
  ⟨751838,1594323,39,556734037738925653571,1180591620717411303424,false,97⟩,
  ⟨1283279,1594323,14,498212315058962565542892282,618970019642690137449562112,false,115⟩,
  ⟨397544,531441,24,115755061443101033553185162,154742504910672534362390528,false,114⟩,
  ⟨102299,4782969,4,26477336141683617794243327,1237940039285380274899124224,true,125⟩,
  ⟨1696622,4782969,24,439124015903477042760617980,1237940039285380274899124224,false,117⟩,
  ⟨3290945,4782969,4,831807319985615691139631,1208925819614629174706176,true,115⟩,
  ⟨633740,1594323,40,7508524905194767430864,18889465931478580854784,false,102⟩,
  ⟨1165181,1594323,5,1767041734274683014288045,2417851639229258349412352,false,108⟩,
  ⟨279446,531441,41,79460779423455320448555,151115727451828646838272,false,111⟩,
  ⟨456593,531441,42,129832688574064869394645,151115727451828646838272,false,109⟩,
  ⟨161348,177147,25,2202216319506349815255747,2417851639229258349412352,true,106⟩,
  ⟨10445,1594323,43,30938568386690642484,4722366482869645213696,false,96⟩,
  ⟨541886,1594323,44,25680971669491824752804,75557863725914323419136,true,109⟩,
  ⟨1073327,1594323,45,3179182890299787451613,4722366482869645213696,false,96⟩,
  ⟨187592,531441,46,1666937866116620332019,4722366482869645213696,false,96⟩,
  ⟨364739,531441,47,25928480216585349892686,37778931862957161709568,false,109⟩,
  ⟨69494,1594323,10,3372499447237771604297247,77371252455336267181195264,false,113⟩,
  ⟨600935,1594323,48,116651667729399442658782678,309485009821345068724781056,true,114⟩,
  ⟨1132376,1594323,3,3434583401091371857818369,4835703278458516698824704,false,108⟩,
  ⟨246641,531441,21,1122122369588293871040318,2417851639229258349412352,false,113⟩,
  ⟨423788,531441,6,1928072915998046654177769,2417851639229258349412352,false,115⟩,
  ⟨128543,177147,25,28071456255126016749536514,38685626227668133590597632,true,110⟩,
  ⟨30128,1594323,49,44619694581429550956,2361183241434822606848,false,101⟩,
  ⟨561569,1594323,50,106455139207642080414638,302231454903657293676544,false,107⟩,
  ⟨1093010,1594323,21,51799739377215294576703,75557863725914323419136,false,108⟩,
  ⟨207275,531441,51,3683680656890251420611,9444732965739290427392,false,103⟩,
  ⟨384422,531441,28,54655399830426785837928,75557863725914323419136,false,110⟩,
  ⟨89177,531441,52,6339404435792747524762,37778931862957161709568,false,110⟩,
  ⟨266324,531441,53,18932381723445134761285,37778931862957161709568,false,110⟩,
  ⟨443471,531441,54,31525359011097521997807,37778931862957161709568,false,110⟩,
  ⟨148226,531441,55,5268531765838438301801,18889465931478580854784,false,108⟩,
  ⟨325373,531441,3,92520163277317055360504,151115727451828646838272,false,103⟩,
  ⟨502520,531441,56,142892072427926604306594,151115727451828646838272,false,103⟩,
  ⟨49811,59049,29,261068270361230977022508836,309485009821345068724781056,false,123⟩,
  ⟨17006,59049,57,11141519224227131244148290,38685626227668133590597632,false,103⟩,
  ⟨36689,1594323,58,434691984352994353558,18889465931478580854784,false,106⟩,
  ⟨568130,1594323,59,6731180628179187971819,18889465931478580854784,false,108⟩,
  ⟨1099571,1594323,26,53361333338134042992970731,77371252455336267181195264,false,113⟩,
  ⟨213836,531441,60,1900141149221294169733,4722366482869645213696,false,101⟩,
  ⟨390983,531441,61,56922330073953772737316266,77371252455336267181195264,false,121⟩,
  ⟨95738,531441,12,223012814913604655519805726,1237940039285380274899124224,false,129⟩,
  ⟨272885,531441,62,1241522450537886875949570,2417851639229258349412352,false,110⟩,
  ⟨450032,1594323,63,10919855983720744848464123,38685626227668133590597632,false,120⟩,
  ⟨981473,4782969,5,2032218856642286026979266954,9903520314283042199192993792,false,120⟩,
  ⟨2575796,4782969,28,83334254605259897292347954,154742504910672534362390528,false,121⟩,
  ⟨4170119,4782969,64,527012068654234669582596,604462909807314587353088,false,112⟩,
  ⟨1512914,14348907,65,8157838548629518646413714,77371252455336267181195264,false,120⟩,
  ⟨6295883,14348907,66,16974128016870803853406154,38685626227668133590597632,false,113⟩,
  ⟨11078852,129140163,67,13275260781967488170491275,154742504910672534362390528,false,116⟩,
  ⟨54125573,129140163,19,2026752992255989571602752,4835703278458516698824704,false,115⟩,
  ⟨97172294,129140163,68,116436930722415844412084960,154742504910672534362390528,false,116⟩,
  ⟨25427759,43046721,15,11700047016464210256930638514,19807040628566084398385987584,false,123⟩,
  ⟨39776666,43046721,69,1117089470987115787133339,1208925819614629174706176,false,114⟩,
  ⟨3107237,4782969,70,205881070104578641918525787604,316912650057057350374175801344,true,130⟩,
  ⟨4701560,14348907,71,50702900410741822706692337,154742504910672534362390528,false,113⟩,
  ⟨9484529,14348907,41,102283735380966000827489202,154742504910672534362390528,false,121⟩,
  ⟨14267498,43046721,5,3282444167492057150896761115,9903520314283042199192993792,false,120⟩,
  ⟨28616405,43046721,72,205738050174575142207117713,309485009821345068724781056,false,123⟩,
  ⟨42965312,43046721,15,4942395521840375975179382408,4951760157141521099596496896,false,121⟩,
  ⟨154787,177147,73,4029591100300130961,4611686018427387904,true,93⟩,
  ⟨56372,59049,17,144265377770856329314636,151115727451828646838272,false,103⟩,
  ⟨6071,59049,5,124297323976610967174738,1208925819614629174706176,false,107⟩,
  ⟨25754,59049,5,32954537323842959921470,75557863725914323419136,false,103⟩,
  ⟨45437,59049,74,1816890371848366699828,2361183241434822606848,false,101⟩,
  ⟨12632,59049,75,505121904384576362690,2361183241434822606848,false,101⟩,
  ⟨32315,59049,76,1292182984862850564973,2361183241434822606848,false,101⟩,
  ⟨51998,177147,30,11089301681819332092032,37778931862957161709568,false,104⟩,
  ⟨111047,177147,68,23682278969471719328555,37778931862957161709568,false,104⟩,
  ⟨170096,177147,67,36275256257124106565078,37778931862957161709568,false,104⟩,
  ⟨19193,531441,15,42637533215407468339,1180591620717411303424,false,99⟩,
  ⟨196340,531441,77,55829513402181704893599,151115727451828646838272,false,110⟩,
  ⟨373487,531441,78,3318794454774726682490,4722366482869645213696,false,101⟩,
  ⟨78242,177147,6,533957775242608134308917,1208925819614629174706176,false,114⟩,
  ⟨137291,177147,79,1829947360248993214604,2361183241434822606848,false,101⟩,
  ⟨38876,4782969,80,2456551788018739567251,302231454903657293676544,false,116⟩,
  ⟨1633199,4782969,4,6763339454168290915741361044,19807040628566084398385987584,true,129⟩,
  ⟨3227522,4782969,81,52209712227956975450012956,77371252455336267181195264,false,117⟩,
  ⟨570317,4782969,82,147610929377655898922918384,1237940039285380274899124224,true,120⟩,
  ⟨2164640,4782969,5,2241030436557797295557170590,4951760157141521099596496896,false,119⟩,
  ⟨3758963,4782969,5,243226072225310687213916980,309485009821345068724781056,false,115⟩,
  ⟨1101758,1594323,5,13366866685855642527111404,19342813113834066795298816,false,111⟩,
  ⟨216023,4782969,4,1789173350667791076883582751,39614081257132168796771975168,true,130⟩,
  ⟨1810346,4782969,14,117139586742540474029746906,309485009821345068724781056,false,114⟩,
  ⟨3404669,4782969,83,55075314170747207567835090,77371252455336267181195264,true,121⟩,
  ⟨747464,1594323,10,141694746432348349224661,302231454903657293676544,false,105⟩,
  ⟨1278905,1594323,5,127107630227032609713995352990,158456325028528675187087900672,false,124⟩,
  ⟨393170,531441,70,894386410778427407558484,1208925819614629174706176,true,112⟩,
  ⟨97925,177147,18,1336565732621800529663670,2417851639229258349412352,true,106⟩,
  ⟨156974,531441,84,22853506976336568669878617,77371252455336267181195264,false,118⟩,
  ⟨334121,531441,85,760061319710135277035575,1208925819614629174706176,false,114⟩,
  ⟨511268,531441,4,74434341946560746790674931,77371252455336267181195264,true,121⟩,
  ⟨58559,531441,86,16651361840596500157750,151115727451828646838272,false,111⟩,
  ⟨235706,531441,87,67023270991206049103841,151115727451828646838272,false,111⟩,
  ⟨412853,531441,88,117395180141815598049932,151115727451828646838272,false,111⟩,
  ⟨117608,531441,10,68489212363024417736938180,309485009821345068724781056,false,115⟩,
  ⟨294755,1594323,31,873061535153568389783,4722366482869645213696,false,106⟩,
  ⟨826196,1594323,83,626479026204189899353272,1208925819614629174706176,true,115⟩,
  ⟨1357637,1594323,85,16471268790545060654751927,19342813113834066795298816,false,118⟩,
  ⟨471902,1594323,70,5725261505081690212919252,19342813113834066795298816,true,116⟩,
  ⟨1003343,1594323,8,760804117272482029876180,1208925819614629174706176,false,112⟩,
  ⟨1534784,1594323,89,4546013244052181333769,4722366482869645213696,false,103⟩,
  ⟨176657,177147,90,150697903823008598365433,151115727451828646838272,true,107⟩,
  ⟨1270,19683,91,4761690517868203496,73786976294838206464,true,95⟩,
  ⟨7831,19683,92,29357349282814272317,73786976294838206464,false,100⟩,
  ⟨14392,177147,4,3142990520371574859466063,38685626227668133590597632,true,120⟩,
  ⟨73441,177147,28,7831151983851376655109,18889465931478580854784,false,108⟩,
  ⟨132490,531441,93,301389666723788165831926,1208925819614629174706176,false,115⟩,
  ⟨309637,1594323,21,60105808207246042231521882,309485009821345068724781056,false,120⟩,
  ⟨841078,1594323,94,2551054346057724976142435,4835703278458516698824704,false,105⟩,
  ⟨1372519,4782969,5,88809716029380918238236518,309485009821345068724781056,false,115⟩,
  ⟨2966842,4782969,25,23996423246228659309978779,38685626227668133590597632,true,110⟩,
  ⟨4561165,4782969,26,72053968728095124687847,75557863725914323419136,false,103⟩,
  ⟨486784,531441,21,35434886820273310367019916,38685626227668133590597632,false,117⟩,
  ⟨34075,59049,25,1395261268979423069287299,2417851639229258349412352,true,106⟩,
  ⟨53758,531441,41,1910774145303104038563,18889465931478580854784,false,108⟩,
  ⟨230905,4782969,30,7295344701448264583843,151115727451828646838272,false,106⟩,
  ⟨1825228,4782969,95,922676061632925016478937,2417851639229258349412352,true,114⟩,
  ⟨3419551,4782969,67,108039163002667362476025,151115727451828646838272,false,106⟩,
  ⟨762346,1594323,25,2312254184158538966323819,4835703278458516698824704,true,107⟩,
  ⟨1293787,1594323,96,15328731550695486455464,18889465931478580854784,true,103⟩,
  ⟨408052,531441,61,59407365869385692262751647,77371252455336267181195264,false,121⟩,
  ⟨112807,177147,15,12028811079735505733950,18889465931478580854784,false,103⟩,
  ⟨171856,531441,97,381777077574202069837,1180591620717411303424,false,97⟩,
  ⟨349003,531441,31,12404921885013426735665,18889465931478580854784,false,108⟩,
  ⟨526150,531441,98,37402821057679240707853,37778931862957161709568,false,115⟩,
  ⟨3457,531441,99,15360288520908910345,2361183241434822606848,false,103⟩,
  ⟨180604,1594323,5,2191145284947102686215060,19342813113834066795298816,false,111⟩,
  ⟨712045,4782969,82,44993487792839192454765,302231454903657293676544,true,108⟩,
  ⟨2306368,4782969,10,4663593795009865291102320,9671406556917033397649408,false,110⟩,
  ⟨3900691,4782969,21,123240562197638694119564,151115727451828646838272,false,109⟩,
  ⟨1243486,1594323,4,117862140839868337628239,151115727451828646838272,true,112⟩,
  ⟨357751,531441,84,13021040226119330323746100,19342813113834066795298816,false,116⟩,
  ⟨62506,177147,18,13650197643935759291480022,38685626227668133590597632,true,110⟩,
  ⟨121555,177147,19,25923248424308402169609,37778931862957161709568,false,108⟩,
  ⟨23140,59049,26,60640701786780755256166707,154742504910672534362390528,false,114⟩,
  ⟨42823,177147,44,146121792652350173667922,604462909807314587353088,true,112⟩,
  ⟨101872,177147,4,1390437717019153477809167,2417851639229258349412352,true,116⟩,
  ⟨160921,177147,100,274548532928613282618328,302231454903657293676544,false,106⟩,
  ⟨10018,59049,4,12819081285790024337059,75557863725914323419136,true,111⟩,
  ⟨29701,59049,95,19002517930547399405055,37778931862957161709568,true,108⟩,
  ⟨49384,1594323,101,74893025702399494261517,2417851639229258349412352,true,113⟩,
  ⟨580825,1594323,48,27526361628504758668717,75557863725914323419136,false,102⟩,
  ⟨1112266,1594323,102,26356158101904766570881,37778931862957161709568,true,112⟩,
  ⟨226531,531441,70,32207175734904727060062,75557863725914323419136,true,108⟩,
  ⟨403678,531441,59,1836580169926704049059453,2417851639229258349412352,false,115⟩,
  ⟨108433,531441,19,15786536295801047802571600,77371252455336267181195264,false,119⟩,
  ⟨285580,4782969,103,140980881689836754228,2361183241434822606848,true,93⟩,
  ⟨1879903,4782969,24,3801259877040582477868828,9671406556917033397649408,false,110⟩,
  ⟨3474226,4782969,67,3596831776091951928534341782,4951760157141521099596496896,false,121⟩,
  ⟨817021,1594323,5,5075123466079974572551048701,9903520314283042199192993792,false,120⟩,
  ⟨1348462,1594323,18,65439819563861890408453590,77371252455336267181195264,true,111⟩,
  ⟨462727,1594323,78,701743450687762770035090,2417851639229258349412352,false,110⟩,
  ⟨994168,4782969,104,2010258662796687404230023,9671406556917033397649408,false,114⟩,
  ⟨2588491,4782969,4,167489947149942353176955449,309485009821345068724781056,true,123⟩,
  ⟨4182814,4782969,12,2114465758518677417332414,2417851639229258349412352,false,120⟩,
  ⟨1525609,1594323,61,2313644543507268336309991,2417851639229258349412352,false,116⟩,
  ⟨167482,531441,5,24383342124171744156034970,77371252455336267181195264,false,113⟩,
  ⟨344629,531441,85,48997812118441243375425,75557863725914323419136,false,110⟩,
  ⟨521776,531441,5,593470133549968142787730,604462909807314587353088,true,106⟩,
  ⟨16579,1594323,105,383651610922277967,36893488147419103232,true,104⟩,
  ⟨548020,1594323,106,51943346148947199501257,151115727451828646838272,false,108⟩,
  ⟨1079461,1594323,107,102315255299556748447347,151115727451828646838272,false,111⟩,
  ⟨193726,531441,83,27543110072811250305794,75557863725914323419136,true,111⟩,
  ⟨370873,531441,17,6749320274958851171691528,9671406556917033397649408,false,109⟩,
  ⟨75628,177147,108,31501387761547072237,73786976294838206464,false,99⟩,
  ⟨134677,177147,57,112194093052986282117,147573952589676412928,false,85⟩,
  ⟨36262,531441,68,329958073264803960659853,4835703278458516698824704,false,111⟩,
  ⟨213409,531441,109,948173420939604261198,2361183241434822606848,false,108⟩,
  ⟨390556,531441,67,3553760258903815093209656,4835703278458516698824704,false,111⟩,
  ⟨95311,531441,110,27101826173061640085973,151115727451828646838272,false,109⟩,
  ⟨272458,1594323,111,201754519072060388104,1180591620717411303424,false,97⟩,
  ⟨803899,1594323,8,39012601647018638655205851,77371252455336267181195264,true,118⟩,
  ⟨1335340,1594323,112,988815599550334590386,1180591620717411303424,false,97⟩,
  ⟨449605,531441,29,2045530311588491807650644,2417851639229258349412352,false,116⟩,
  ⟨154360,531441,48,22472940828978256077490010,77371252455336267181195264,true,112⟩,
  ⟨331507,531441,113,47132185853603852673719,75557863725914323419136,false,106⟩,
  ⟨508654,531441,114,9039767553613578393344,9444732965739290427392,false,105⟩,
  ⟨55945,59049,4,293217520140975437581668595,309485009821345068724781056,true,123⟩,
  ⟨5644,59049,14,231110479720891271422189,2417851639229258349412352,false,107⟩,
  ⟨25327,59049,115,253188727082676771132,590295810358705651712,true,102⟩,
  ⟨45010,59049,116,28797055820943700589017,37778931862957161709568,false,109⟩,
  ⟨12205,59049,117,15251485042037217175,73786976294838206464,false,99⟩,
  ⟨31888,59049,5,1305711208267228315605457,2417851639229258349412352,false,108⟩,
  ⟨51571,59049,118,128885605143858709640,147573952589676412928,false,92⟩,
  ⟨18766,531441,119,333511651039088452045,9444732965739290427392,false,107⟩,
  ⟨195913,531441,120,3481755972952185261176,9444732965739290427392,false,107⟩,
  ⟨373060,531441,121,6630000294865282070307,9444732965739290427392,false,107⟩,
  ⟨77815,177147,5,2124174988815545428617396,4835703278458516698824704,false,109⟩,
  ⟨136864,1594323,122,51889945578264597151276,604462909807314587353088,false,114⟩,
  ⟨668305,1594323,123,31672197772587849116955,75557863725914323419136,true,105⟩,
  ⟨1199746,1594323,124,454865218783140988720007,604462909807314587353088,false,107⟩,
  ⟨314011,531441,125,44644684167153998404776,75557863725914323419136,true,115⟩,
  ⟨491158,4782969,29,15890349793839507428197595,154742504910672534362390528,false,122⟩,
  ⟨2085481,4782969,24,1054237261938495086703037,2417851639229258349412352,false,108⟩,
  ⟨3679804,4782969,14,476208078937151454679160666,618970019642690137449562112,false,115⟩,
  ⟨1022599,1594323,4,3028927134757772839519,4722366482869645213696,true,107⟩,
  ⟨1554040,4782969,4,100555146214644585684123407,309485009821345068724781056,true,123⟩,
  ⟨3148363,4782969,126,795768813105831804397335,1208925819614629174706176,false,114⟩,
  ⟨4742686,4782969,71,2397488172621416391932122,2417851639229258349412352,false,107⟩,
  ⟨38449,59049,84,25189782246461001226418836,38685626227668133590597632,false,117⟩,
  ⟨58132,177147,29,24794916008474639164464,75557863725914323419136,false,111⟩,
  ⟨117181,177147,57,6397551434723764945601435,9671406556917033397649408,false,101⟩,
  ⟨176230,177147,4,38485414481451104312604953,38685626227668133590597632,true,120⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1697_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.split (.split (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.split (.leaf 6) (.leaf 7) (.leaf 8)) (.leaf 9)) (.split (.leaf 10) (.leaf 11) (.leaf 12)) (.leaf 13)) (.split (.split (.split (.leaf 14) (.leaf 15) (.leaf 16)) (.split (.leaf 17) (.leaf 18) (.leaf 19)) (.split (.leaf 20) (.leaf 21) (.leaf 22))) (.leaf 23) (.split (.leaf 24) (.leaf 25) (.leaf 26))) (.leaf 27)) (.leaf 28)) (.leaf 29) (.leaf 30)) (.split (.split (.leaf 31) (.split (.leaf 32) (.leaf 33) (.split (.split (.leaf 34) (.split (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.leaf 38) (.leaf 39)) (.leaf 40)) (.split (.leaf 41) (.leaf 42) (.leaf 43)) (.split (.leaf 44) (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.leaf 48)))) (.split (.split (.split (.leaf 49) (.leaf 50) (.leaf 51)) (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55)) (.split (.split (.split (.leaf 56) (.leaf 57) (.leaf 58)) (.leaf 59) (.leaf 60)) (.leaf 61) (.leaf 62)) (.leaf 63))) (.split (.split (.split (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.leaf 67) (.leaf 68)) (.split (.split (.leaf 69) (.leaf 70) (.leaf 71)) (.leaf 72) (.leaf 73)) (.leaf 74)) (.split (.split (.split (.leaf 75) (.leaf 76) (.leaf 77)) (.leaf 78) (.leaf 79)) (.split (.leaf 80) (.leaf 81) (.leaf 82)) (.split (.leaf 83) (.leaf 84) (.leaf 85))) (.leaf 86)) (.split (.leaf 87) (.split (.split (.split (.leaf 88) (.leaf 89) (.leaf 90)) (.leaf 91) (.leaf 92)) (.split (.leaf 93) (.leaf 94) (.split (.leaf 95) (.split (.leaf 96) (.leaf 97) (.leaf 98)) (.split (.split (.leaf 99) (.leaf 100) (.split (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.leaf 104) (.leaf 105))) (.leaf 106) (.split (.leaf 107) (.leaf 108) (.split (.leaf 109) (.leaf 110) (.leaf 111)))))) (.leaf 112)) (.leaf 113))) (.split (.split (.leaf 114) (.leaf 115) (.leaf 116)) (.split (.leaf 117) (.leaf 118) (.split (.leaf 119) (.leaf 120) (.leaf 121))) (.split (.split (.split (.leaf 122) (.leaf 123) (.leaf 124)) (.leaf 125) (.leaf 126)) (.split (.split (.split (.split (.leaf 127) (.leaf 128) (.leaf 129)) (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133)) (.split (.split (.leaf 134) (.leaf 135) (.leaf 136)) (.leaf 137) (.leaf 138)) (.leaf 139)) (.leaf 140) (.split (.leaf 141) (.leaf 142) (.leaf 143))) (.split (.split (.leaf 144) (.leaf 145) (.leaf 146)) (.split (.leaf 147) (.split (.leaf 148) (.leaf 149) (.leaf 150)) (.split (.leaf 151) (.leaf 152) (.leaf 153))) (.leaf 154)))))
theorem sector1697_2187 : Span 1697 2187 := section_paid cover1697_2187 paths (by decide +kernel)
private def cover1270_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 155) (.leaf 156) (.split (.split (.leaf 157) (.leaf 158) (.split (.leaf 159) (.split (.leaf 160) (.leaf 161) (.split (.leaf 162) (.leaf 163) (.leaf 164))) (.leaf 165))) (.leaf 166) (.split (.split (.leaf 167) (.split (.split (.leaf 168) (.leaf 169) (.leaf 170)) (.leaf 171) (.leaf 172)) (.leaf 173)) (.leaf 174) (.split (.leaf 175) (.leaf 176) (.leaf 177))))) (.split (.split (.split (.split (.leaf 178) (.split (.leaf 179) (.split (.leaf 180) (.leaf 181) (.leaf 182)) (.leaf 183)) (.leaf 184)) (.leaf 185) (.leaf 186)) (.leaf 187) (.split (.leaf 188) (.leaf 189) (.leaf 190))) (.split (.leaf 191) (.leaf 192) (.split (.split (.split (.leaf 193) (.leaf 194) (.leaf 195)) (.leaf 196) (.leaf 197)) (.split (.leaf 198) (.split (.split (.leaf 199) (.leaf 200) (.leaf 201)) (.leaf 202) (.leaf 203)) (.split (.leaf 204) (.split (.leaf 205) (.leaf 206) (.leaf 207)) (.leaf 208))) (.split (.leaf 209) (.leaf 210) (.leaf 211)))) (.split (.split (.split (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.leaf 215) (.leaf 216)) (.leaf 217) (.leaf 218)) (.split (.split (.leaf 219) (.leaf 220) (.leaf 221)) (.split (.leaf 222) (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.leaf 226)) (.split (.leaf 227) (.leaf 228) (.leaf 229))) (.leaf 230))) (.split (.split (.leaf 231) (.leaf 232) (.leaf 233)) (.split (.leaf 234) (.leaf 235) (.leaf 236)) (.split (.split (.split (.leaf 237) (.leaf 238) (.leaf 239)) (.leaf 240) (.split (.split (.leaf 241) (.leaf 242) (.leaf 243)) (.leaf 244) (.split (.split (.leaf 245) (.leaf 246) (.leaf 247)) (.leaf 248) (.split (.leaf 249) (.leaf 250) (.leaf 251))))) (.leaf 252) (.split (.leaf 253) (.leaf 254) (.leaf 255)))))
theorem sector1270_2187 : Span 1270 2187 := section_paid cover1270_2187 paths (by decide +kernel)
#print axioms sector1697_2187
end CollatzConjecture.Row314Shared32DirectPage0728
