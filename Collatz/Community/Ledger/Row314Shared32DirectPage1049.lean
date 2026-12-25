import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13Last32And33Prices
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C63
import Collatz.Community.Ledger.Row314Common34C67
import Collatz.Community.Ledger.Row314Common34C94
import Collatz.Community.Ledger.Row314Common34F14
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F31
import Collatz.Community.Ledger.Row314Exact30ComplementWallet049
import Collatz.Community.Ledger.Row314Exact30ComplementWallet050
import Collatz.Community.Ledger.Row314Exact30ComplementWallet063
import Collatz.Community.Ledger.Row314Exact30ComplementWallet190
import Collatz.Community.Ledger.Row314Exact30PositiveWallet012
import Collatz.Community.Ledger.Row314Exact62Wallet05
import Collatz.Community.Ledger.Row314Exact62Wallet10
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry006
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
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage1049
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p1 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p2 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p3 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p4 : Price := ⟨(5254654422454066,11399736556781568),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4577 k⟩
private def p5 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p6 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p7 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p8 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p9 : Price := ⟨(8263370386,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry937 k⟩
private def p10 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p11 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p12 : Price := ⟨(40008509074,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1071 k⟩
private def p13 : Price := ⟨(11017479826,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1073 k⟩
private def p14 : Price := ⟨(57231517330,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry188 k⟩
private def p15 : Price := ⟨(86222546578,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry288 k⟩
private def p16 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p17 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p18 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p19 : Price := ⟨(4034922130,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry359 k⟩
private def p20 : Price := ⟨(411043474,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry39 k⟩
private def p21 : Price := ⟨(38554198511410,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet624 k⟩
private def p22 : Price := ⟨(18762989211442,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet626 k⟩
private def p23 : Price := ⟨(58345407811378,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet625 k⟩
private def p24 : Price := ⟨(5242881682,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1193 k⟩
private def p25 : Price := ⟨(1619003026,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry432 k⟩
private def p26 : Price := ⟨(31052215954,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1549 k⟩
private def p27 : Price := ⟨(106480311058,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry43 k⟩
private def p28 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p29 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p30 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p31 : Price := ⟨(162079185516850,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1215 k⟩
private def p32 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p33 : Price := ⟨(104900134546,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1026 k⟩
private def p34 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p35 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p36 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p37 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p38 : Price := ⟨(1852272658,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry361 k⟩
private def p39 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p40 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p41 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p42 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p43 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p44 : Price := ⟨(900625065778,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet172 k⟩
private def p45 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p46 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p47 : Price := ⟨(14853440530,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1694 k⟩
private def p48 : Price := ⟨(137529935506,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2162 k⟩
private def p49 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p50 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p51 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p52 : Price := ⟨(28947876470578,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet130 k⟩
private def p53 : Price := ⟨(18155064185650,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet452 k⟩
private def p54 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p55 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p56 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p57 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p58 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p59 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p60 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p61 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p62 : Price := ⟨(2303249554,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry604 k⟩
private def p63 : Price := ⟨(21630602386,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1487 k⟩
private def p64 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p65 : Price := ⟨(110936277298,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet436 k⟩
private def p66 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p67 : Price := ⟨(10365650578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1067 k⟩
private def p68 : Price := ⟨(66895971634,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet527 k⟩
private def p69 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p70 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p71 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p72 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p73 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def p74 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p75 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p76 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p77 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p78 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p79 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p80 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p81 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p82 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p83 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p84 : Price := ⟨(109835439922,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet343 k⟩
private def p85 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p86 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p87 : Price := ⟨(131138378684722,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet249 k⟩
private def p88 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p89 : Price := ⟨(7276005010,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry992 k⟩
private def p90 : Price := ⟨(2444166802,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry416 k⟩
private def p91 : Price := ⟨(6068045458,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry443 k⟩
private def p92 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p93 : Price := ⟨(45051922,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry593 k⟩
private def p94 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p95 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p96 : Price := ⟨(14358211282,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry310 k⟩
private def p97 : Price := ⟨(401573170,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet111 k⟩
private def p98 : Price := ⟨(4057777810,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry218 k⟩
private def p99 : Price := ⟨(918496078354738,1266637395197952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray297 k⟩
private def p100 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p101 : Price := ⟨(3259967122,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry123 k⟩
private def p102 : Price := ⟨(6883845778,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry217 k⟩
private def p103 : Price := ⟨(24233924592946,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13Last32And33Prices.wallet136 k⟩
private def p104 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p105 : Price := ⟨(30782129554,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry613 k⟩
private def p106 : Price := ⟨(2415563340850,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet237 k⟩
private def p107 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p108 : Price := ⟨(4211451051171634,7599824371187712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet992 k⟩
private def p109 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p110 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p111 : Price := ⟨(13607242762546,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1525 k⟩
private def p112 : Price := ⟨(119093806738,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry174 k⟩
private def p113 : Price := ⟨(658769554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry52 k⟩
private def p114 : Price := ⟨(432277138,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry279 k⟩
private def p115 : Price := ⟨(12797789842,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry150 k⟩
private def p116 : Price := ⟨(7560515519794,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet120 k⟩
private def p117 : Price := ⟨(1715734162,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry304 k⟩
private def p118 : Price := ⟨(13891678354,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1180 k⟩
private def p119 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p120 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p121 : Price := ⟨(58700252818,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1007 k⟩
private def p122 : Price := ⟨(24159574162,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2019 k⟩
private def p123 : Price := ⟨(43486926994,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2020 k⟩
private def p124 : Price := ⟨(3134113426,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1006 k⟩
private def p125 : Price := ⟨(507774610,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry214 k⟩
private def p126 : Price := ⟨(40995676306,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry3035 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126]
private def entries : Array Entry := #[
  ⟨34,2187,0,604993294652176285096406,38685626227668133590597632,true,110⟩,
  ⟨763,6561,1,17166394598907751483,147573952589676412928,false,94⟩,
  ⟨2950,6561,2,66357712128799889126,147573952589676412928,false,99⟩,
  ⟨5137,6561,3,59161103185250317706224,75557863725914323419136,false,103⟩,
  ⟨1492,531441,4,12948881343443337,4611686018427387904,false,109⟩,
  ⟨178639,531441,5,812739489511544003648192,2417851639229258349412352,false,113⟩,
  ⟨355786,531441,6,25292031811270262293524,37778931862957161709568,false,95⟩,
  ⟨60541,177147,3,423074496366144739670873668,1237940039285380274899124224,false,117⟩,
  ⟨119590,177147,7,25504186283201237934486,37778931862957161709568,true,107⟩,
  ⟨21175,59049,8,3468204137303495070936505,9671406556917033397649408,true,118⟩,
  ⟨40858,59049,9,51055956443347978237,73786976294838206464,false,97⟩,
  ⟨8053,59049,10,5276010720843283930278861,38685626227668133590597632,false,119⟩,
  ⟨27736,531441,11,3850983400005622113,73786976294838206464,false,101⟩,
  ⟨204883,1594323,12,303430849759484703306,2361183241434822606848,false,101⟩,
  ⟨736324,1594323,13,1090491930237758905589,2361183241434822606848,false,101⟩,
  ⟨1267765,4782969,14,78231375446501379494,295147905179352825856,false,98⟩,
  ⟨2862088,4782969,15,176614010506285654779,295147905179352825856,false,98⟩,
  ⟨4456411,4782969,8,4613678121937397487810838303,4951760157141521099596496896,true,127⟩,
  ⟨382030,531441,16,53042300929897759756,73786976294838206464,false,95⟩,
  ⟨86785,4782969,17,350968183278194210191825,19342813113834066795298816,false,118⟩,
  ⟨1681108,4782969,2,108777160872899463604660606,309485009821345068724781056,false,120⟩,
  ⟨3275431,4782969,18,26492353851668477480782083,38685626227668133590597632,true,118⟩,
  ⟨618226,1594323,19,29298862973096112873730,75557863725914323419136,false,102⟩,
  ⟨1149667,1594323,20,54484817548400887346776,75557863725914323419136,false,102⟩,
  ⟨263932,1594323,21,6254113294779798279183,37778931862957161709568,false,116⟩,
  ⟨795373,1594323,22,18847090582432185515706,37778931862957161709568,false,116⟩,
  ⟨1326814,1594323,23,31440067870084572752228,37778931862957161709568,false,116⟩,
  ⟨441079,1594323,24,20903544781327854716048,75557863725914323419136,false,102⟩,
  ⟨972520,1594323,25,46089499356632629189094,75557863725914323419136,false,102⟩,
  ⟨1503961,1594323,26,34802467740203810380,36893488147419103232,true,91⟩,
  ⟨145834,531441,27,647938855785696042489,2361183241434822606848,false,103⟩,
  ⟨322981,531441,28,734719967367152765324535,1208925819614629174706176,false,107⟩,
  ⟨500128,1594323,29,194166654390959642776450470,618970019642690137449562112,false,115⟩,
  ⟨1031569,1594323,30,1564414040124438887732960,2417851639229258349412352,false,114⟩,
  ⟨1563010,1594323,31,72337786454290517299,73786976294838206464,false,111⟩,
  ⟨47419,59049,32,1988251405181143871403406071,2475880078570760549798248448,false,118⟩,
  ⟨14614,59049,33,18261744756753219808,73786976294838206464,false,97⟩,
  ⟨34297,59049,34,1404351398599042289825754,2417851639229258349412352,false,110⟩,
  ⟨53980,59049,3,2263349191689006154714349466,2475880078570760549798248448,false,118⟩,
  ⟨3679,59049,35,602602194513262953114051,9671406556917033397649408,false,112⟩,
  ⟨23362,59049,36,3826404380152274085663854,9671406556917033397649408,false,112⟩,
  ⟨43045,59049,37,7050206565791285218213656,9671406556917033397649408,false,112⟩,
  ⟨10240,177147,38,4265347602995808912,73786976294838206464,false,95⟩,
  ⟨69289,177147,39,236429364166179862394732,604462909807314587353088,false,105⟩,
  ⟨128338,4782969,5,1038025483303390952720796,38685626227668133590597632,false,117⟩,
  ⟨1722661,4782969,40,1741654278232429435365003,4835703278458516698824704,false,109⟩,
  ⟨3316984,4782969,40,3434040699957181441679260312,4951760157141521099596496896,false,119⟩,
  ⟨659779,1594323,1,8196754018542703302841151204,19807040628566084398385987584,false,121⟩,
  ⟨1191220,4782969,41,9866067263154265401535427306,39614081257132168796771975168,false,129⟩,
  ⟨2785543,4782969,42,22530040054230131836386147,38685626227668133590597632,true,110⟩,
  ⟨4379866,4782969,43,17712624398393088183292688,19342813113834066795298816,true,114⟩,
  ⟨305485,531441,32,42414547142575384339,73786976294838206464,false,93⟩,
  ⟨482632,531441,44,35132646834842607634885660,38685626227668133590597632,false,125⟩,
  ⟨29923,531441,45,531793089051498603499,9444732965739290427392,false,99⟩,
  ⟨207070,531441,46,3680037410964595412629,9444732965739290427392,false,99⟩,
  ⟨384217,531441,47,54626253863021537774083,75557863725914323419136,false,108⟩,
  ⟨88972,531441,48,49412745719454089787,295147905179352825856,false,99⟩,
  ⟨266119,531441,49,75671234958970042917439,151115727451828646838272,false,102⟩,
  ⟨443266,531441,50,126043144109579591863530,151115727451828646838272,false,102⟩,
  ⟨148021,177147,41,1010159092605528246881097,1208925819614629174706176,false,114⟩,
  ⟨49606,177147,51,338533637264067594266553,1208925819614629174706176,false,106⟩,
  ⟨108655,531441,52,30896204602872666076469,151115727451828646838272,false,117⟩,
  ⟨285802,1594323,53,211635712899693268287,1180591620717411303424,false,111⟩,
  ⟨817243,1594323,54,2538251236205208773818583758,4951760157141521099596496896,true,127⟩,
  ⟨1348684,4782969,3,1363554021892051586485668,4835703278458516698824704,false,109⟩,
  ⟨2943007,4782969,55,95214563670769828888339125,154742504910672534362390528,false,113⟩,
  ⟨4537330,4782969,42,2348726378255904112146179427,2475880078570760549798248448,true,116⟩,
  ⟨462949,4782969,56,3834293573796692374866443433,39614081257132168796771975168,false,124⟩,
  ⟨2057272,4782969,57,2129873415771760246723804922,4951760157141521099596496896,false,118⟩,
  ⟨3651595,4782969,58,14767422401636460728864475,19342813113834066795298816,false,119⟩,
  ⟨994390,4782969,59,1963581599693891741714,9444732965739290427392,false,101⟩,
  ⟨2588713,4782969,60,21440551910299878506765099063,39614081257132168796771975168,false,130⟩,
  ⟨4183036,4782969,42,264322247792642731519234,302231454903657293676544,true,103⟩,
  ⟨1525831,4782969,3,1579677842756035680101971934,4951760157141521099596496896,false,119⟩,
  ⟨3120154,4782969,61,48134692934203287660,73786976294838206464,true,96⟩,
  ⟨4714477,4782969,3,4997991711590792273748961121140,5070602400912917605986812821504,false,129⟩,
  ⟨167704,531441,42,48831325170083002769237563,154742504910672534362390528,true,112⟩,
  ⟨344851,1594323,0,261490000365383283567797,1208925819614629174706176,true,105⟩,
  ⟨876292,1594323,62,5191134949767653712004,9444732965739290427392,false,103⟩,
  ⟨1407733,1594323,63,8339379271680750521134,9444732965739290427392,false,103⟩,
  ⟨521998,1594323,42,3242517229024668992231067531,9903520314283042199192993792,true,118⟩,
  ⟨1053439,1594323,55,12780645834216828890550911,19342813113834066795298816,false,110⟩,
  ⟨1584880,4782969,64,25637666940659801540867326,77371252455336267181195264,false,125⟩,
  ⟨3179203,4782969,65,803563819152685790644777,1208925819614629174706176,true,114⟩,
  ⟨4773526,4782969,66,37704346636173818194171,37778931862957161709568,false,101⟩,
  ⟨16801,19683,8,2113385204433359647857387295,2475880078570760549798248448,true,126⟩,
  ⟨5866,19683,1,45037614251345717242602,151115727451828646838272,false,104⟩,
  ⟨12427,177147,67,165641533683950114909,2361183241434822606848,false,97⟩,
  ⟨71476,531441,68,19847971128379673274,147573952589676412928,false,100⟩,
  ⟨248623,1594323,69,6032745095344668533721904,38685626227668133590597632,false,119⟩,
  ⟨780064,1594323,55,37855907675801426127842297,77371252455336267181195264,false,112⟩,
  ⟨1311505,1594323,3,127292650321827030376481428,154742504910672534362390528,false,114⟩,
  ⟨425770,4782969,40,1721858001588336118409162,19342813113834066795298816,false,111⟩,
  ⟨2020093,4782969,70,8169462372866358383508773,19342813113834066795298816,false,116⟩,
  ⟨3614416,4782969,17,29234133488288761297216746,38685626227668133590597632,false,119⟩,
  ⟨957211,1594323,71,181455912125672353442604,302231454903657293676544,false,103⟩,
  ⟨1488652,1594323,72,282199730426891451334786,302231454903657293676544,false,103⟩,
  ⟨130525,531441,3,304045742645225895926389714,1237940039285380274899124224,false,117⟩,
  ⟨307672,531441,73,2733964624050214084215,4722366482869645213696,false,99⟩,
  ⟨484819,531441,74,551435108480865598564030,604462909807314587353088,false,105⟩,
  ⟨32110,59049,75,328700334471711884035953,604462909807314587353088,false,103⟩,
  ⟨51793,59049,76,530187971074150079820316,604462909807314587353088,false,103⟩,
  ⟨18988,59049,77,194375243403419753513045,604462909807314587353088,false,103⟩,
  ⟨38671,531441,74,87969528890190655399424,1208925819614629174706176,false,106⟩,
  ⟨215818,4782969,54,109098844910014899326254,2417851639229258349412352,true,116⟩,
  ⟨1810141,4782969,78,14640790261116282919419297,38685626227668133590597632,false,120⟩,
  ⟨3404464,4782969,2,3524607872470057913551168967,4951760157141521099596496896,false,124⟩,
  ⟨747259,1594323,5,70827942571237342569763,151115727451828646838272,false,109⟩,
  ⟨1278700,1594323,74,3878395255099100528507335,4835703278458516698824704,false,108⟩,
  ⟨392965,531441,8,111740009412492929817108,151115727451828646838272,true,112⟩,
  ⟨97720,531441,8,444589239916965571844655,2417851639229258349412352,true,116⟩,
  ⟨274867,531441,29,19539684161354974296595,37778931862957161709568,false,101⟩,
  ⟨452014,4782969,79,1871863200641907951497257881,19807040628566084398385987584,false,126⟩,
  ⟨2046337,4782969,3,2118552519207650687739818334,4951760157141521099596496896,false,119⟩,
  ⟨3640660,4782969,43,58892800597731631056333040,77371252455336267181195264,true,116⟩,
  ⟨983455,1594323,0,95452628735268895734014258,154742504910672534362390528,true,112⟩,
  ⟨1514896,4782969,2,196044618273990765139748216,618970019642690137449562112,false,121⟩,
  ⟨3109219,4782969,5,12573998692340233675716734,19342813113834066795298816,false,116⟩,
  ⟨4703542,4782969,56,148606273934517624537627,151115727451828646838272,false,106⟩,
  ⟨156769,531441,80,178309855513387458222620,604462909807314587353088,false,114⟩,
  ⟨333916,4782969,2,172850058634046875423621813,2475880078570760549798248448,false,123⟩,
  ⟨1928239,4782969,42,62383963634852107834773187,154742504910672534362390528,true,112⟩,
  ⟨3522562,4782969,3,933599630172784934548029834098,1267650600228229401496703205376,false,127⟩,
  ⟨865357,4782969,58,6999185080342330605227172,38685626227668133590597632,false,120⟩,
  ⟨2459680,4782969,81,19894393822898375135426382,38685626227668133590597632,false,118⟩,
  ⟨4054003,4782969,3,16788276513512662868800304626,19807040628566084398385987584,false,121⟩,
  ⟨1396798,1594323,82,542284223737328581534091648,618970019642690137449562112,false,123⟩,
  ⟨511063,531441,28,1162570257436527699582691,1208925819614629174706176,false,107⟩,
  ⟨58354,59049,83,597350516608296145081770,604462909807314587353088,false,103⟩,
  ⟨4880,59049,84,399654661879718718598431,4835703278458516698824704,false,116⟩,
  ⟨24563,4782969,32,1627522443703313120166023710,316912650057057350374175801344,false,125⟩,
  ⟨1618886,4782969,3,838008378615018983684047338,2475880078570760549798248448,false,118⟩,
  ⟨3213209,4782969,34,1663301738138605833616796637,2475880078570760549798248448,false,120⟩,
  ⟨556004,4782969,41,8783349780251904817571,75557863725914323419136,false,110⟩,
  ⟨2150327,4782969,85,1087017739377813737299768,2417851639229258349412352,true,114⟩,
  ⟨3744650,4782969,0,31014392394343489870843411638,39614081257132168796771975168,true,120⟩,
  ⟨1087445,4782969,86,2198869500418580860832542,9671406556917033397649408,false,115⟩,
  ⟨2681768,4782969,5,43381373488460735947058215,77371252455336267181195264,false,118⟩,
  ⟨4276091,4782969,42,17707978489234643201909040471,19807040628566084398385987584,true,119⟩,
  ⟨201710,4782969,8,203934143087342893596879,4835703278458516698824704,true,117⟩,
  ⟨1796033,4782969,82,226979404488356057483972,604462909807314587353088,false,113⟩,
  ⟨3390356,4782969,32,54843781259621664418346402,77371252455336267181195264,false,113⟩,
  ⟨733151,1594323,0,69490735065047945220797,151115727451828646838272,true,102⟩,
  ⟨1264592,1594323,87,59931322107828747083444,75557863725914323419136,true,121⟩,
  ⟨378857,1594323,3,73542578786252620984458738,309485009821345068724781056,false,115⟩,
  ⟨910298,4782969,8,920334628784900923052354,4835703278458516698824704,true,117⟩,
  ⟨2504621,4782969,8,2532235721604406489327284,4835703278458516698824704,true,117⟩,
  ⟨4098944,4782969,70,1036034203605978013900548,1208925819614629174706176,false,112⟩,
  ⟨1441739,1594323,36,17491619916696833341728278,19342813113834066795298816,false,113⟩,
  ⟨83612,177147,0,142651229857452937160374,302231454903657293676544,true,103⟩,
  ⟨142661,4782969,3,144234102612546391142234,4835703278458516698824704,false,109⟩,
  ⟨1736984,4782969,34,224785305015302650549394069,618970019642690137449562112,false,118⟩,
  ⟨3331307,4782969,66,421004536031444690461502,604462909807314587353088,false,105⟩,
  ⟨674102,1594323,3,16356827205257157917612530,38685626227668133590597632,false,112⟩,
  ⟨1205543,1594323,3,7313008986953300611953044,9671406556917033397649408,false,110⟩,
  ⟨319808,1594323,74,242500668027701923879600,1208925819614629174706176,false,106⟩,
  ⟨851249,1594323,88,82620920477770024377385650,154742504910672534362390528,false,121⟩,
  ⟨1382690,1594323,89,511939069549538431160,590295810358705651712,false,96⟩,
  ⟨496955,1594323,90,183996952683590846876,590295810358705651712,false,96⟩,
  ⟨1028396,1594323,8,6388130056608730693396338591,9903520314283042199192993792,true,128⟩,
  ⟨1559837,1594323,91,577527492922727948017,590295810358705651712,false,96⟩,
  ⟨44246,59049,42,115950619120599355236742147,154742504910672534362390528,true,112⟩,
  ⟨11441,59049,43,3659980570909715783944,18889465931478580854784,true,104⟩,
  ⟨31124,531441,40,141603117720688489275828,2417851639229258349412352,false,108⟩,
  ⟨208271,531441,8,947553664130441272413183,2417851639229258349412352,true,116⟩,
  ⟨385418,1594323,0,1197058874395439141922632022,4951760157141521099596496896,true,117⟩,
  ⟨916859,1594323,92,88988924795081651305879080,154742504910672534362390528,false,109⟩,
  ⟨1448300,1594323,93,137275156020806474049488,151115727451828646838272,false,105⟩,
  ⟨90173,531441,41,1602551952567471680943,9444732965739290427392,false,107⟩,
  ⟨267320,531441,94,4750796274480568490074,9444732965739290427392,false,104⟩,
  ⟨444467,4782969,36,56170955352132731016568,604462909807314587353088,false,108⟩,
  ⟨2038790,4782969,37,257658591954570926800930,604462909807314587353088,false,108⟩,
  ⟨3633113,4782969,66,14692679313824291922729325,19342813113834066795298816,false,110⟩,
  ⟨975908,4782969,55,1010348039260395899109579033,4951760157141521099596496896,false,118⟩,
  ⟨2570231,4782969,95,649642274977433984124775,1208925819614629174706176,false,113⟩,
  ⟨4164554,4782969,56,2105235096364620751386990,2417851639229258349412352,false,110⟩,
  ⟨1507349,1594323,96,4464751087978707692330,4722366482869645213696,false,102⟩,
  ⟨149222,177147,97,3977950089807755925980,4722366482869645213696,true,99⟩,
  ⟨50807,59049,3,2080378605895949186619914,2417851639229258349412352,false,108⟩,
  ⟨18002,4782969,3,4659375061099633028050266,1237940039285380274899124224,false,117⟩,
  ⟨1612325,4782969,79,53415175017330311423286472510,158456325028528675187087900672,false,129⟩,
  ⟨3206648,4782969,57,212467900053679739637964736630,316912650057057350374175801344,false,124⟩,
  ⟨549443,4782969,29,284416536630061549366998232,2475880078570760549798248448,false,117⟩,
  ⟨2143766,4782969,28,270925267615636816235294,604462909807314587353088,false,106⟩,
  ⟨3738089,4782969,95,60468851739913601538516158,77371252455336267181195264,false,119⟩,
  ⟨1080884,1594323,0,26856687510620343968540795350,39614081257132168796771975168,true,120⟩,
  ⟨195149,531441,98,1734089108702431191324,4722366482869645213696,false,97⟩,
  ⟨372296,1594323,99,68921068117895408247,295147905179352825856,true,115⟩,
  ⟨903737,1594323,3,85659496026971997968925,151115727451828646838272,false,104⟩,
  ⟨1435178,4782969,100,11335950431465128909584,37778931862957161709568,false,107⟩,
  ⟨3029501,4782969,92,382862843505880258337718,604462909807314587353088,true,101⟩,
  ⟨4623824,4782969,0,1254883100733563149003807377087830,1298074214633706907132624082305024,true,135⟩,
  ⟨77051,1594323,101,28528097280474955067,590295810358705651712,false,96⟩,
  ⟨608492,1594323,3,472474436029736037935679898,1237940039285380274899124224,false,117⟩,
  ⟨1139933,1594323,102,422058637519612056208,590295810358705651712,false,96⟩,
  ⟨254198,531441,103,1129398247843973663090,2361183241434822606848,false,114⟩,
  ⟨431345,531441,66,2009553256654829377681329906,2475880078570760549798248448,false,117⟩,
  ⟨136100,1594323,104,211354774705172653708915811,2475880078570760549798248448,false,123⟩,
  ⟨667541,4782969,1,674901129055181968516671,4835703278458516698824704,false,109⟩,
  ⟨2261864,4782969,57,1170842737599840017813304422,2475880078570760549798248448,false,117⟩,
  ⟨3856187,4782969,2,998068048561713433873026814,1237940039285380274899124224,false,122⟩,
  ⟨1198982,1594323,105,221960722655337614247,295147905179352825856,false,101⟩,
  ⟨313247,4782969,11,20268856717209789042492842,309485009821345068724781056,false,123⟩,
  ⟨1907570,4782969,41,61715263328829072642042159,154742504910672534362390528,false,121⟩,
  ⟨3501893,4782969,57,113296098299053250762840170,154742504910672534362390528,false,113⟩,
  ⟨844688,1594323,106,78186149641074048695,147573952589676412928,false,108⟩,
  ⟨1376129,1594323,3,2086952422129109996958330,2417851639229258349412352,false,108⟩,
  ⟨490394,1594323,3,11899224183139019067667058,38685626227668133590597632,false,112⟩,
  ⟨1021835,4782969,0,2066202743807921966488925,9671406556917033397649408,true,108⟩,
  ⟨2616158,4782969,8,20664081755652082418119,37778931862957161709568,true,110⟩,
  ⟨4210481,4782969,59,136220913841375107705416544,154742504910672534362390528,true,115⟩,
  ⟨1553276,1594323,107,37689641668251108128066359,38685626227668133590597632,false,119⟩,
  ⟨37685,1594323,108,3488223021608210052,147573952589676412928,false,115⟩,
  ⟨569126,1594323,109,105359081103000695389,295147905179352825856,false,88⟩,
  ⟨1100567,1594323,1,3338104277611068959551896,4835703278458516698824704,false,109⟩,
  ⟨214832,531441,6,119311973189433535599,295147905179352825856,false,88⟩,
  ⟨391979,4782969,0,405812162736945449364602070,4951760157141521099596496896,true,117⟩,
  ⟨1986302,4782969,60,2008202032992303856670012,4835703278458516698824704,false,117⟩,
  ⟨3580625,4782969,3,1767628479400297569797,2361183241434822606848,false,98⟩,
  ⟨923420,4782969,79,29875241742270937999576094,154742504910672534362390528,false,119⟩,
  ⟨2517743,4782969,3,2606594454799843715851935764,4951760157141521099596496896,false,119⟩,
  ⟨4112066,4782969,94,519675436260622243129568,604462909807314587353088,false,110⟩,
  ⟨1454861,4782969,110,91931354294945958411149,302231454903657293676544,true,108⟩,
  ⟨3049184,4782969,8,3156790027815568282473766035,4951760157141521099596496896,true,127⟩,
  ⟨4643507,4782969,0,75115261669730343474051030,77371252455336267181195264,true,111⟩,
  ⟨96734,531441,1,13753228752958468798399,75557863725914323419136,false,103⟩,
  ⟨273881,531441,5,623026933252211892343204,1208925819614629174706176,false,112⟩,
  ⟨451028,4782969,3,456000980647594792849742,4835703278458516698824704,false,109⟩,
  ⟨2045351,4782969,3,135522030286739889135592929246,316912650057057350374175801344,false,125⟩,
  ⟨3639674,4782969,3,1884059221138742233804566932,2475880078570760549798248448,false,118⟩,
  ⟨982469,1594323,0,186244002172643121551501,302231454903657293676544,true,103⟩,
  ⟨1513910,4782969,8,25077378403433379217948909463,79228162514264337593543950336,true,131⟩,
  ⟨3108233,4782969,3,100560089664429996905853300,154742504910672534362390528,false,114⟩,
  ⟨4702556,4782969,8,1217127397077233400213201299,1237940039285380274899124224,true,125⟩,
  ⟨155783,531441,1,88594187778906907824346,302231454903657293676544,false,105⟩,
  ⟨332930,1594323,111,7889083586671916904855,37778931862957161709568,false,117⟩,
  ⟨864371,1594323,0,42953994926710963078699167702,79228162514264337593543950336,false,121⟩,
  ⟨1395812,1594323,112,516797471280885802779,590295810358705651712,true,100⟩,
  ⟨510077,531441,69,290081824381345103608709,302231454903657293676544,false,112⟩,
  ⟨57368,531441,113,16312699916892593386566,151115727451828646838272,false,100⟩,
  ⟨234515,531441,114,66684609067502142332657,151115727451828646838272,false,100⟩,
  ⟨411662,531441,115,234113036436223382557492,302231454903657293676544,false,106⟩,
  ⟨116417,4782969,8,7532848082586535185506004,309485009821345068724781056,true,123⟩,
  ⟨1710740,4782969,34,1729601844109920178548418,4835703278458516698824704,false,111⟩,
  ⟨3305063,4782969,28,52210983389522277262864,75557863725914323419136,true,103⟩,
  ⟨647858,1594323,116,59967143148521405123,147573952589676412928,false,107⟩,
  ⟨1179299,1594323,117,111778263734695467792824,151115727451828646838272,false,100⟩,
  ⟨293564,1594323,118,54345862923853293390,295147905179352825856,true,96⟩,
  ⟨825005,1594323,119,152728497983637568674,295147905179352825856,false,88⟩,
  ⟨1356446,1594323,120,251111133043421843961,295147905179352825856,true,94⟩,
  ⟨470711,1594323,121,89231436401098805062739,302231454903657293676544,false,106⟩,
  ⟨1002152,1594323,122,185522709670232327104,295147905179352825856,false,99⟩,
  ⟨1533593,1594323,123,283905344730016602389,295147905179352825856,false,99⟩,
  ⟨175466,531441,124,99787945367931252034584,302231454903657293676544,false,106⟩,
  ⟨352613,531441,125,100265881834575174963384,151115727451828646838272,false,100⟩,
  ⟨529760,531441,126,75318895492592361954737,75557863725914323419136,true,107⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover34_729 : Row314OriginalTernaryCover.Cover := (.split (.leaf 0) (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.split (.split (.split (.split (.split (.leaf 4) (.leaf 5) (.leaf 6)) (.leaf 7) (.leaf 8)) (.leaf 9) (.leaf 10)) (.split (.leaf 11) (.split (.split (.leaf 12) (.split (.leaf 13) (.leaf 14) (.split (.leaf 15) (.leaf 16) (.leaf 17))) (.leaf 18)) (.split (.split (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.leaf 22) (.leaf 23)) (.split (.leaf 24) (.leaf 25) (.leaf 26)) (.split (.leaf 27) (.leaf 28) (.leaf 29))) (.split (.leaf 30) (.leaf 31) (.split (.leaf 32) (.leaf 33) (.leaf 34)))) (.leaf 35)) (.split (.leaf 36) (.leaf 37) (.leaf 38))) (.split (.split (.leaf 39) (.leaf 40) (.leaf 41)) (.split (.split (.leaf 42) (.leaf 43) (.split (.split (.split (.leaf 44) (.leaf 45) (.leaf 46)) (.leaf 47) (.split (.leaf 48) (.leaf 49) (.leaf 50))) (.leaf 51) (.leaf 52))) (.split (.split (.leaf 53) (.leaf 54) (.leaf 55)) (.split (.leaf 56) (.leaf 57) (.leaf 58)) (.leaf 59)) (.split (.leaf 60) (.split (.leaf 61) (.split (.leaf 62) (.leaf 63) (.split (.leaf 64) (.leaf 65) (.leaf 66))) (.split (.split (.leaf 67) (.leaf 68) (.leaf 69)) (.split (.leaf 70) (.leaf 71) (.leaf 72)) (.split (.leaf 73) (.leaf 74) (.leaf 75)))) (.split (.leaf 76) (.split (.leaf 77) (.leaf 78) (.leaf 79)) (.split (.leaf 80) (.leaf 81) (.split (.leaf 82) (.leaf 83) (.leaf 84)))))) (.leaf 85)) (.split (.leaf 86) (.split (.split (.leaf 87) (.split (.leaf 88) (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.split (.split (.leaf 92) (.leaf 93) (.leaf 94)) (.leaf 95) (.leaf 96))) (.split (.leaf 97) (.leaf 98) (.leaf 99))) (.leaf 100) (.leaf 101)) (.split (.leaf 102) (.split (.split (.leaf 103) (.split (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.leaf 107) (.leaf 108)) (.leaf 109)) (.split (.leaf 110) (.leaf 111) (.split (.split (.leaf 112) (.leaf 113) (.leaf 114)) (.leaf 115) (.split (.leaf 116) (.leaf 117) (.leaf 118)))) (.split (.leaf 119) (.split (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.split (.leaf 123) (.leaf 124) (.leaf 125)) (.leaf 126)) (.leaf 127))) (.leaf 128)))))
theorem sector34_729 : Span 34 729 := section_paid cover34_729 paths (by decide +kernel)
private def cover4880_6561 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 129) (.split (.split (.split (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.split (.leaf 133) (.leaf 134) (.leaf 135)) (.split (.leaf 136) (.leaf 137) (.leaf 138))) (.split (.split (.leaf 139) (.leaf 140) (.leaf 141)) (.leaf 142) (.leaf 143)) (.split (.leaf 144) (.split (.leaf 145) (.leaf 146) (.leaf 147)) (.leaf 148))) (.leaf 149) (.split (.split (.split (.leaf 150) (.leaf 151) (.leaf 152)) (.leaf 153) (.leaf 154)) (.split (.leaf 155) (.leaf 156) (.leaf 157)) (.split (.leaf 158) (.leaf 159) (.leaf 160)))) (.leaf 161)) (.split (.leaf 162) (.split (.split (.leaf 163) (.leaf 164) (.split (.leaf 165) (.leaf 166) (.leaf 167))) (.split (.leaf 168) (.leaf 169) (.split (.split (.leaf 170) (.leaf 171) (.leaf 172)) (.split (.leaf 173) (.leaf 174) (.leaf 175)) (.leaf 176))) (.leaf 177)) (.leaf 178)) (.split (.split (.split (.split (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.leaf 185)) (.leaf 186) (.split (.leaf 187) (.leaf 188) (.split (.leaf 189) (.leaf 190) (.leaf 191)))) (.split (.split (.leaf 192) (.leaf 193) (.leaf 194)) (.leaf 195) (.leaf 196)) (.split (.split (.leaf 197) (.split (.leaf 198) (.leaf 199) (.leaf 200)) (.leaf 201)) (.split (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.leaf 205) (.leaf 206)) (.split (.leaf 207) (.split (.leaf 208) (.leaf 209) (.leaf 210)) (.leaf 211)))) (.split (.split (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.leaf 215) (.split (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.split (.leaf 219) (.leaf 220) (.leaf 221)) (.split (.leaf 222) (.leaf 223) (.leaf 224)))) (.split (.leaf 225) (.leaf 226) (.split (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.leaf 230) (.split (.leaf 231) (.leaf 232) (.leaf 233)))) (.split (.leaf 234) (.split (.leaf 235) (.leaf 236) (.leaf 237)) (.leaf 238))) (.split (.split (.leaf 239) (.leaf 240) (.leaf 241)) (.split (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.leaf 246)) (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.split (.leaf 250) (.leaf 251) (.leaf 252))) (.split (.leaf 253) (.leaf 254) (.leaf 255)))))
theorem sector4880_6561 : Span 4880 6561 := section_paid cover4880_6561 paths (by decide +kernel)
#print axioms sector34_729
end CollatzConjecture.Row314Shared32DirectPage1049
