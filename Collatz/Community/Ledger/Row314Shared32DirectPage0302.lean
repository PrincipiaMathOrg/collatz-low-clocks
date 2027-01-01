import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C25
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C50
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C60
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C63
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C82
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34C91
import Collatz.Community.Ledger.Row314Common34F1
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F31
import Collatz.Community.Ledger.Row314Common34F45
import Collatz.Community.Ledger.Row314Exact30ComplementWallet010
import Collatz.Community.Ledger.Row314Exact30ComplementWallet070
import Collatz.Community.Ledger.Row314Exact30ComplementWallet121
import Collatz.Community.Ledger.Row314Exact30ComplementWallet132
import Collatz.Community.Ledger.Row314Exact30ComplementWallet145
import Collatz.Community.Ledger.Row314Exact30ComplementWallet183
import Collatz.Community.Ledger.Row314Exact30PositiveWallet004
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Carry025
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor019
import Collatz.Community.Ledger.Row314Shared54Floor023

namespace CollatzConjecture.Row314Shared32DirectPage0302
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p1 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p2 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p3 : Price := ⟨(447096466,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry216 k⟩
private def p4 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p5 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p6 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p7 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p8 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p9 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p10 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p11 : Price := ⟨(430621376914,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry207 k⟩
private def p12 : Price := ⟨(446905810,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry475 k⟩
private def p13 : Price := ⟨(161474098834,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1230 k⟩
private def p14 : Price := ⟨(103492040338,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1979 k⟩
private def p15 : Price := ⟨(6595367122,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry848 k⟩
private def p16 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p17 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p18 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p19 : Price := ⟨(16518952594,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1980 k⟩
private def p20 : Price := ⟨(45509981842,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry817 k⟩
private def p21 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p22 : Price := ⟨(26182629010,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry175 k⟩
private def p23 : Price := ⟨(142146746002,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2016 k⟩
private def p24 : Price := ⟨(18108213778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry313 k⟩
private def p25 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p26 : Price := ⟨(67167630226,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2920 k⟩
private def p27 : Price := ⟨(297576082,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry206 k⟩
private def p28 : Price := ⟨(524068498,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry209 k⟩
private def p29 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p30 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p31 : Price := ⟨(324320936338,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry105 k⟩
private def p32 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p33 : Price := ⟨(8097596722,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet563 k⟩
private def p34 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p35 : Price := ⟨(1773463186,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1269 k⟩
private def p36 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p37 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p38 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p39 : Price := ⟨(1018488466,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry310 k⟩
private def p40 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p41 : Price := ⟨(716498578,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry387 k⟩
private def p42 : Price := ⟨(1169483410,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry386 k⟩
private def p43 : Price := ⟨(369337618,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry481 k⟩
private def p44 : Price := ⟨(79191909010,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2640 k⟩
private def p45 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p46 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p47 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p48 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p49 : Price := ⟨(10058197906,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry112 k⟩
private def p50 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p51 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p52 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p53 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p54 : Price := ⟨(12944566162,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4392 k⟩
private def p55 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p56 : Price := ⟨(11000483218,18345885696),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2111 k⟩
private def p57 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p58 : Price := ⟨(536323474,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1055 k⟩
private def p59 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p60 : Price := ⟨(6470634898,18345885696),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3175 k⟩
private def p61 : Price := ⟨(12585930130,18345885696),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3483 k⟩
private def p62 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p63 : Price := ⟨(146617821086770,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1697 k⟩
private def p64 : Price := ⟨(75374160274,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry243 k⟩
private def p65 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p66 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p67 : Price := ⟨(94756924306,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2364 k⟩
private def p68 : Price := ⟨(17447512978,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1617 k⟩
private def p69 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p70 : Price := ⟨(7343216317234,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet605 k⟩
private def p71 : Price := ⟨(4594479634,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry165 k⟩
private def p72 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p73 : Price := ⟨(4730413962034,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet466 k⟩
private def p74 : Price := ⟨(8839201330,173946175488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet205 k⟩
private def p75 : Price := ⟨(2256512799538,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet467 k⟩
private def p76 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p77 : Price := ⟨(38842020370,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1922 k⟩
private def p78 : Price := ⟨(28760910130,695784701952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet283 k⟩
private def p79 : Price := ⟨(1852272658,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry361 k⟩
private def p80 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p81 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p82 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p83 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p84 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p85 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p86 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p87 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p88 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p89 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p90 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p91 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p92 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p93 : Price := ⟨(4310198866,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry156 k⟩
private def p94 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p95 : Price := ⟨(4448536210,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry108 k⟩
private def p96 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p97 : Price := ⟨(1315980946,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry304 k⟩
private def p98 : Price := ⟨(3127920274,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry305 k⟩
private def p99 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p100 : Price := ⟨(76126043026,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1779 k⟩
private def p101 : Price := ⟨(1919960722,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry609 k⟩
private def p102 : Price := ⟨(494380306,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry84 k⟩
private def p103 : Price := ⟨(3731900050,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1791 k⟩
private def p104 : Price := ⟨(220604050,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry122 k⟩
private def p105 : Price := ⟨(108021394,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry541 k⟩
private def p106 : Price := ⟨(16716800818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet111 k⟩
private def p107 : Price := ⟨(73605252754,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry124 k⟩
private def p108 : Price := ⟨(46932946642,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry285 k⟩
private def p109 : Price := ⟨(9252823841074,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet572 k⟩
private def p110 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p111 : Price := ⟨(40573585810,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2919 k⟩
private def p112 : Price := ⟨(995730706,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry460 k⟩
private def p113 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p114 : Price := ⟨(5383226386,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry506 k⟩
private def p115 : Price := ⟨(304993583506,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry326 k⟩
private def p116 : Price := ⟨(2744478226,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry330 k⟩
private def p117 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p118 : Price := ⟨(28970190226,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry41 k⟩
private def p119 : Price := ⟨(131314695058,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray245 k⟩
private def p120 : Price := ⟨(28024350672178,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray113 k⟩
private def p121 : Price := ⟨(345130916914,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1457 k⟩
private def p122 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p123 : Price := ⟨(85268089234,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 k⟩
private def p124 : Price := ⟨(53980736914,146767085568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2920 k⟩
private def p125 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p126 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p127 : Price := ⟨(27527500819390258,30399297484750848),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1003 k⟩
private def p128 : Price := ⟨(4845318706,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet221 k⟩
private def p129 : Price := ⟨(39168953362,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry223 k⟩
private def p130 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p131 : Price := ⟨(47301471866674,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet48 k⟩
private def p132 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p133 : Price := ⟨(70350603922,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1340 k⟩
private def p134 : Price := ⟨(12368545426,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1341 k⟩
private def p135 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p136 : Price := ⟨(3029483314,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136]
private def entries : Array Entry := #[
  ⟨768,59049,0,8052531283920193626725666,618970019642690137449562112,false,116⟩,
  ⟨20451,177147,0,2180744132129078227841,18889465931478580854784,false,101⟩,
  ⟨79500,177147,1,2170171590644549592602843,4835703278458516698824704,false,113⟩,
  ⟨138549,177147,0,15128290733856220635510804,19342813113834066795298816,false,111⟩,
  ⟨40134,531441,2,46744356782857068732569226,618970019642690137449562112,false,121⟩,
  ⟨217281,531441,3,123568211261598525984253,302231454903657293676544,false,101⟩,
  ⟨394428,531441,4,1794496236502540991011499,2417851639229258349412352,false,112⟩,
  ⟨99183,177147,0,5414943909835436229386970,9671406556917033397649408,false,110⟩,
  ⟨158232,531441,5,92146625018394105194012479,309485009821345068724781056,true,113⟩,
  ⟨335379,531441,6,3051692108731913459931360,4835703278458516698824704,false,116⟩,
  ⟨512526,1594323,7,99489988299763605892399950,309485009821345068724781056,true,120⟩,
  ⟨1043967,1594323,8,810606632960847848535975607,1237940039285380274899124224,false,124⟩,
  ⟨1575408,1594323,9,611626656361320636751175479,618970019642690137449562112,false,123⟩,
  ⟨7329,59049,10,9603372238860720556808647,77371252455336267181195264,false,118⟩,
  ⟨27012,59049,11,33754148220036325088,73786976294838206464,false,96⟩,
  ⟨46695,59049,12,933596911759718302575,1180591620717411303424,false,96⟩,
  ⟨13890,531441,5,2022242007470157434474778,77371252455336267181195264,true,111⟩,
  ⟨191037,531441,13,1697550017857803130790,4722366482869645213696,true,102⟩,
  ⟨368184,531441,10,13400769244423583888817961,19342813113834066795298816,false,116⟩,
  ⟨72939,531441,14,648135243886770861080,4722366482869645213696,true,102⟩,
  ⟨250086,1594323,15,740752468281106421881,4722366482869645213696,false,100⟩,
  ⟨781527,4782969,16,809107326409167715765578879,4951760157141521099596496896,true,127⟩,
  ⟨2375850,4782969,16,153730877841021338476942335,309485009821345068724781056,true,123⟩,
  ⟨3970173,4782969,17,32111568472683711839816750,38685626227668133590597632,true,110⟩,
  ⟨1312968,1594323,18,995583178289716027139191,1208925819614629174706176,false,107⟩,
  ⟨427233,531441,19,3796379565799867670211,4722366482869645213696,true,102⟩,
  ⟨131988,177147,20,3518527892616860987806,4722366482869645213696,true,102⟩,
  ⟨33573,177147,21,3579963830757121254122,18889465931478580854784,false,113⟩,
  ⟨92622,177147,22,2469113118645828718096,4722366482869645213696,true,102⟩,
  ⟨151671,531441,23,1347745093200792374220,4722366482869645213696,true,102⟩,
  ⟨328818,531441,24,1460933627078670389392,2361183241434822606848,false,102⟩,
  ⟨505965,531441,5,17983957660455556733403,18889465931478580854784,true,99⟩,
  ⟨53256,59049,0,34890506518727797515536330,38685626227668133590597632,false,112⟩,
  ⟨2955,177147,25,645361392213376053527128,38685626227668133590597632,true,111⟩,
  ⟨62004,531441,26,8608862644684741073,73786976294838206464,false,100⟩,
  ⟨239151,1594323,27,181340959591797063105289,1208925819614629174706176,false,103⟩,
  ⟨770592,1594323,28,584316232796673454674014,1208925819614629174706176,false,103⟩,
  ⟨1302033,1594323,29,7713214890637108173771,9444732965739290427392,false,102⟩,
  ⟨416298,531441,30,15151970431684281294153600,19342813113834066795298816,true,114⟩,
  ⟨121053,177147,5,26435778877325465113925859,38685626227668133590597632,false,110⟩,
  ⟨22638,59049,31,28288446272270532017,73786976294838206464,false,96⟩,
  ⟨42321,531441,32,1504258987725272201657,18889465931478580854784,false,103⟩,
  ⟨219468,1594323,33,81257787828661102290,590295810358705651712,false,99⟩,
  ⟨750909,1594323,34,2277564890711897316241447,4835703278458516698824704,false,107⟩,
  ⟨1282350,1594323,35,243091623970712680157271,302231454903657293676544,true,102⟩,
  ⟨396615,531441,36,112777890203021275505453,151115727451828646838272,false,101⟩,
  ⟨101370,531441,37,29516501284186822582923301,154742504910672534362390528,false,105⟩,
  ⟨278517,531441,38,81097336254411000703720144,154742504910672534362390528,false,105⟩,
  ⟨455664,531441,39,259137053173115583641634,302231454903657293676544,true,102⟩,
  ⟨160419,531441,40,45615344668875210243999,151115727451828646838272,false,101⟩,
  ⟨337566,531441,41,191974507638969518380180,302231454903657293676544,true,102⟩,
  ⟨514713,531441,42,292718325940188616272361,302231454903657293676544,true,102⟩,
  ⟨9516,531441,43,86590098483687171351465,4835703278458516698824704,false,109⟩,
  ⟨186663,1594323,44,2211577072009365543784,18889465931478580854784,false,108⟩,
  ⟨718104,1594323,45,1115169189505998410487669140,2475880078570760549798248448,false,126⟩,
  ⟨1249545,4782969,46,77107053956571629064,295147905179352825856,false,97⟩,
  ⟨2843868,4782969,29,175489689016355904349,295147905179352825856,false,97⟩,
  ⟨4438191,4782969,47,273872324076140179634,295147905179352825856,false,97⟩,
  ⟨363810,1594323,48,4413856378830264405201872,19342813113834066795298816,true,111⟩,
  ⟨895251,1594323,49,84855162110220989611730,151115727451828646838272,false,108⟩,
  ⟨1426692,4782969,0,1477040223691631695820892658,4951760157141521099596496896,false,119⟩,
  ⟨3021015,14348907,50,63631733047257596754687,302231454903657293676544,false,104⟩,
  ⟨7803984,14348907,51,10520035286302508457399573,19342813113834066795298816,false,109⟩,
  ⟨12586953,14348907,52,265119369649695792539049,302231454903657293676544,true,113⟩,
  ⟨4615338,4782969,17,4778213661785979095551890262,4951760157141521099596496896,true,117⟩,
  ⟨68565,4782969,17,35492435214612235004770774,2475880078570760549798248448,true,116⟩,
  ⟨1662888,4782969,0,3443143178952796339750080882,9903520314283042199192993792,false,120⟩,
  ⟨3257211,4782969,53,215818131745508599663394527373,316912650057057350374175801344,false,132⟩,
  ⟨600006,4782969,25,37913845425106752724082,302231454903657293676544,true,104⟩,
  ⟨2194329,4782969,5,2271767162492122736496873315,4951760157141521099596496896,true,117⟩,
  ⟨3788652,4782969,0,122573558798103013636323847,154742504910672534362390528,false,114⟩,
  ⟨1131447,1594323,54,104729177039325857453,147573952589676412928,false,99⟩,
  ⟨245712,1594323,55,23848443259481186770326835,154742504910672534362390528,false,114⟩,
  ⟨777153,1594323,56,147322809042393290802975,302231454903657293676544,false,101⟩,
  ⟨1308594,1594323,5,15876264149991192876490043,19342813113834066795298816,true,109⟩,
  ⟨422859,531441,0,61563082374333869215887986,77371252455336267181195264,false,113⟩,
  ⟨127614,177147,57,435446560136259080825577,604462909807314587353088,false,105⟩,
  ⟨29199,1594323,58,1383803228687899368309,75557863725914323419136,false,99⟩,
  ⟨560640,1594323,57,106279031215970695365416,302231454903657293676544,false,104⟩,
  ⟨1092081,1594323,59,13249462369100146768486519,19342813113834066795298816,false,113⟩,
  ⟨206346,4782969,29,104310628484865680277243,2417851639229258349412352,false,110⟩,
  ⟨1800669,4782969,46,910261174894618463414694,2417851639229258349412352,false,110⟩,
  ⟨3394992,4782969,45,13729693770434969972417152,19342813113834066795298816,false,119⟩,
  ⟨737787,1594323,60,139860303983043727996147,302231454903657293676544,false,101⟩,
  ⟨1269228,1594323,61,240604122284262825888328,302231454903657293676544,false,101⟩,
  ⟨383493,1594323,0,297770018606684826561304264,1237940039285380274899124224,false,117⟩,
  ⟨914934,1594323,0,88802087296059781440959862,154742504910672534362390528,false,114⟩,
  ⟨1446375,1594323,62,34273174381416982314881,37778931862957161709568,false,107⟩,
  ⟨88248,531441,63,3063165985798817446,18446744073709551616,true,108⟩,
  ⟨265395,531441,17,38638266832012012273312259,77371252455336267181195264,true,111⟩,
  ⟨442542,1594323,64,5243219752370125434058,18889465931478580854784,false,108⟩,
  ⟨973983,1594323,65,94533291181640245676603963,154742504910672534362390528,false,114⟩,
  ⟨1505424,4782969,66,5945399013340837556860,18889465931478580854784,false,100⟩,
  ⟨3099747,4782969,46,200571087375024638773191880,309485009821345068724781056,false,117⟩,
  ⟨4694070,4782969,29,303732757315472995014785565,309485009821345068724781056,false,117⟩,
  ⟨147297,531441,67,10225608432421979697,36893488147419103232,false,98⟩,
  ⟨324444,531441,68,22523437814895014108,36893488147419103232,false,98⟩,
  ⟨501591,1594323,69,6085457512124566473931400,19342813113834066795298816,true,110⟩,
  ⟨1033032,1594323,16,6266530941701294369515279,9671406556917033397649408,true,118⟩,
  ⟨1564473,1594323,70,4745166563670152751032652,4835703278458516698824704,false,122⟩,
  ⟨48882,177147,71,5212386812489838118117,18889465931478580854784,false,104⟩,
  ⟨107931,177147,16,11785088467267616498051920,19342813113834066795298816,true,119⟩,
  ⟨166980,177147,46,2279086604818204845393920,2417851639229258349412352,false,110⟩,
  ⟨16077,59049,72,321438293609949478578,1180591620717411303424,false,94⟩,
  ⟨35760,1594323,73,1694740939494131151927,75557863725914323419136,false,114⟩,
  ⟨567201,1594323,74,860182256473564979999136,2417851639229258349412352,false,112⟩,
  ⟨1098642,1594323,75,52066650090103680098018,75557863725914323419136,false,114⟩,
  ⟨212907,531441,76,7749165412809514989780030,19342813113834066795298816,false,119⟩,
  ⟨390054,531441,65,3549192446021884313719908,4835703278458516698824704,false,109⟩,
  ⟨94809,177147,57,5176143747936250219570312,9671406556917033397649408,false,109⟩,
  ⟨153858,177147,77,2002703174012961709,2305843009213693952,false,93⟩,
  ⟨55443,531441,0,252245190903631344266991,2417851639229258349412352,false,108⟩,
  ⟨232590,531441,78,529097868656692063702222,1208925819614629174706176,false,113⟩,
  ⟨409737,531441,79,14222307462487311634,18446744073709551616,false,93⟩,
  ⟨114492,177147,50,3125372238241293631876872,4835703278458516698824704,false,108⟩,
  ⟨173541,177147,5,18949093324243196792606867,19342813113834066795298816,true,109⟩,
  ⟨5142,177147,0,17135035949886292620,590295810358705651712,false,96⟩,
  ⟨64191,177147,10,3422404897111277491055,9444732965739290427392,false,105⟩,
  ⟨123240,4782969,80,60839344620596058335,2361183241434822606848,false,98⟩,
  ⟨1717563,43046721,16,3087111236626642299991285,77371252455336267181195264,true,121⟩,
  ⟨16066470,129140163,81,9625842907246243786796569,77371252455336267181195264,false,120⟩,
  ⟨59113191,129140163,82,17708130196179166423597495,38685626227668133590597632,true,113⟩,
  ⟨102159912,129140163,83,30603338938735210953796706,38685626227668133590597632,true,120⟩,
  ⟨30415377,43046721,84,27333973103425410210394065,38685626227668133590597632,false,117⟩,
  ⟨6500532,14348907,8,17115112888179695293150,37778931862957161709568,false,109⟩,
  ⟨11283501,14348907,85,29708090175832082529673,37778931862957161709568,true,99⟩,
  ⟨3311886,4782969,45,13393604653687967440080004,19342813113834066795298816,false,119⟩,
  ⟨654681,4782969,82,169446231566374207887829056,1237940039285380274899124224,false,118⟩,
  ⟨2249004,43046721,86,2021155942111693169632652,38685626227668133590597632,true,118⟩,
  ⟨16597911,43046721,18,15274357437099763404627819112,39614081257132168796771975168,false,122⟩,
  ⟨30946818,43046721,55,111246293708895128920124293,154742504910672534362390528,false,114⟩,
  ⟨7031973,43046721,32,202225883401505323083702669,1237940039285380274899124224,false,119⟩,
  ⟨21380880,43046721,82,614872563163298748050077872,1237940039285380274899124224,false,118⟩,
  ⟨35729787,43046721,62,131522463094411798146105927044,158456325028528675187087900672,false,129⟩,
  ⟨11814942,43046721,32,21235923540964779046197584,77371252455336267181195264,false,115⟩,
  ⟨26163849,129140163,87,15675447008692289368865335,77371252455336267181195264,false,120⟩,
  ⟨69210570,129140163,0,21230522620827841755783042865,39614081257132168796771975168,false,122⟩,
  ⟨112257291,129140163,88,33628140989458233744831089,38685626227668133590597632,false,117⟩,
  ⟨40512756,43046721,84,291267034044755828667977710,309485009821345068724781056,false,120⟩,
  ⟨3843327,4782969,89,30357043185118440485246,37778931862957161709568,false,107⟩,
  ⟨1186122,4782969,53,1227980499281221398173145427,4951760157141521099596496896,false,126⟩,
  ⟨2780445,4782969,55,5757134436656790196077277603,9903520314283042199192993792,false,120⟩,
  ⟨4374768,4782969,16,69109404562005139128175,75557863725914323419136,true,111⟩,
  ⟨300387,531441,16,349861362286890510528855967,618970019642690137449562112,true,124⟩,
  ⟨477534,1594323,55,5793590647581116906375203,19342813113834066795298816,false,111⟩,
  ⟨1008975,4782969,62,65286373433915408914532286,309485009821345068724781056,false,120⟩,
  ⟨2603298,4782969,90,336896086748727530312254460,618970019642690137449562112,false,123⟩,
  ⟨4197621,4782969,91,33155482582374526537807,37778931862957161709568,false,107⟩,
  ⟨1540416,4782969,92,102065763069335750992279756296,316912650057057350374175801344,false,131⟩,
  ⟨3134739,4782969,6,49520328781212536760251,75557863725914323419136,false,110⟩,
  ⟨4729062,4782969,18,4781202134817107918931024,4835703278458516698824704,false,109⟩,
  ⟨24825,59049,93,62042594492306857107,147573952589676412928,false,96⟩,
  ⟨44508,177147,94,4634746334258291447,18446744073709551616,false,88⟩,
  ⟨103557,531441,10,942290678622437039867909,4835703278458516698824704,false,114⟩,
  ⟨280704,531441,95,9743468366401453422,18446744073709551616,false,88⟩,
  ⟨457851,4782969,0,3616400055782507094112,37778931862957161709568,false,102⟩,
  ⟨2052174,4782969,10,33196804799354663589140423,77371252455336267181195264,false,118⟩,
  ⟨3646497,4782969,57,115209418524349126268631,151115727451828646838272,false,103⟩,
  ⟨989292,1594323,62,6145226166763496018768143248,9903520314283042199192993792,false,125⟩,
  ⟨1520733,4782969,45,192187491960812244028708,604462909807314587353088,false,114⟩,
  ⟨3115056,4782969,76,787350257126500879626144,1208925819614629174706176,false,115⟩,
  ⟨4709379,4782969,96,9299418205713884931209,9444732965739290427392,false,107⟩,
  ⟨162606,177147,40,16932575716731325858,18446744073709551616,false,88⟩,
  ⟨11703,177147,97,4874730467618683113,73786976294838206464,false,92⟩,
  ⟨70752,177147,98,29470389232564751934,73786976294838206464,false,92⟩,
  ⟨129801,531441,99,2362181681043246099372835,9671406556917033397649408,false,121⟩,
  ⟨306948,531441,18,1396495966670564307980658,2417851639229258349412352,false,108⟩,
  ⟨484095,531441,100,33606666764531205613,36893488147419103232,false,98⟩,
  ⟨31386,177147,101,13073283389267372720,73786976294838206464,false,92⟩,
  ⟨90435,531441,102,205722649418211008739660,1208925819614629174706176,false,106⟩,
  ⟨267582,531441,103,37151972816350549335,73786976294838206464,false,92⟩,
  ⟨444729,1594323,76,43164723021993121786756965,154742504910672534362390528,false,122⟩,
  ⟨976170,1594323,104,722851242006052397976,1180591620717411303424,false,93⟩,
  ⟨1507611,1594323,3,1116381782245189499117,1180591620717411303424,false,93⟩,
  ⟨149484,177147,105,62264600919159510363,73786976294838206464,false,92⟩,
  ⟨51069,531441,106,7435045677185040323694425,77371252455336267181195264,true,118⟩,
  ⟨228216,4782969,65,1890159682121792249406171085,39614081257132168796771975168,false,122⟩,
  ⟨1822539,4782969,0,471714169828099432760317554,1237940039285380274899124224,false,117⟩,
  ⟨3416862,4782969,107,13494275659025464748025,18889465931478580854784,false,106⟩,
  ⟨759657,4782969,1,49154095830059287362348940,309485009821345068724781056,false,119⟩,
  ⟨2353980,4782969,0,2437052252328122297663103310,4951760157141521099596496896,false,119⟩,
  ⟨3948303,4782969,62,249489683311480468599156,302231454903657293676544,false,110⟩,
  ⟨1291098,1594323,108,29876703909710194865,36893488147419103232,false,99⟩,
  ⟨405363,531441,109,115265391889471129774395,151115727451828646838272,false,117⟩,
  ⟨110118,531441,0,62624419943577096395156,302231454903657293676544,false,105⟩,
  ⟨287265,1594323,0,27881512660445217158372658,154742504910672534362390528,false,114⟩,
  ⟨818706,1594323,5,317849390522677581116678083,618970019642690137449562112,true,114⟩,
  ⟨1350147,1594323,18,511887432034740521093618,604462909807314587353088,false,106⟩,
  ⟨464412,1594323,110,88037352182005097393173,302231454903657293676544,false,105⟩,
  ⟨995853,1594323,55,24163989821852696996525449,38685626227668133590597632,false,112⟩,
  ⟨1527294,1594323,69,4632399820551092690840570,4835703278458516698824704,false,108⟩,
  ⟨169167,177147,111,18038567383246899192353,18889465931478580854784,false,107⟩,
  ⟨18264,531441,112,633965120125131637,18446744073709551616,false,92⟩,
  ⟨195411,531441,113,3556182490539176148465350,9671406556917033397649408,false,109⟩,
  ⟨372558,1594323,46,9039979568237583041353544,38685626227668133590597632,false,114⟩,
  ⟨903999,1594323,50,5355270583689850481336,9444732965739290427392,false,99⟩,
  ⟨1435440,1594323,29,34830397053349672101751965,38685626227668133590597632,false,114⟩,
  ⟨77313,177147,114,16101620103223824235,36893488147419103232,false,97⟩,
  ⟨136362,177147,0,465296580373657332052890,604462909807314587353088,false,106⟩,
  ⟨37947,59049,115,47418403089450807767,73786976294838206464,false,96⟩,
  ⟨57630,59049,116,2304449979340700050863,2361183241434822606848,false,99⟩,
  ⟨1175,19683,66,1101389418726695877,18446744073709551616,false,90⟩,
  ⟨7736,19683,0,118788982537637283145202,302231454903657293676544,true,105⟩,
  ⟨14297,19683,55,54883200209714095259351,75557863725914323419136,false,103⟩,
  ⟨3362,19683,16,27067121403686403641834382451,158456325028528675187087900672,true,132⟩,
  ⟨9923,177147,0,4334087262000648982070868,77371252455336267181195264,false,113⟩,
  ⟨68972,531441,0,20083003164741825361646612,154742504910672534362390528,false,114⟩,
  ⟨246119,531441,84,139968433857355475551647,302231454903657293676544,false,110⟩,
  ⟨423266,4782969,5,6846926283621676755735571,77371252455336267181195264,true,111⟩,
  ⟨2017589,4782969,53,522197500299740253058142797,1237940039285380274899124224,false,124⟩,
  ⟨3611912,4782969,117,7303470156730731859566551,9671406556917033397649408,false,118⟩,
  ⟨954707,1594323,16,46331196335977119327605135,77371252455336267181195264,true,121⟩,
  ⟨1486148,1594323,17,604999946672499502197272948781014,649037107316853453566312041152512,true,134⟩,
  ⟨128021,531441,118,9100736040401176286273,37778931862957161709568,false,106⟩,
  ⟨305168,531441,119,169482135375418465021,295147905179352825856,false,102⟩,
  ⟨482315,1594323,53,365724699900863474766074,1208925819614629174706176,false,114⟩,
  ⟨1013756,1594323,57,1537399946211479732669600,2417851639229258349412352,false,107⟩,
  ⟨1545197,4782969,18,199965908703678508015534946,618970019642690137449562112,false,116⟩,
  ⟨3139520,4782969,17,406289248584575220498722134,618970019642690137449562112,true,114⟩,
  ⟨4733843,4782969,117,2450450353861887731927638759,2475880078570760549798248448,false,126⟩,
  ⟨29606,177147,120,3082965157120548566,18446744073709551616,false,106⟩,
  ⟨88655,177147,121,9231879848357065772,18446744073709551616,false,99⟩,
  ⟨147704,177147,0,31499867217087657937663,37778931862957161709568,false,102⟩,
  ⟨49289,177147,122,336370295605344401390684,1208925819614629174706176,false,115⟩,
  ⟨108338,531441,76,3943176366987844229116872,19342813113834066795298816,false,119⟩,
  ⟨285485,531441,123,5073623407356380124128,9444732965739290427392,false,106⟩,
  ⟨462632,531441,124,256933366539671154164,295147905179352825856,false,94⟩,
  ⟨167387,177147,5,2284641684030194369056219,2417851639229258349412352,true,106⟩,
  ⟨16484,19683,125,1977453700046323544281,2361183241434822606848,false,94⟩,
  ⟨5549,19683,16,349010779220231170107378511,1237940039285380274899124224,true,125⟩,
  ⟨12110,177147,126,2644643954798696510672754,38685626227668133590597632,true,117⟩,
  ⟨71159,177147,127,7409979199101801414,18446744073709551616,false,114⟩,
  ⟨130208,531441,128,2369588453325898797589263,9671406556917033397649408,true,108⟩,
  ⟨307355,1594323,129,29132242911275572552807,151115727451828646838272,false,110⟩,
  ⟨838796,1594323,130,162824503422740728829743767,309485009821345068724781056,true,121⟩,
  ⟨1370237,1594323,65,33248271670398635633916364,38685626227668133590597632,false,112⟩,
  ⟨484502,531441,131,8610539867777266662782,9444732965739290427392,true,117⟩,
  ⟨31793,177147,0,216970214655751396481434,1208925819614629174706176,false,107⟩,
  ⟨90842,1594323,53,141072039904285078880746829,2475880078570760549798248448,false,125⟩,
  ⟨622283,1594323,50,3774864841515124721927720,9671406556917033397649408,false,109⟩,
  ⟨1153724,1594323,126,13669271537410421590776,18889465931478580854784,true,106⟩,
  ⟨267989,531441,59,609623769158418987585444,1208925819614629174706176,false,109⟩,
  ⟨445136,4782969,47,14401408602500200947970368,154742504910672534362390528,false,116⟩,
  ⟨2039459,4782969,29,65982243572724379068767211,154742504910672534362390528,false,116⟩,
  ⟨3633782,4782969,46,117563078542948557189564054,154742504910672534362390528,false,116⟩,
  ⟨976577,1594323,52,11570441989468357051355,18889465931478580854784,false,109⟩,
  ⟨1508018,1594323,17,2341854331967183345368078870,2475880078570760549798248448,true,116⟩,
  ⟨149891,1594323,132,56828931170305787756604,604462909807314587353088,false,104⟩,
  ⟨681332,1594323,133,2018098185724562371413,4722366482869645213696,false,102⟩,
  ⟨1212773,1594323,134,3592220346681110775979,4722366482869645213696,false,102⟩,
  ⟨327038,1594323,0,7935454509084918593154894,38685626227668133590597632,false,112⟩,
  ⟨858479,1594323,135,635701393177519626567,1180591620717411303424,false,104⟩,
  ⟨1389920,1594323,136,263483374954664122293392,302231454903657293676544,false,110⟩,
  ⟨504185,531441,46,4587696533726350038708314,4835703278458516698824704,false,111⟩,
  ⟨51476,59049,50,32933934911629080656656,37778931862957161709568,false,101⟩,
  ⟨18671,19683,10,17498495262024075091,18446744073709551616,false,96⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover768_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.split (.split (.leaf 4) (.leaf 5) (.leaf 6)) (.leaf 7) (.split (.leaf 8) (.leaf 9) (.split (.leaf 10) (.leaf 11) (.leaf 12))))) (.split (.leaf 13) (.leaf 14) (.leaf 15)) (.split (.split (.split (.leaf 16) (.leaf 17) (.leaf 18)) (.split (.leaf 19) (.split (.leaf 20) (.split (.leaf 21) (.leaf 22) (.leaf 23)) (.leaf 24)) (.leaf 25)) (.leaf 26)) (.split (.leaf 27) (.leaf 28) (.split (.leaf 29) (.leaf 30) (.leaf 31))) (.leaf 32))) (.split (.split (.split (.leaf 33) (.split (.leaf 34) (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.leaf 38)) (.leaf 39)) (.leaf 40) (.split (.split (.leaf 41) (.split (.leaf 42) (.leaf 43) (.leaf 44)) (.leaf 45)) (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.split (.leaf 49) (.leaf 50) (.leaf 51)))) (.split (.split (.split (.leaf 52) (.split (.leaf 53) (.leaf 54) (.split (.leaf 55) (.leaf 56) (.leaf 57))) (.split (.leaf 58) (.leaf 59) (.split (.leaf 60) (.split (.leaf 61) (.leaf 62) (.leaf 63)) (.leaf 64)))) (.split (.split (.split (.leaf 65) (.leaf 66) (.leaf 67)) (.split (.leaf 68) (.leaf 69) (.leaf 70)) (.leaf 71)) (.split (.leaf 72) (.leaf 73) (.leaf 74)) (.leaf 75)) (.leaf 76)) (.split (.split (.split (.leaf 77) (.leaf 78) (.leaf 79)) (.split (.split (.leaf 80) (.leaf 81) (.leaf 82)) (.leaf 83) (.leaf 84)) (.split (.leaf 85) (.leaf 86) (.leaf 87))) (.split (.leaf 88) (.leaf 89) (.split (.leaf 90) (.leaf 91) (.split (.leaf 92) (.leaf 93) (.leaf 94)))) (.split (.leaf 95) (.leaf 96) (.split (.leaf 97) (.leaf 98) (.leaf 99)))) (.split (.leaf 100) (.leaf 101) (.leaf 102))) (.split (.leaf 103) (.split (.split (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.leaf 107) (.leaf 108)) (.leaf 109) (.leaf 110)) (.split (.split (.leaf 111) (.leaf 112) (.leaf 113)) (.leaf 114) (.leaf 115)))) (.split (.split (.split (.leaf 116) (.leaf 117) (.split (.split (.split (.leaf 118) (.split (.split (.leaf 119) (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.leaf 123)) (.leaf 124) (.leaf 125)) (.leaf 126)) (.split (.leaf 127) (.split (.split (.leaf 128) (.leaf 129) (.leaf 130)) (.split (.leaf 131) (.leaf 132) (.leaf 133)) (.split (.leaf 134) (.split (.leaf 135) (.leaf 136) (.leaf 137)) (.leaf 138))) (.leaf 139)) (.split (.leaf 140) (.leaf 141) (.leaf 142))) (.leaf 143) (.split (.leaf 144) (.split (.leaf 145) (.leaf 146) (.leaf 147)) (.split (.leaf 148) (.leaf 149) (.leaf 150))))) (.leaf 151) (.split (.leaf 152) (.split (.leaf 153) (.leaf 154) (.split (.split (.leaf 155) (.leaf 156) (.leaf 157)) (.leaf 158) (.split (.leaf 159) (.leaf 160) (.leaf 161)))) (.leaf 162))) (.split (.split (.leaf 163) (.leaf 164) (.split (.leaf 165) (.leaf 166) (.leaf 167))) (.split (.leaf 168) (.split (.leaf 169) (.leaf 170) (.split (.leaf 171) (.leaf 172) (.leaf 173))) (.leaf 174)) (.split (.split (.leaf 175) (.split (.split (.leaf 176) (.leaf 177) (.leaf 178)) (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.leaf 182)) (.leaf 183)) (.split (.leaf 184) (.split (.leaf 185) (.leaf 186) (.leaf 187)) (.split (.leaf 188) (.leaf 189) (.leaf 190))) (.leaf 191))) (.split (.split (.split (.leaf 192) (.leaf 193) (.split (.leaf 194) (.leaf 195) (.leaf 196))) (.leaf 197) (.leaf 198)) (.leaf 199) (.leaf 200))))
theorem sector768_2187 : Span 768 2187 := section_paid cover768_2187 paths (by decide +kernel)
private def cover1175_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 201) (.leaf 202) (.leaf 203)) (.split (.leaf 204) (.split (.split (.leaf 205) (.split (.leaf 206) (.leaf 207) (.split (.split (.leaf 208) (.leaf 209) (.leaf 210)) (.leaf 211) (.leaf 212))) (.split (.leaf 213) (.leaf 214) (.split (.leaf 215) (.leaf 216) (.split (.leaf 217) (.leaf 218) (.leaf 219))))) (.split (.leaf 220) (.leaf 221) (.leaf 222)) (.split (.leaf 223) (.split (.leaf 224) (.leaf 225) (.leaf 226)) (.leaf 227))) (.leaf 228)) (.split (.leaf 229) (.split (.split (.leaf 230) (.leaf 231) (.split (.leaf 232) (.split (.leaf 233) (.leaf 234) (.leaf 235)) (.leaf 236))) (.split (.leaf 237) (.split (.split (.leaf 238) (.leaf 239) (.leaf 240)) (.leaf 241) (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.leaf 246))) (.split (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.split (.leaf 250) (.leaf 251) (.leaf 252)) (.leaf 253))) (.leaf 254)) (.leaf 255)))
theorem sector1175_2187 : Span 1175 2187 := section_paid cover1175_2187 paths (by decide +kernel)
#print axioms sector768_2187
end CollatzConjecture.Row314Shared32DirectPage0302
