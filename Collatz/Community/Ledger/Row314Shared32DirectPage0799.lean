import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C11
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C42
import Collatz.Community.Ledger.Row314Common34C45
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C57
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Common34C66
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C77
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C86
import Collatz.Community.Ledger.Row314Common34F12
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F28
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet008
import Collatz.Community.Ledger.Row314Exact30ComplementWallet050
import Collatz.Community.Ledger.Row314Exact30ComplementWallet067
import Collatz.Community.Ledger.Row314Exact30ComplementWallet175
import Collatz.Community.Ledger.Row314Exact30ComplementWallet193
import Collatz.Community.Ledger.Row314Exact30PositiveWallet005
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0799
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p1 : Price := ⟨(3746417554,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1838 k⟩
private def p2 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p3 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p4 : Price := ⟨(85268089234,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 k⟩
private def p5 : Price := ⟨(1430746619698,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet76 k⟩
private def p6 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p7 : Price := ⟨(334587538,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry321 k⟩
private def p8 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p9 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p10 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p11 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p12 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p13 : Price := ⟨(11032602418,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet193 k⟩
private def p14 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p15 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p16 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p17 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p18 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p19 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p20 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p21 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p22 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p23 : Price := ⟨(53588616850,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry104 k⟩
private def p24 : Price := ⟨(82579646098,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry666 k⟩
private def p25 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p26 : Price := ⟨(687961663282,4174708211712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet185 k⟩
private def p27 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p28 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p29 : Price := ⟨(37622399698,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1374 k⟩
private def p30 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p31 : Price := ⟨(72032599286578,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4204 k⟩
private def p32 : Price := ⟨(376096149298,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray203 k⟩
private def p33 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p34 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p35 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p36 : Price := ⟨(81922864402,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry378 k⟩
private def p37 : Price := ⟨(7047890578,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry366 k⟩
private def p38 : Price := ⟨(10671769234,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry205 k⟩
private def p39 : Price := ⟨(1008092818,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry246 k⟩
private def p40 : Price := ⟨(8255850130,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry458 k⟩
private def p41 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p42 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p43 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p44 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p45 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p46 : Price := ⟨(20331021970,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1801 k⟩
private def p47 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p48 : Price := ⟨(6985313074,10871635968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet388 k⟩
private def p49 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p50 : Price := ⟨(68649404050,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4653 k⟩
private def p51 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p52 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p53 : Price := ⟨(35565806075698,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1368 k⟩
private def p54 : Price := ⟨(114630092434,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry740 k⟩
private def p55 : Price := ⟨(12544425874,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry579 k⟩
private def p56 : Price := ⟨(1672789906,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry578 k⟩
private def p57 : Price := ⟨(536323474,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1055 k⟩
private def p58 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p59 : Price := ⟨(56648033938,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry741 k⟩
private def p60 : Price := ⟨(3259967122,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry123 k⟩
private def p61 : Price := ⟨(6883845778,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry217 k⟩
private def p62 : Price := ⟨(11433045394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry96 k⟩
private def p63 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p64 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p65 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p66 : Price := ⟨(5327435390770,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet371 k⟩
private def p67 : Price := ⟨(1568218258,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry93 k⟩
private def p68 : Price := ⟨(716498578,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry387 k⟩
private def p69 : Price := ⟨(321993640594,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry314 k⟩
private def p70 : Price := ⟨(1169483410,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry386 k⟩
private def p71 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p72 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p73 : Price := ⟨(83484000658,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry472 k⟩
private def p74 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p75 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p76 : Price := ⟨(6153679724338,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet525 k⟩
private def p77 : Price := ⟨(68744410223410,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet896 k⟩
private def p78 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p79 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p80 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p81 : Price := ⟨(6391318834,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet392 k⟩
private def p82 : Price := ⟨(48711914290,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet162 k⟩
private def p83 : Price := ⟨(126021325618,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet161 k⟩
private def p84 : Price := ⟨(28345678184242,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1221 k⟩
private def p85 : Price := ⟨(64156647826,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry445 k⟩
private def p86 : Price := ⟨(35165618578,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry403 k⟩
private def p87 : Price := ⟨(40679509906,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2771 k⟩
private def p88 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p89 : Price := ⟨(9132796306,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry187 k⟩
private def p90 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p91 : Price := ⟨(32399111890,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry719 k⟩
private def p92 : Price := ⟨(167690581714,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry442 k⟩
private def p93 : Price := ⟨(51726464722,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry166 k⟩
private def p94 : Price := ⟨(109708523218,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry167 k⟩
private def p95 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p96 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p97 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p98 : Price := ⟨(5261239954,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry603 k⟩
private def p99 : Price := ⟨(8885118610,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1893 k⟩
private def p100 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p101 : Price := ⟨(112886166034,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1629 k⟩
private def p102 : Price := ⟨(25108819513138,42268920643584),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray123 k⟩
private def p103 : Price := ⟨(420924149093170,5066549580791808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet489 k⟩
private def p104 : Price := ⟨(375881895730,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet425 k⟩
private def p105 : Price := ⟨(685119541042,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet424 k⟩
private def p106 : Price := ⟨(21981325906,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2129 k⟩
private def p107 : Price := ⟨(16155362962,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1217 k⟩
private def p108 : Price := ⟨(2028414610,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1463 k⟩
private def p109 : Price := ⟨(3220664338,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry599 k⟩
private def p110 : Price := ⟨(6499175122,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry777 k⟩
private def p111 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p112 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p113 : Price := ⟨(9878928274,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry404 k⟩
private def p114 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p115 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p116 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p117 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p118 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p119 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p120 : Price := ⟨(101322818866,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet205 k⟩
private def p121 : Price := ⟨(81634953682,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry215 k⟩
private def p122 : Price := ⟨(11991390994,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry456 k⟩
private def p123 : Price := ⟨(1290041348914,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet148 k⟩
private def p124 : Price := ⟨(53090767666,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet149 k⟩
private def p125 : Price := ⟨(32626489042,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1643 k⟩
private def p126 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p127 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p128 : Price := ⟨(94219944850,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2480 k⟩
private def p129 : Price := ⟨(47992418866,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet513 k⟩
private def p130 : Price := ⟨(369337618,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry481 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130]
private def entries : Array Entry := #[
  ⟨1455,177147,0,1241363881517731552226,151115727451828646838272,false,95⟩,
  ⟨60504,177147,1,787556046022449958,2305843009213693952,true,90⟩,
  ⟨119553,177147,2,101985182182736829444407,151115727451828646838272,false,95⟩,
  ⟨21138,59049,3,110788609628493298898483209,309485009821345068724781056,true,123⟩,
  ⟨40821,531441,4,362735798422820460238,4722366482869645213696,false,105⟩,
  ⟨217968,531441,5,63466961612943158961912372,154742504910672534362390528,false,127⟩,
  ⟨395115,1594323,6,18725227308458225436638,75557863725914323419136,false,103⟩,
  ⟨926556,1594323,7,11241262562243327976879124,19342813113834066795298816,false,108⟩,
  ⟨1457997,1594323,8,69097136459067774382729,75557863725914323419136,false,103⟩,
  ⟨99870,531441,9,28398181933066771043014,151115727451828646838272,false,109⟩,
  ⟨277017,4782969,10,1147172597613291401512456138,19807040628566084398385987584,false,121⟩,
  ⟨1871340,4782969,11,3874759736900993100487226591,9903520314283042199192993792,false,119⟩,
  ⟨3465663,4782969,12,56061977929651097657954836,77371252455336267181195264,true,111⟩,
  ⟨808458,1594323,13,1197321971539088368892,2361183241434822606848,false,102⟩,
  ⟨1339899,4782969,14,44389897453912703475896948578,158456325028528675187087900672,false,126⟩,
  ⟨2934222,4782969,15,2966573256330025081530536,4835703278458516698824704,false,111⟩,
  ⟨4528545,4782969,12,73255589586392490364886607,77371252455336267181195264,true,111⟩,
  ⟨454164,531441,12,264482816479817459579282627,309485009821345068724781056,true,113⟩,
  ⟨158919,177147,16,17352506233575662345617464,19342813113834066795298816,false,116⟩,
  ⟨8016,59049,17,82058912112358843888190,604462909807314587353088,false,113⟩,
  ⟨27699,177147,18,23628879059566419972711,151115727451828646838272,false,106⟩,
  ⟨86748,177147,19,74000788210175968918801,151115727451828646838272,false,106⟩,
  ⟨145797,177147,20,124372697360785517864892,151115727451828646838272,false,106⟩,
  ⟨47382,531441,3,27593055875824937839323137,309485009821345068724781056,true,123⟩,
  ⟨224529,1594323,17,170253549239939185001197,1208925819614629174706176,false,114⟩,
  ⟨755970,4782969,21,6114440772744699483412249,38685626227668133590597632,false,117⟩,
  ⟨2350293,4782969,22,608308784489623808435575038,1237940039285380274899124224,false,122⟩,
  ⟨3944616,4782969,10,31904858257856788543810671,38685626227668133590597632,false,112⟩,
  ⟨1287411,1594323,10,1048191166259170718907343133051358,1298074214633706907132624082305024,false,137⟩,
  ⟨401676,1594323,23,19036165019264457220256,75557863725914323419136,true,106⟩,
  ⟨933117,1594323,24,44222119594569231693301,75557863725914323419136,true,106⟩,
  ⟨1464558,4782969,25,47382578633300654876226454,154742504910672534362390528,true,112⟩,
  ⟨3058881,4782969,10,6333658470625589311809415506,9903520314283042199192993792,false,120⟩,
  ⟨4653204,4782969,10,75272124286874505558909530,77371252455336267181195264,false,113⟩,
  ⟨106431,4782969,26,220374326006427460455791324,9903520314283042199192993792,false,127⟩,
  ⟨1700754,4782969,14,3606064910439193456831273572960,10141204801825835211973625643008,false,132⟩,
  ⟨3295077,4782969,27,426420075137195141244861743,618970019642690137449562112,false,123⟩,
  ⟨637872,1594323,28,30229922608288801430499,75557863725914323419136,false,101⟩,
  ⟨1169313,1594323,3,56745858235999821725229459,77371252455336267181195264,true,121⟩,
  ⟨283578,531441,29,629966541785263364771,1180591620717411303424,false,102⟩,
  ⟨460725,531441,21,1048061011992986077095225,1208925819614629174706176,false,112⟩,
  ⟨165480,177147,30,37005120961071555328149596750,39614081257132168796771975168,true,123⟩,
  ⟨14577,531441,31,1036260122545172980205,37778931862957161709568,false,118⟩,
  ⟨191724,1594323,18,8873201438930703266,73786976294838206464,false,95⟩,
  ⟨723165,1594323,20,33468860203876772087,73786976294838206464,false,95⟩,
  ⟨1254606,1594323,32,243540244169009516915000468,309485009821345068724781056,false,125⟩,
  ⟨368871,4782969,33,11934021266932598307612943,154742504910672534362390528,false,114⟩,
  ⟨1963194,4782969,10,63514856237156776428409836,154742504910672534362390528,false,114⟩,
  ⟨3557517,4782969,21,3683062118636190545574613588,4951760157141521099596496896,false,124⟩,
  ⟨900312,1594323,34,42667431040538072775212,75557863725914323419136,false,103⟩,
  ⟨1431753,1594323,35,1085654169853485555972130,1208925819614629174706176,false,114⟩,
  ⟨73626,177147,10,502456244969212997668488,1208925819614629174706176,false,107⟩,
  ⟨132675,177147,14,56589469885880586827325,75557863725914323419136,false,105⟩,
  ⟨34260,177147,36,1826609865879912004863,9444732965739290427392,false,107⟩,
  ⟨93309,1594323,19,72451565344711694585332252,1237940039285380274899124224,false,119⟩,
  ⟨624750,1594323,37,7228527145184652798,18446744073709551616,false,91⟩,
  ⟨1156191,1594323,38,13377441836421170003,18446744073709551616,false,91⟩,
  ⟨270456,1594323,39,3129250684360307995,18446744073709551616,false,91⟩,
  ⟨801897,1594323,9,9500841344611149005235,18889465931478580854784,false,106⟩,
  ⟨1333338,1594323,40,15427080066833342405,18446744073709551616,false,91⟩,
  ⟨447603,531441,41,1988693343272632472398,2361183241434822606848,false,104⟩,
  ⟨152358,531441,42,5415399006470737082082,18889465931478580854784,false,100⟩,
  ⟨329505,531441,43,1463985956287116337543,2361183241434822606848,false,103⟩,
  ⟨506652,531441,44,36881154650364158604506290,38685626227668133590597632,false,111⟩,
  ⟨53943,177147,45,46016394237615108393195,151115727451828646838272,false,116⟩,
  ⟨112992,177147,46,1470768789493174092,2305843009213693952,true,91⟩,
  ⟨172041,1594323,0,146760212538834206285378,1360041547066457821544448,false,95⟩,
  ⟨703482,4782969,10,45519257212724728172103574,309485009821345068724781056,false,115⟩,
  ⟨2297805,4782969,47,4757789668901538701238312289,9903520314283042199192993792,true,125⟩,
  ⟨3892128,4782969,21,64471704855967088807754516030,79228162514264337593543950336,false,128⟩,
  ⟨1234923,1594323,3,1917755532628980326063235236,2475880078570760549798248448,true,126⟩,
  ⟨349188,1594323,48,16160804035951760694,73786976294838206464,true,93⟩,
  ⟨880629,1594323,25,170944994951656969930175282,309485009821345068724781056,true,113⟩,
  ⟨1412070,4782969,44,11695217702063160583328809152,39614081257132168796771975168,false,121⟩,
  ⟨3006393,4782969,3,97265279118908399149425043,154742504910672534362390528,true,122⟩,
  ⟨4600716,4782969,49,18605764261141572158777736,19342813113834066795298816,false,113⟩,
  ⟨526335,531441,50,2283689714775042215,2305843009213693952,true,91⟩,
  ⟨3642,177147,10,24855921170840978031252,1208925819614629174706176,false,107⟩,
  ⟨62691,1594323,51,95073598750159415466712,2417851639229258349412352,true,114⟩,
  ⟨594132,1594323,18,3604096580639648794416656,9671406556917033397649408,false,112⟩,
  ⟨1125573,1594323,19,6827898766278659926966458,9671406556917033397649408,false,112⟩,
  ⟨239838,1594323,52,1420796019088842486377,9444732965739290427392,true,105⟩,
  ⟨771279,1594323,16,19163944178425797994905287672,39614081257132168796771975168,false,127⟩,
  ⟨1302720,1594323,53,482330291432189756539,590295810358705651712,false,111⟩,
  ⟨416985,531441,10,237140236133747976584359,302231454903657293676544,false,105⟩,
  ⟨121740,177147,10,53171613925158000714811602,77371252455336267181195264,false,113⟩,
  ⟨23325,177147,54,38862551816194606580,295147905179352825856,false,99⟩,
  ⟨82374,1594323,55,243991443335073567761,4722366482869645213696,false,98⟩,
  ⟨613815,1594323,56,1818113604291621972327,4722366482869645213696,false,98⟩,
  ⟨1145256,1594323,57,108551544487941452060557,151115727451828646838272,false,100⟩,
  ⟨259521,531441,25,1180721403372425783219526,2417851639229258349412352,true,106⟩,
  ⟨436668,531441,58,124166996861386160397310,151115727451828646838272,false,100⟩,
  ⟨141423,177147,59,235627821935763157151,295147905179352825856,false,99⟩,
  ⟨43008,177147,10,4696097652918803825236758,19342813113834066795298816,false,111⟩,
  ⟨102057,531441,60,3627507169334904326281,18889465931478580854784,false,101⟩,
  ⟨279204,531441,61,9923995813161097944542,18889465931478580854784,false,101⟩,
  ⟨456351,1594323,10,2768296013992497760051796,9671406556917033397649408,false,110⟩,
  ⟨987792,1594323,62,187253068738484652893802,302231454903657293676544,false,109⟩,
  ⟨1519233,1594323,16,1179635249314626563219391242,1237940039285380274899124224,false,122⟩,
  ⟨161106,177147,21,549728324858589011107365,604462909807314587353088,false,111⟩,
  ⟨10203,59049,11,26738285386344328271020794,154742504910672534362390528,false,113⟩,
  ⟨29886,177147,41,101978021297615242697679,604462909807314587353088,false,112⟩,
  ⟨88935,177147,34,606931315800106876963980,1208925819614629174706176,false,107⟩,
  ⟨147984,177147,10,252476647251245817133202,302231454903657293676544,false,105⟩,
  ⟨49569,177147,47,42285141707940326989783,151115727451828646838272,true,109⟩,
  ⟨108618,177147,43,370628203434199503743496,604462909807314587353088,false,111⟩,
  ⟨167667,177147,34,18307706881172406384891082,19342813113834066795298816,false,111⟩,
  ⟨16764,19683,10,125690165642983591970,147573952589676412928,false,94⟩,
  ⟨5829,531441,63,26520620859693402430092,2417851639229258349412352,false,108⟩,
  ⟨182976,531441,64,832471167269446185567448,2417851639229258349412352,false,112⟩,
  ⟨360123,531441,65,6553686854716795874819944,9671406556917033397649408,false,118⟩,
  ⟨64878,531441,66,295170802996277663475899,2417851639229258349412352,false,121⟩,
  ⟨242025,531441,67,8602510542234612864166,18889465931478580854784,true,100⟩,
  ⟨419172,1594323,68,39730664496162150619808,151115727451828646838272,false,101⟩,
  ⟨950613,1594323,69,5499424661057842989,9223372036854775808,true,97⟩,
  ⟨1482054,1594323,70,140474482797381248511989,151115727451828646838272,false,101⟩,
  ⟨123927,531441,71,70477623141607740565214,302231454903657293676544,false,104⟩,
  ⟨301074,531441,72,1337667511272084675448,2361183241434822606848,true,106⟩,
  ⟨478221,531441,25,34811553247237879852746030,38685626227668133590597632,true,110⟩,
  ⟨25512,59049,10,63759529672057702942,147573952589676412928,false,94⟩,
  ⟨45195,59049,73,7228854220924789797440,9444732965739290427392,false,103⟩,
  ⟨12390,177147,16,165148362589135704074,2361183241434822606848,false,103⟩,
  ⟨71439,1594323,16,27085068602806326225268,604462909807314587353088,false,111⟩,
  ⟨602880,1594323,52,892862129707986414100,2361183241434822606848,true,103⟩,
  ⟨1134321,1594323,41,27523861875691693938815604,38685626227668133590597632,false,118⟩,
  ⟨248586,1594323,74,6031847304764953055150265,38685626227668133590597632,false,110⟩,
  ⟨780027,1594323,75,1155215823200744481527,2361183241434822606848,false,105⟩,
  ⟨1311468,1594323,76,63644529579754084231097246,77371252455336267181195264,false,126⟩,
  ⟨425733,531441,25,242115239506647685122262,302231454903657293676544,true,103⟩,
  ⟨130488,177147,77,3562026032221561054494228,4835703278458516698824704,false,126⟩,
  ⟨32073,59049,78,328321579070894416513522,604462909807314587353088,true,112⟩,
  ⟨51756,59049,79,33113075979583288268616,37778931862957161709568,false,101⟩,
  ⟨18951,1594323,14,3678748216938235941747933,309485009821345068724781056,false,117⟩,
  ⟨550392,4782969,25,8903368179782216015278478,77371252455336267181195264,true,111⟩,
  ⟨2144715,4782969,3,67761300126746689600930,151115727451828646838272,true,112⟩,
  ⟨3739038,4782969,80,472532837109424954188088,604462909807314587353088,false,114⟩,
  ⟨1081833,1594323,41,1602188782484702670478,2361183241434822606848,false,104⟩,
  ⟨196098,4782969,12,12688657176807007118537498,309485009821345068724781056,true,113⟩,
  ⟨1790421,4782969,15,220966963037977911682,590295810358705651712,false,98⟩,
  ⟨3384744,4782969,81,417732233157546462253,590295810358705651712,false,103⟩,
  ⟨727539,1594323,43,1077481395499186535623,2361183241434822606848,false,103⟩,
  ⟨1258980,1594323,12,59665359231278743612986,75557863725914323419136,true,101⟩,
  ⟨373245,1594323,82,1105548017027340801536,4722366482869645213696,false,105⟩,
  ⟨904686,1594323,83,2679670177983889206101,4722366482869645213696,false,105⟩,
  ⟨1436127,1594323,84,531724042367554701333,590295810358705651712,false,112⟩,
  ⟨78000,177147,43,66538283150826406111975,151115727451828646838272,false,109⟩,
  ⟨137049,177147,41,29929009229167604494864840,38685626227668133590597632,false,118⟩,
  ⟨38634,59049,85,6179439446953757527730,9444732965739290427392,false,103⟩,
  ⟨58317,59049,86,9327683768866854336861,9444732965739290427392,false,103⟩,
  ⟨1164,19683,14,8938129900459251895170,151115727451828646838272,false,106⟩,
  ⟨7725,531441,65,562347036928652333902134,38685626227668133590597632,true,120⟩,
  ⟨184872,531441,33,52568577263612097125396,151115727451828646838272,false,104⟩,
  ⟨362019,531441,87,1570747168185755097,2305843009213693952,true,94⟩,
  ⟨66774,531441,88,303796871944625031914617,2417851639229258349412352,false,114⟩,
  ⟨243921,531441,89,4334950852946788340047,9444732965739290427392,false,105⟩,
  ⟨421068,531441,3,1915697964764130598189459,2417851639229258349412352,true,116⟩,
  ⟨125823,177147,90,107333822640226742430098,151115727451828646838272,false,111⟩,
  ⟨27408,1594323,19,665049336107922797604452,38685626227668133590597632,false,114⟩,
  ⟨558849,1594323,20,13560258078663967327803663,38685626227668133590597632,false,114⟩,
  ⟨1090290,1594323,18,26455466821220011858002874,38685626227668133590597632,false,114⟩,
  ⟨204555,1594323,3,1301139226700879226296724151631,10141204801825835211973625643008,true,138⟩,
  ⟨735996,1594323,14,71434643971397262018143325,154742504910672534362390528,false,116⟩,
  ⟨1267437,1594323,75,60066151826963593817843,75557863725914323419136,false,110⟩,
  ⟨381702,531441,91,211987041423308238626,295147905179352825856,true,99⟩,
  ⟨86457,531441,92,48015982990334446483,295147905179352825856,true,99⟩,
  ⟨263604,531441,93,146398618050118721769,295147905179352825856,true,99⟩,
  ⟨440751,531441,94,244781253109902997054,295147905179352825856,true,99⟩,
  ⟨145506,177147,95,124124459023763258745462,151115727451828646838272,false,112⟩,
  ⟨47091,1594323,96,4463475234008964129849,151115727451828646838272,true,107⟩,
  ⟨578532,1594323,33,877366150153896209215041,2417851639229258349412352,false,108⟩,
  ⟨1109973,1594323,97,105207293535228062022030,151115727451828646838272,true,107⟩,
  ⟨224238,531441,98,31881167426318220667819,75557863725914323419136,false,103⟩,
  ⟨401385,531441,99,57067122001622995140864,75557863725914323419136,false,103⟩,
  ⟨106140,531441,100,482896993369014539278582,2417851639229258349412352,false,108⟩,
  ⟨283287,531441,10,10069121404521619706375,18889465931478580854784,false,101⟩,
  ⟨460434,1594323,101,43641626795594168865697,151115727451828646838272,false,111⟩,
  ⟨991875,1594323,102,734480749579716545404,1180591620717411303424,false,101⟩,
  ⟨1523316,4782969,34,192513926795751022343836,604462909807314587353088,false,106⟩,
  ⟨3117639,4782969,22,394001563398189218128199,604462909807314587353088,false,111⟩,
  ⟨4711962,4782969,12,76222617600080308980807659,77371252455336267181195264,true,111⟩,
  ⟨165189,177147,65,281830190814599550121648,302231454903657293676544,false,113⟩,
  ⟨14286,59049,103,9140162350139862482279,37778931862957161709568,false,124⟩,
  ⟨33969,531441,22,38636692689408443944536,604462909807314587353088,false,111⟩,
  ⟨211116,531441,10,7683978537339092471324774,19342813113834066795298816,true,111⟩,
  ⟨388263,531441,10,1766447863577139342053006,2417851639229258349412352,false,108⟩,
  ⟨93018,1594323,104,1102075398162026137562,18889465931478580854784,true,109⟩,
  ⟨624459,1594323,105,7398564041988219755823,18889465931478580854784,true,109⟩,
  ⟨1155900,1594323,12,438241685946061227970708,604462909807314587353088,true,104⟩,
  ⟨270165,531441,106,150042419348629250483,295147905179352825856,false,100⟩,
  ⟨447312,1594323,43,5426928121903262941596973,19342813113834066795298816,false,116⟩,
  ⟨978753,1594323,12,759970079563602253228579811,1237940039285380274899124224,true,115⟩,
  ⟨1510194,1594323,10,9380934074603165425559649246,9903520314283042199192993792,false,120⟩,
  ⟨152067,1594323,107,900842623738023825351,9444732965739290427392,false,103⟩,
  ⟨683508,1594323,108,129570782260835860303422,302231454903657293676544,false,105⟩,
  ⟨1214949,1594323,79,3598665633782108721806,4722366482869645213696,false,98⟩,
  ⟨329214,1594323,109,3809096479900500185,18446744073709551616,true,93⟩,
  ⟨860655,1594323,110,163152055027908892934148,302231454903657293676544,false,106⟩,
  ⟨1392096,1594323,111,32986984166140998853291,37778931862957161709568,false,110⟩,
  ⟨506361,531441,112,575937056962576966036170,604462909807314587353088,false,105⟩,
  ⟨53652,59049,33,4290764615680579619415,4722366482869645213696,false,99⟩,
  ⟨3351,177147,21,5717503618665726269006,302231454903657293676544,false,110⟩,
  ⟨62400,177147,113,3248941708980860112,9223372036854775808,false,93⟩,
  ⟨121449,177147,114,26522257948301302022831016,38685626227668133590597632,false,119⟩,
  ⟨23034,531441,115,53655929358661985484431566,1237940039285380274899124224,false,117⟩,
  ⟨200181,531441,12,466302609120455410450811851,1237940039285380274899124224,false,115⟩,
  ⟨377328,531441,100,1716697829848142256674192,2417851639229258349412352,false,108⟩,
  ⟨82083,1594323,116,248964612776813967630071,4835703278458516698824704,false,117⟩,
  ⟨613524,4782969,11,20325615813660066162332743078,158456325028528675187087900672,false,123⟩,
  ⟨2207847,4782969,33,1116094830675806038788279,2417851639229258349412352,false,108⟩,
  ⟨3802170,4782969,117,1922045377085558821925722,2417851639229258349412352,false,112⟩,
  ⟨1144965,4782969,14,18521422924884400534292632,77371252455336267181195264,false,115⟩,
  ⟨2739288,4782969,25,5538980051249561199336381,9671406556917033397649408,true,108⟩,
  ⟨4333611,4782969,118,1121636126321737258481431482,1237940039285380274899124224,false,122⟩,
  ⟨259230,1594323,111,24570780532811952803803,151115727451828646838272,false,112⟩,
  ⟨790671,1594323,100,1199083034934744027998303,2417851639229258349412352,true,108⟩,
  ⟨1322112,4782969,118,21387024867674632652114711,77371252455336267181195264,false,118⟩,
  ⟨2916435,4782969,119,92143442095286565844752,151115727451828646838272,false,111⟩,
  ⟨4510758,4782969,112,9339886059251047778932678969,9903520314283042199192993792,false,119⟩,
  ⟨436377,531441,63,31765568191755624283520159,38685626227668133590597632,false,112⟩,
  ⟨141132,177147,33,120393206494088477342048,151115727451828646838272,false,104⟩,
  ⟨42717,531441,3,12146674858801965255076,151115727451828646838272,true,112⟩,
  ⟨219864,1594323,120,1302470500196073212524,9444732965739290427392,false,108⟩,
  ⟨751305,1594323,9,35605718576873360173239,75557863725914323419136,false,108⟩,
  ⟨1282746,4782969,11,332003590975095519348244282,1237940039285380274899124224,false,116⟩,
  ⟨2877069,4782969,10,5817580240131944877457900,9671406556917033397649408,false,110⟩,
  ⟨4471392,4782969,25,144662118812335296160124374,154742504910672534362390528,true,112⟩,
  ⟨397011,531441,78,14449983124482696082849074,19342813113834066795298816,true,117⟩,
  ⟨101766,531441,12,231498489938707852563523,1208925819614629174706176,false,105⟩,
  ⟨278913,531441,14,2537895052574336976528994,4835703278458516698824704,false,111⟩,
  ⟨456060,531441,14,129681129543557579462621,151115727451828646838272,false,106⟩,
  ⟨160815,177147,14,1123810040853503948041502429,1237940039285380274899124224,false,119⟩,
  ⟨9912,19683,121,148634131708213510071,295147905179352825856,false,102⟩,
  ⟨16473,59049,122,82338922255999261785,295147905179352825856,false,99⟩,
  ⟨36156,59049,65,361443114631567074141,590295810358705651712,false,104⟩,
  ⟨55839,531441,12,8129498822900094289147487,77371252455336267181195264,true,111⟩,
  ⟨232986,531441,25,67839832616024366699091630,154742504910672534362390528,true,112⟩,
  ⟨410133,1594323,12,636910227126658905706047931,2475880078570760549798248448,false,116⟩,
  ⟨941574,4782969,22,487401195550081918546255224,2475880078570760549798248448,false,123⟩,
  ⟨2535897,14348907,115,854618850959419771145197,4835703278458516698824704,false,109⟩,
  ⟨7318866,43046721,123,25692916081030472264792,151115727451828646838272,false,113⟩,
  ⟨21667773,43046721,12,39879875091046083440611616755,79228162514264337593543950336,true,121⟩,
  ⟨36016680,43046721,124,126436734382249570156974,151115727451828646838272,false,113⟩,
  ⟨12101835,14348907,4,2039210518299215451847499,2417851639229258349412352,false,114⟩,
  ⟨4130220,4782969,10,1068993957298627809205886410,1237940039285380274899124224,false,117⟩,
  ⟨1473015,1594323,21,1143748473086916302785783876,1237940039285380274899124224,false,122⟩,
  ⟨114888,177147,125,191417365851640212737,295147905179352825856,false,101⟩,
  ⟨173937,177147,126,148377600466649337867654,151115727451828646838272,false,112⟩,
  ⟨5538,19683,90,648794596367374946,2305843009213693952,false,95⟩,
  ⟨12099,59049,21,1935235662877954863993,9444732965739290427392,false,105⟩,
  ⟨31782,177147,51,423623332065920972760,2361183241434822606848,true,104⟩,
  ⟨90831,531441,127,3305975569187348957985536,19342813113834066795298816,false,106⟩,
  ⟨267978,531441,128,74413909457896203789,147573952589676412928,false,100⟩,
  ⟨445125,531441,129,31642938108873815406610,37778931862957161709568,false,106⟩,
  ⟨149880,177147,100,2045691384855008642382028,2417851639229258349412352,false,108⟩,
  ⟨51465,59049,10,8231724306704148482255,9444732965739290427392,false,100⟩,
  ⟨18660,19683,130,279810978454592543785,295147905179352825856,false,95⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1455_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.leaf 3) (.split (.split (.leaf 4) (.leaf 5) (.split (.leaf 6) (.leaf 7) (.leaf 8))) (.split (.leaf 9) (.split (.split (.leaf 10) (.leaf 11) (.leaf 12)) (.leaf 13) (.split (.leaf 14) (.leaf 15) (.leaf 16))) (.leaf 17)) (.leaf 18))) (.split (.leaf 19) (.split (.leaf 20) (.leaf 21) (.leaf 22)) (.split (.split (.leaf 23) (.split (.leaf 24) (.split (.leaf 25) (.leaf 26) (.leaf 27)) (.leaf 28)) (.split (.leaf 29) (.leaf 30) (.split (.leaf 31) (.leaf 32) (.leaf 33)))) (.split (.split (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.leaf 37) (.leaf 38)) (.leaf 39) (.leaf 40)) (.leaf 41))) (.split (.split (.split (.leaf 42) (.split (.leaf 43) (.leaf 44) (.leaf 45)) (.split (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.leaf 49) (.leaf 50))) (.leaf 51) (.leaf 52)) (.split (.leaf 53) (.split (.split (.leaf 54) (.leaf 55) (.leaf 56)) (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.leaf 60)) (.split (.leaf 61) (.leaf 62) (.leaf 63))) (.split (.leaf 64) (.leaf 65) (.split (.split (.leaf 66) (.split (.leaf 67) (.leaf 68) (.leaf 69)) (.leaf 70)) (.split (.leaf 71) (.leaf 72) (.split (.leaf 73) (.leaf 74) (.leaf 75))) (.leaf 76))))) (.split (.split (.split (.leaf 77) (.split (.split (.leaf 78) (.leaf 79) (.leaf 80)) (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.leaf 84)) (.leaf 85)) (.split (.leaf 86) (.split (.split (.leaf 87) (.leaf 88) (.leaf 89)) (.leaf 90) (.leaf 91)) (.leaf 92)) (.split (.leaf 93) (.split (.leaf 94) (.leaf 95) (.split (.leaf 96) (.leaf 97) (.leaf 98))) (.leaf 99))) (.split (.leaf 100) (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.split (.leaf 104) (.leaf 105) (.leaf 106))) (.leaf 107)) (.split (.split (.split (.split (.leaf 108) (.leaf 109) (.leaf 110)) (.split (.leaf 111) (.leaf 112) (.split (.leaf 113) (.leaf 114) (.leaf 115))) (.split (.leaf 116) (.leaf 117) (.leaf 118))) (.leaf 119) (.leaf 120)) (.split (.split (.leaf 121) (.split (.split (.leaf 122) (.leaf 123) (.leaf 124)) (.split (.leaf 125) (.leaf 126) (.leaf 127)) (.leaf 128)) (.leaf 129)) (.leaf 130) (.leaf 131)) (.split (.split (.split (.split (.leaf 132) (.split (.leaf 133) (.leaf 134) (.leaf 135)) (.leaf 136)) (.split (.split (.leaf 137) (.leaf 138) (.leaf 139)) (.leaf 140) (.leaf 141)) (.split (.leaf 142) (.leaf 143) (.leaf 144))) (.leaf 145) (.leaf 146)) (.leaf 147) (.leaf 148))))
theorem sector1455_2187 : Span 1455 2187 := section_paid cover1455_2187 paths (by decide +kernel)
private def cover1164_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 149) (.split (.split (.split (.leaf 150) (.leaf 151) (.leaf 152)) (.split (.leaf 153) (.leaf 154) (.leaf 155)) (.leaf 156)) (.split (.split (.split (.leaf 157) (.leaf 158) (.leaf 159)) (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.leaf 163)) (.split (.leaf 164) (.leaf 165) (.leaf 166)) (.leaf 167)) (.split (.split (.split (.leaf 168) (.leaf 169) (.leaf 170)) (.leaf 171) (.leaf 172)) (.split (.leaf 173) (.leaf 174) (.split (.leaf 175) (.leaf 176) (.split (.leaf 177) (.leaf 178) (.leaf 179)))) (.leaf 180))) (.split (.leaf 181) (.split (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.split (.split (.leaf 185) (.leaf 186) (.leaf 187)) (.leaf 188) (.split (.leaf 189) (.leaf 190) (.leaf 191))) (.split (.split (.leaf 192) (.leaf 193) (.leaf 194)) (.split (.leaf 195) (.leaf 196) (.leaf 197)) (.leaf 198))) (.leaf 199))) (.split (.split (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.split (.split (.leaf 203) (.leaf 204) (.leaf 205)) (.split (.split (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.split (.leaf 210) (.leaf 211) (.leaf 212))) (.split (.leaf 213) (.leaf 214) (.split (.leaf 215) (.leaf 216) (.leaf 217))) (.leaf 218)) (.leaf 219)) (.split (.split (.leaf 220) (.split (.leaf 221) (.leaf 222) (.split (.leaf 223) (.leaf 224) (.leaf 225))) (.leaf 226)) (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.leaf 230))) (.leaf 231) (.split (.leaf 232) (.leaf 233) (.split (.split (.leaf 234) (.leaf 235) (.split (.leaf 236) (.split (.leaf 237) (.split (.leaf 238) (.split (.leaf 239) (.leaf 240) (.leaf 241)) (.leaf 242)) (.leaf 243)) (.leaf 244))) (.leaf 245) (.leaf 246)))) (.split (.leaf 247) (.split (.leaf 248) (.split (.leaf 249) (.split (.leaf 250) (.leaf 251) (.leaf 252)) (.leaf 253)) (.leaf 254)) (.leaf 255)))
theorem sector1164_2187 : Span 1164 2187 := section_paid cover1164_2187 paths (by decide +kernel)
#print axioms sector1455_2187
end CollatzConjecture.Row314Shared32DirectPage0799
