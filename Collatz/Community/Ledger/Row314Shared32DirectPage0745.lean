import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C25
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C49
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C62
import Collatz.Community.Ledger.Row314Common34C63
import Collatz.Community.Ledger.Row314Common34C64
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F33
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Common34F40
import Collatz.Community.Ledger.Row314Exact30ComplementWallet051
import Collatz.Community.Ledger.Row314Exact30ComplementWallet052
import Collatz.Community.Ledger.Row314Exact30ComplementWallet065
import Collatz.Community.Ledger.Row314Exact30ComplementWallet166
import Collatz.Community.Ledger.Row314Exact30PositiveWallet016
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Carry024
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
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014

namespace CollatzConjecture.Row314Shared32DirectPage0745
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p1 : Price := ⟨(1098958933810,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1245 k⟩
private def p2 : Price := ⟨(3572860096306,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1581 k⟩
private def p3 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p4 : Price := ⟨(377713530408754,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1241 k⟩
private def p5 : Price := ⟨(694372879208242,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1243 k⟩
private def p6 : Price := ⟨(61054181609266,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1242 k⟩
private def p7 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p8 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p9 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p10 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p11 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p12 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p13 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p14 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p15 : Price := ⟨(32669690770,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry857 k⟩
private def p16 : Price := ⟨(71324396434,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry844 k⟩
private def p17 : Price := ⟨(261824792198194,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1062 k⟩
private def p18 : Price := ⟨(145916596018,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet310 k⟩
private def p19 : Price := ⟨(300535418674,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet311 k⟩
private def p20 : Price := ⟨(455154241330,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet312 k⟩
private def p21 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p22 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p23 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p24 : Price := ⟨(27291511954,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry77 k⟩
private def p25 : Price := ⟨(17900981650,13759414272),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry111 k⟩
private def p26 : Price := ⟨(1631203047730,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3995 k⟩
private def p27 : Price := ⟨(64611458866,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet101 k⟩
private def p28 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p29 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p30 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p31 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p32 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p33 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p34 : Price := ⟨(18618467986,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2252 k⟩
private def p35 : Price := ⟨(4122953362,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2251 k⟩
private def p36 : Price := ⟨(10365650578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1067 k⟩
private def p37 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p38 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p39 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p40 : Price := ⟨(162601537330,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet278 k⟩
private def p41 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p42 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p43 : Price := ⟨(95772804562,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1252 k⟩
private def p44 : Price := ⟨(1974297602985778,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1285 k⟩
private def p45 : Price := ⟨(3240934998183730,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1284 k⟩
private def p46 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p47 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p48 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p49 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p50 : Price := ⟨(20184893074,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry1 k⟩
private def p51 : Price := ⟨(34680407698,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry916 k⟩
private def p52 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p53 : Price := ⟨(25016731282,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry648 k⟩
private def p54 : Price := ⟨(6765993483752242,10133099161583616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet581 k⟩
private def p55 : Price := ⟨(10521216658,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry193 k⟩
private def p56 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p57 : Price := ⟨(52587464338,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1497 k⟩
private def p58 : Price := ⟨(81450340498,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1991 k⟩
private def p59 : Price := ⟨(23596435090,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry735 k⟩
private def p60 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p61 : Price := ⟨(66504363922,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry815 k⟩
private def p62 : Price := ⟨(32399111890,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry719 k⟩
private def p63 : Price := ⟨(542354770,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry414 k⟩
private def p64 : Price := ⟨(42522110866,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1954 k⟩
private def p65 : Price := ⟨(197140933522,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2058 k⟩
private def p66 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p67 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p68 : Price := ⟨(1791894322,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1569 k⟩
private def p69 : Price := ⟨(66131292178,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1988 k⟩
private def p70 : Price := ⟨(14558143762,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2374 k⟩
private def p71 : Price := ⟨(15737325202,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2354 k⟩
private def p72 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p73 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p74 : Price := ⟨(1241810578,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry918 k⟩
private def p75 : Price := ⟨(13321406098,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1484 k⟩
private def p76 : Price := ⟨(6073648786,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1485 k⟩
private def p77 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p78 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p79 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p80 : Price := ⟨(51664178962,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry705 k⟩
private def p81 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p82 : Price := ⟨(18246664594,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry378 k⟩
private def p83 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p84 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p85 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p86 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p87 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p88 : Price := ⟨(6137718418,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry999 k⟩
private def p89 : Price := ⟨(13385475730,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry998 k⟩
private def p90 : Price := ⟨(12614730130,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry370 k⟩
private def p91 : Price := ⟨(48759151762,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1892 k⟩
private def p92 : Price := ⟨(3721799314,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1237 k⟩
private def p93 : Price := ⟨(1011609298,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k⟩
private def p94 : Price := ⟨(103905154450,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1634 k⟩
private def p95 : Price := ⟨(18217313938,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1238 k⟩
private def p96 : Price := ⟨(15332154130,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2362 k⟩
private def p97 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p98 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p99 : Price := ⟨(74813055634,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1891 k⟩
private def p100 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p101 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p102 : Price := ⟨(1006058386,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1188 k⟩
private def p103 : Price := ⟨(91069353874,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry484 k⟩
private def p104 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p105 : Price := ⟨(684058575250,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry163 k⟩
private def p106 : Price := ⟨(114564006802,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1967 k⟩
private def p107 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p108 : Price := ⟨(8572364118217522,10133099161583616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray392 k⟩
private def p109 : Price := ⟨(77270271634,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1233 k⟩
private def p110 : Price := ⟨(48279242386,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1232 k⟩
private def p111 : Price := ⟨(78971118994,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1592 k⟩
private def p112 : Price := ⟨(87035427730,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry68 k⟩
private def p113 : Price := ⟨(48380722066,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry67 k⟩
private def p114 : Price := ⟨(125690133394,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry499 k⟩
private def p115 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p116 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p117 : Price := ⟨(126330130,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1672 k⟩
private def p118 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p119 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p120 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p121 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p122 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p123 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p124 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p125 : Price := ⟨(1430746619698,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet76 k⟩
private def p126 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p127 : Price := ⟨(1773463186,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1269 k⟩
private def p128 : Price := ⟨(565503634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry281 k⟩
private def p129 : Price := ⟨(1018488466,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry310 k⟩
private def p130 : Price := ⟨(716498578,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry387 k⟩
private def p131 : Price := ⟨(1169483410,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry386 k⟩
private def p132 : Price := ⟨(4972708882,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry92 k⟩
private def p133 : Price := ⟨(2981422738,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2061 k⟩
private def p134 : Price := ⟨(162899218,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1096 k⟩
private def p135 : Price := ⟨(469861366834,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet159 k⟩
private def p136 : Price := ⟨(67715090578,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry162 k⟩
private def p137 : Price := ⟨(24497500690,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry357 k⟩
private def p138 : Price := ⟨(2666778418,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet225 k⟩
private def p139 : Price := ⟨(334587538,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry321 k⟩
private def p140 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def p141 : Price := ⟨(1691399890,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry500 k⟩
private def p142 : Price := ⟨(55153487890,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2025 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141, p142]
private def entries : Array Entry := #[
  ⟨920,59049,0,36795969590005034278,2361183241434822606848,false,96⟩,
  ⟨20603,531441,1,93736624363324215359870,2417851639229258349412352,false,118⟩,
  ⟨197750,531441,2,899687170773076998497320,2417851639229258349412352,false,118⟩,
  ⟨374897,531441,3,53301178661963430676086,75557863725914323419136,false,103⟩,
  ⟨79652,531441,4,2831146925780534971919,18889465931478580854784,false,119⟩,
  ⟨256799,531441,5,9127635569606728590180,18889465931478580854784,false,119⟩,
  ⟨433946,531441,6,15424124213432922208442,18889465931478580854784,false,119⟩,
  ⟨138701,177147,7,59159717684671194136079,75557863725914323419136,false,103⟩,
  ⟨40286,59049,8,1610918130546553438844,2361183241434822606848,false,96⟩,
  ⟨7481,59049,9,19145578437296838509204,151115727451828646838272,true,102⟩,
  ⟨27164,531441,10,30896661150180616646795,604462909807314587353088,false,97⟩,
  ⟨204311,531441,11,464768595505237624862321,1208925819614629174706176,false,114⟩,
  ⟨381458,531441,12,433871934355057008215520,604462909807314587353088,false,97⟩,
  ⟨86213,531441,13,3137894613898453821064058,19342813113834066795298816,false,113⟩,
  ⟨263360,531441,14,599093686573529755385230,1208925819614629174706176,true,112⟩,
  ⟨440507,1594323,15,1304777291378133003846,4722366482869645213696,false,104⟩,
  ⟨971948,1594323,16,2878899452334681408411,4722366482869645213696,false,104⟩,
  ⟨1503389,1594323,17,17812086453164919251907,18889465931478580854784,false,119⟩,
  ⟨145262,531441,18,1290794939206818337263,4722366482869645213696,false,106⟩,
  ⟨322409,531441,19,2864917100163366741828,4722366482869645213696,false,106⟩,
  ⟨499556,531441,20,4439039261119915146393,4722366482869645213696,false,106⟩,
  ⟨46847,59049,21,959115173908127491211091,1208925819614629174706176,true,115⟩,
  ⟨14042,177147,21,12266227992177785113452787,154742504910672534362390528,true,122⟩,
  ⟨73091,177147,22,997610358787530675535150,2417851639229258349412352,false,112⟩,
  ⟨132140,177147,23,14428487241578267669380278,19342813113834066795298816,true,109⟩,
  ⟨33725,177147,9,14729919824459588910191642,77371252455336267181195264,true,111⟩,
  ⟨92774,177147,24,154572819937025749094,295147905179352825856,true,101⟩,
  ⟨151823,531441,25,10792766079863894373531,37778931862957161709568,false,96⟩,
  ⟨328970,1594323,26,487202986823255866876,2361183241434822606848,true,111⟩,
  ⟨860411,1594323,27,326211601229191697704661,604462909807314587353088,true,112⟩,
  ⟨1391852,1594323,28,527699237831629893489010,604462909807314587353088,false,106⟩,
  ⟨506117,531441,29,71957441310337337693156,75557863725914323419136,false,107⟩,
  ⟨53408,59049,30,2135625517532069573699,2361183241434822606848,false,96⟩,
  ⟨3107,531441,23,231613569383282749500657229,39614081257132168796771975168,true,120⟩,
  ⟨180254,531441,31,102510889600835207736395,302231454903657293676544,false,107⟩,
  ⟨357401,531441,32,203254707902054305628576,302231454903657293676544,false,107⟩,
  ⟨62156,531441,33,141393376266756569899764,1208925819614629174706176,false,113⟩,
  ⟨239303,531441,21,69679187132369019067966671,154742504910672534362390528,true,122⟩,
  ⟨416450,1594323,34,39472663444854556376550,151115727451828646838272,false,106⟩,
  ⟨947891,1594323,35,89844572595464105322641,151115727451828646838272,false,106⟩,
  ⟨1479332,1594323,36,280432963492147308537459,302231454903657293676544,false,104⟩,
  ⟨121205,531441,37,8822990954721558413525492,38685626227668133590597632,false,117⟩,
  ⟨298352,531441,9,21718199697277602943724691,38685626227668133590597632,true,110⟩,
  ⟨475499,531441,38,34613408439833647473923591,38685626227668133590597632,false,117⟩,
  ⟨22790,177147,28,4976958293237934356911126,38685626227668133590597632,false,112⟩,
  ⟨81839,1594323,39,496449084327610524641956,9671406556917033397649408,false,106⟩,
  ⟨613280,1594323,40,465031408745827707148969,1208925819614629174706176,false,113⟩,
  ⟨1144721,4782969,41,592559228211680664724611938,2475880078570760549798248448,false,120⟩,
  ⟨2739044,4782969,28,692310833855111091141290,1208925819614629174706176,false,107⟩,
  ⟨4333367,4782969,41,2243145947258854364590101346,2475880078570760549798248448,false,120⟩,
  ⟨258986,531441,42,2356574719310921353237812,4835703278458516698824704,false,107⟩,
  ⟨436133,1594323,43,1291821553427873346195,4722366482869645213696,true,103⟩,
  ⟨967574,1594323,44,11463774857537687003043,18889465931478580854784,false,121⟩,
  ⟨1499015,1594323,45,17760263501363880621304,18889465931478580854784,false,121⟩,
  ⟨140888,1594323,46,109395113878577861039321588,1237940039285380274899124224,false,122⟩,
  ⟨672329,1594323,47,16313806051261602687678048,38685626227668133590597632,true,115⟩,
  ⟨1203770,4782969,48,19016285673058364074138,75557863725914323419136,false,115⟩,
  ⟨2798093,4782969,49,45263094014323853872316589,77371252455336267181195264,true,116⟩,
  ⟨4392416,4782969,28,1136856183990975086923439058,1237940039285380274899124224,false,117⟩,
  ⟨318035,1594323,50,942016628770862589625,4722366482869645213696,false,101⟩,
  ⟨849476,1594323,51,2516138789727410994190,4722366482869645213696,false,101⟩,
  ⟨1380917,1594323,52,1072237366656095852627529318,1237940039285380274899124224,false,116⟩,
  ⟨495182,1594323,53,1466724015756378724480,4722366482869645213696,false,101⟩,
  ⟨1026623,1594323,54,12163384706851708516183,18889465931478580854784,false,124⟩,
  ⟨1558064,1594323,55,4614968337669475533611,4722366482869645213696,false,101⟩,
  ⟨42473,177147,56,289855037731977579176384,1208925819614629174706176,false,115⟩,
  ⟨101522,1594323,57,18794225014563095994,295147905179352825856,false,98⟩,
  ⟨632963,1594323,58,29997276179032927047663,75557863725914323419136,true,109⟩,
  ⟨1164404,1594323,59,215559495134131646565,295147905179352825856,false,98⟩,
  ⟨278669,1594323,60,6603319897748205366149,37778931862957161709568,false,109⟩,
  ⟨810110,1594323,13,2516097064684826473617437458,4951760157141521099596496896,false,121⟩,
  ⟨1341551,1594323,61,496707413641452809987,590295810358705651712,false,103⟩,
  ⟨455816,531441,62,8100734245224250833743,9444732965739290427392,true,104⟩,
  ⟨160571,531441,63,713415093842272371298,2361183241434822606848,false,96⟩,
  ⟨337718,531441,64,375119043580136643395,590295810358705651712,false,102⟩,
  ⟨514865,531441,65,571884313699705193965,590295810358705651712,false,102⟩,
  ⟨9668,177147,33,128866964749005263616,2361183241434822606848,true,104⟩,
  ⟨68717,177147,29,937910318312734173080308,2417851639229258349412352,false,112⟩,
  ⟨127766,531441,66,36330434681718478254541,151115727451828646838272,true,107⟩,
  ⟨304913,1594323,67,7398600007025324987786422,38685626227668133590597632,false,110⟩,
  ⟨836354,1594323,9,5195215039892830596604529571,9903520314283042199192993792,true,118⟩,
  ⟨1367795,1594323,68,63303027138018444153,73786976294838206464,false,96⟩,
  ⟨482060,1594323,21,91382835321958384097807,302231454903657293676544,true,113⟩,
  ⟨1013501,1594323,69,187623685178884259755,295147905179352825856,false,101⟩,
  ⟨1544942,1594323,70,572012640477337070082,590295810358705651712,false,101⟩,
  ⟨29351,177147,60,200304977019782825494445,1208925819614629174706176,false,114⟩,
  ⟨88400,177147,21,75410031278082402132895,151115727451828646838272,true,112⟩,
  ⟨147449,177147,28,32200176749745139476220234,38685626227668133590597632,false,112⟩,
  ⟨49034,177147,49,2677040544704599648138797,9671406556917033397649408,true,113⟩,
  ⟨108083,1594323,71,40017650894799877798,590295810358705651712,false,97⟩,
  ⟨639524,4782969,72,161643807412475513766828,1208925819614629174706176,true,106⟩,
  ⟨2233847,4782969,73,2258476322469407621342212,4835703278458516698824704,false,117⟩,
  ⟨3828170,4782969,46,61926038644622611001874420,77371252455336267181195264,false,118⟩,
  ⟨1170965,1594323,74,433548191133936978940,590295810358705651712,false,97⟩,
  ⟨285230,1594323,75,105606074267989394655,590295810358705651712,false,97⟩,
  ⟨816671,1594323,76,302371344387557945226,590295810358705651712,false,97⟩,
  ⟨1348112,1594323,77,1996546458028505983187,2361183241434822606848,false,98⟩,
  ⟨462377,1594323,9,44877610389649204579532771,154742504910672534362390528,true,112⟩,
  ⟨993818,1594323,78,1471839071042989848332,2361183241434822606848,false,98⟩,
  ⟨1525259,1594323,79,2258900151521264050615,2361183241434822606848,false,98⟩,
  ⟨167132,1594323,80,15841397423580940821594,151115727451828646838272,true,109⟩,
  ⟨698573,4782969,48,2825101080498794230087898,19342813113834066795298816,false,123⟩,
  ⟨2292896,4782969,9,37090821807107265980750019,77371252455336267181195264,true,111⟩,
  ⟨3887219,4782969,81,1965038727881854845035880,2417851639229258349412352,false,116⟩,
  ⟨1230014,1594323,82,29146303931200009678443,37778931862957161709568,false,106⟩,
  ⟨344279,43046721,9,9900800775848378106146659,1237940039285380274899124224,true,115⟩,
  ⟨14693186,43046721,83,211273740268820901536260682,618970019642690137449562112,false,121⟩,
  ⟨29042093,43046721,72,13363106564790963648622337453,19807040628566084398385987584,false,120⟩,
  ⟨5127248,14348907,21,7077585313429416948557035727,19807040628566084398385987584,true,129⟩,
  ⟨9910217,14348907,60,3339827194730984313481208,4835703278458516698824704,false,116⟩,
  ⟨1938602,4782969,84,1959976120095425109069120,4835703278458516698824704,false,110⟩,
  ⟨3532925,4782969,72,228600141626555563222017375,309485009821345068724781056,false,114⟩,
  ⟨875720,4782969,9,226656100236566544610778260,1237940039285380274899124224,true,115⟩,
  ⟨2470043,4782969,85,39956423749897498098572061,77371252455336267181195264,false,118⟩,
  ⟨4064366,4782969,56,65746841235009587158969888,77371252455336267181195264,false,121⟩,
  ⟨1407161,1594323,86,2185229960942986117597419084,2475880078570760549798248448,true,118⟩,
  ⟨521426,1594323,87,101217628550459337630354676,309485009821345068724781056,false,114⟩,
  ⟨1052867,1594323,23,25547412311363461733993494,38685626227668133590597632,true,110⟩,
  ⟨1584308,1594323,33,38442621053919506264192740,38685626227668133590597632,false,118⟩,
  ⟨16229,531441,88,9013258163052414698,295147905179352825856,false,96⟩,
  ⟨193376,531441,89,107395893222836689983,295147905179352825856,false,96⟩,
  ⟨370523,531441,90,210717212961403868435404,302231454903657293676544,false,107⟩,
  ⟨75278,177147,91,1959725149202211240,4611686018427387904,false,96⟩,
  ⟨134327,531441,92,74601681536241931555,295147905179352825856,false,96⟩,
  ⟨311474,1594323,93,59045313398110278601557,302231454903657293676544,false,106⟩,
  ⟨842915,1594323,94,9986820731208086030858,18889465931478580854784,false,108⟩,
  ⟨1374356,1594323,21,521065900001096948771830,604462909807314587353088,true,114⟩,
  ⟨488621,531441,95,271366951655810482125,295147905179352825856,false,96⟩,
  ⟨35912,177147,3,3921280118014083237366412,19342813113834066795298816,false,111⟩,
  ⟨94961,531441,96,206011225567104528,1152921504606846976,false,92⟩,
  ⟨272108,4782969,28,275108311140057150905194,4835703278458516698824704,false,109⟩,
  ⟨1866431,4782969,97,943504701979781358590066,2417851639229258349412352,false,113⟩,
  ⟨3460754,4782969,46,3498910496779068283454996,4835703278458516698824704,false,114⟩,
  ⟨803549,1594323,28,38081656659994953421726,75557863725914323419136,false,103⟩,
  ⟨1334990,1594323,41,4049127119059182585265496,4835703278458516698824704,false,111⟩,
  ⟨449255,531441,98,1996033150917978478721,2361183241434822606848,false,103⟩,
  ⟨154010,177147,38,16816488860570127767565623,19342813113834066795298816,false,116⟩,
  ⟨55595,177147,99,361828897899792034,1152921504606846976,false,93⟩,
  ⟨114644,531441,13,509362221125682763298,2361183241434822606848,false,100⟩,
  ⟨291791,531441,32,1296423301603956965581,2361183241434822606848,false,100⟩,
  ⟨468938,531441,31,2083484382082231167864,2361183241434822606848,false,100⟩,
  ⟨173693,1594323,7,526824731046188940442564,4835703278458516698824704,false,109⟩,
  ⟨705134,1594323,100,133670363991605906669835,302231454903657293676544,false,111⟩,
  ⟨1236575,1594323,101,3750626916685200072992366,4835703278458516698824704,false,114⟩,
  ⟨350840,1594323,102,4156738653591240088024,18889465931478580854784,false,104⟩,
  ⟨882281,1594323,86,669006547034715757202271,1208925819614629174706176,false,107⟩,
  ⟨1413722,1594323,103,66998863764974509298186,75557863725914323419136,false,110⟩,
  ⟨527987,1594323,28,3202850919185051969251444,9671406556917033397649408,false,110⟩,
  ⟨1059428,1594323,104,100416454762875985965647,151115727451828646838272,false,111⟩,
  ⟨1590869,4782969,32,804204607538589519529272,2417851639229258349412352,false,110⟩,
  ⟨3185192,4782969,31,1610155153948342302666723,2417851639229258349412352,false,110⟩,
  ⟨4779515,4782969,13,2416105700358095085804173,2417851639229258349412352,false,110⟩,
  ⟨5294,6561,85,59540183977081053533,73786976294838206464,false,98⟩,
  ⟨1638,6561,105,1151481879093319512,4611686018427387904,false,95⟩,
  ⟨3825,177147,106,3186619913365865263,147573952589676412928,false,101⟩,
  ⟨62874,177147,107,53635007941896194976161,151115727451828646838272,false,112⟩,
  ⟨121923,531441,28,554703557826697300918686,2417851639229258349412352,false,108⟩,
  ⟨299070,531441,108,41523867927137758912,73786976294838206464,false,116⟩,
  ⟨476217,1594323,87,5916275099364564629349959614,19807040628566084398385987584,false,120⟩,
  ⟨1007658,4782969,28,1043218497962771619067662706,4951760157141521099596496896,false,119⟩,
  ⟨2601981,4782969,37,657667289309068681380166,1208925819614629174706176,false,112⟩,
  ⟨4196304,4782969,28,33940562000446242334364244,38685626227668133590597632,false,112⟩,
  ⟨1539099,1594323,28,149382569154234017408390036,154742504910672534362390528,false,114⟩,
  ⟨23508,59049,109,58751177269989733433,147573952589676412928,false,97⟩,
  ⟨43191,59049,110,107942494799881871076,147573952589676412928,false,97⟩,
  ⟨10386,19683,28,4983737392011835201046,9444732965739290427392,true,100⟩,
  ⟨16947,177147,28,57827425521243960961228,604462909807314587353088,false,106⟩,
  ⟨75996,177147,9,16596163975915658031719779,38685626227668133590597632,true,110⟩,
  ⟨135045,177147,28,3686421589808962820239879,4835703278458516698824704,false,109⟩,
  ⟨36630,59049,111,183090777913168983724,295147905179352825856,false,100⟩,
  ⟨56313,177147,112,11728058873873052458,36893488147419103232,false,97⟩,
  ⟨115362,177147,113,24025888256346086869,36893488147419103232,false,97⟩,
  ⟨174411,177147,114,36323717638819121279,36893488147419103232,false,97⟩,
  ⟨6012,1594323,115,4558866716554699317137,1208925819614629174706176,true,115⟩,
  ⟨537453,1594323,28,52164369909943179633390418,154742504910672534362390528,false,114⟩,
  ⟨1068894,1594323,116,202627353281576870613646,302231454903657293676544,true,105⟩,
  ⟨183159,531441,117,416651873354540489520134,1208925819614629174706176,false,108⟩,
  ⟨360306,1594323,14,69941516506403573852913322,309485009821345068724781056,true,120⟩,
  ⟨891747,1594323,23,173103186446851930094509950,309485009821345068724781056,false,113⟩,
  ⟨1423188,4782969,21,368353141849733715114804895,1237940039285380274899124224,true,125⟩,
  ⟨3017511,4782969,28,97624977701440892510147444,154742504910672534362390528,false,114⟩,
  ⟨4611834,4782969,21,78226817114001936550956532162451,81129638414606681695789005144064,true,141⟩,
  ⟨65061,531441,72,148001691217956228474320,1208925819614629174706176,false,106⟩,
  ⟨242208,531441,28,68872120552854077505380,151115727451828646838272,false,104⟩,
  ⟨419355,531441,118,476976118813854505805885,604462909807314587353088,true,116⟩,
  ⟨124110,14348907,119,1338438078986658887097753,154742504910672534362390528,false,113⟩,
  ⟨4907079,14348907,46,105838546098421674015789630,309485009821345068724781056,false,120⟩,
  ⟨9690048,14348907,28,209000216038870030257383316,309485009821345068724781056,false,115⟩,
  ⟨1718433,4782969,28,56930456788156574496860953650,158456325028528675187087900672,false,124⟩,
  ⟨3312756,4782969,120,3429663493677066652892403348,4951760157141521099596496896,false,119⟩,
  ⟨655551,1594323,84,15906694420276027026169616,38685626227668133590597632,false,113⟩,
  ⟨1186992,1594323,9,29493148838740041273721665507,39614081257132168796771975168,true,120⟩,
  ⟨301257,531441,121,1338480577131103028449,2361183241434822606848,false,95⟩,
  ⟨478404,531441,12,4353109314784004568538528,4835703278458516698824704,false,100⟩,
  ⟨25695,531441,11,7306453813220184349047,151115727451828646838272,true,111⟩,
  ⟨202842,1594323,86,630001532532924233538364426,4951760157141521099596496896,false,119⟩,
  ⟨734283,1594323,9,142536765723756120837741451,309485009821345068724781056,false,113⟩,
  ⟨1265724,1594323,28,3839038057253194954364607,4835703278458516698824704,false,109⟩,
  ⟨379989,1594323,98,37766307377556761605126082670,158456325028528675187087900672,false,129⟩,
  ⟨911430,1594323,28,88461994518619453125802874,154742504910672534362390528,false,114⟩,
  ⟨1442871,4782969,38,11396714639391571553271,37778931862957161709568,false,107⟩,
  ⟨3037194,4782969,52,786094225065376441623970414,1237940039285380274899124224,false,116⟩,
  ⟨4631517,4782969,3,36582669214696346026316,37778931862957161709568,false,102⟩,
  ⟨84744,531441,60,12048545098378350332205,75557863725914323419136,false,110⟩,
  ⟨261891,531441,122,595751994778929996883967,1208925819614629174706176,false,113⟩,
  ⟨439038,531441,123,1997454535967612776905439,2417851639229258349412352,false,105⟩,
  ⟨143793,531441,7,669904512291524066996630473,2475880078570760549798248448,false,118⟩,
  ⟨320940,531441,28,47846331898083549341740241394,79228162514264337593543950336,false,123⟩,
  ⟨498087,531441,14,141631544881512314871956,151115727451828646838272,false,109⟩,
  ⟨45378,59049,21,59458556656430698540808239,77371252455336267181195264,true,121⟩,
  ⟨12573,1594323,124,4766935044727203927503,604462909807314587353088,false,110⟩,
  ⟨544014,1594323,28,3300073146354646395389930,9671406556917033397649408,false,110⟩,
  ⟨1075455,1594323,46,6523875331993657527939732,9671406556917033397649408,false,115⟩,
  ⟨189720,531441,23,27620920542287335368557581,77371252455336267181195264,true,111⟩,
  ⟨366867,4782969,119,6077023348895223401695120625,79228162514264337593543950336,false,122⟩,
  ⟨1961190,4782969,28,495703290613555947869005,1208925819614629174706176,false,107⟩,
  ⟨3555513,4782969,29,230061712337518678896058048,309485009821345068724781056,false,119⟩,
  ⟨898308,4782969,28,116251191540209503653472176,618970019642690137449562112,false,116⟩,
  ⟨2492631,14348907,72,3440795001825132972124366149,19807040628566084398385987584,true,120⟩,
  ⟨7275600,14348907,41,39231022960991514732759048,77371252455336267181195264,false,115⟩,
  ⟨12058569,14348907,60,507980003485184404634043,604462909807314587353088,false,113⟩,
  ⟨4086954,4782969,122,528897871302002928619847182,618970019642690137449562112,false,122⟩,
  ⟨1429749,4782969,28,740102552668700297924798346,2475880078570760549798248448,false,118⟩,
  ⟨3024072,4782969,29,25046334595076594365720892628,39614081257132168796771975168,false,126⟩,
  ⟨4618395,4782969,72,2390689271715873997790305189,2475880078570760549798248448,false,117⟩,
  ⟨71622,177147,125,977560208019932124527866,2417851639229258349412352,false,121⟩,
  ⟨130671,531441,126,37156474050618435576360,151115727451828646838272,true,106⟩,
  ⟨307818,531441,127,700227065609823876179607,1208925819614629174706176,false,104⟩,
  ⟨484965,531441,115,70604949684140817135893294,77371252455336267181195264,true,121⟩,
  ⟨32256,177147,122,27516240234172725152262,151115727451828646838272,false,110⟩,
  ⟨91305,177147,128,623105195078258192786829,1208925819614629174706176,false,104⟩,
  ⟨150354,177147,129,1026080468283134584355554,1208925819614629174706176,false,104⟩,
  ⟨51939,177147,130,354455012941673931741012,1208925819614629174706176,false,104⟩,
  ⟨110988,177147,131,757430286146550323309737,1208925819614629174706176,false,104⟩,
  ⟨170037,531441,132,24175115819821389893301,75557863725914323419136,false,106⟩,
  ⟨347184,531441,28,101091472169218384622277270,154742504910672534362390528,false,114⟩,
  ⟨524331,531441,133,1192752399526895021430271,1208925819614629174706176,false,104⟩,
  ⟨19134,59049,9,50142666685895826253891162,154742504910672534362390528,true,112⟩,
  ⟨38817,59049,134,24834839271513672943039,37778931862957161709568,true,105⟩,
  ⟨58500,531441,135,34067630361409818332329123,309485009821345068724781056,true,124⟩,
  ⟨235647,1594323,48,178683984768044498143129,1208925819614629174706176,false,119⟩,
  ⟨767088,1594323,136,18176851811653777803495,37778931862957161709568,true,109⟩,
  ⟨1298529,1594323,137,15384914549653082520008,18889465931478580854784,false,106⟩,
  ⟨412794,531441,107,939027227509009885998114,1208925819614629174706176,false,115⟩,
  ⟨117549,531441,138,273819414699570414984778060,1237940039285380274899124224,true,119⟩,
  ⟨294696,531441,139,83797130671553203119037,151115727451828646838272,false,101⟩,
  ⟨471843,4782969,87,15265455197543850901632336,154742504910672534362390528,false,113⟩,
  ⟨2066166,4782969,9,133692580335536058044858211,309485009821345068724781056,true,113⟩,
  ⟨3660489,4782969,140,115651489392570514788306,151115727451828646838272,false,110⟩,
  ⟨1003284,1594323,21,194754401125711461651387263,309485009821345068724781056,true,123⟩,
  ⟨1534725,1594323,32,1163734652602186788644458,1208925819614629174706176,false,109⟩,
  ⟨176598,1594323,97,133908954411947121302160,1208925819614629174706176,true,112⟩,
  ⟨708039,1594323,141,16777632113025734777215,37778931862957161709568,true,105⟩,
  ⟨1239480,1594323,31,7518876006573599235516873,9671406556917033397649408,false,112⟩,
  ⟨353745,531441,60,804702136440717755475206,1208925819614629174706176,false,114⟩,
  ⟨530892,531441,142,4717489881428102136890,4722366482869645213696,false,106⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover920_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.split (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.split (.leaf 4) (.leaf 5) (.leaf 6)) (.leaf 7)) (.leaf 8)) (.split (.leaf 9) (.split (.split (.leaf 10) (.leaf 11) (.leaf 12)) (.split (.leaf 13) (.leaf 14) (.split (.leaf 15) (.leaf 16) (.leaf 17))) (.split (.leaf 18) (.leaf 19) (.leaf 20))) (.leaf 21)) (.split (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.split (.leaf 25) (.leaf 26) (.split (.leaf 27) (.split (.leaf 28) (.leaf 29) (.leaf 30)) (.leaf 31))) (.leaf 32))) (.split (.split (.split (.split (.leaf 33) (.leaf 34) (.leaf 35)) (.split (.leaf 36) (.leaf 37) (.split (.leaf 38) (.leaf 39) (.leaf 40))) (.split (.leaf 41) (.leaf 42) (.leaf 43))) (.split (.leaf 44) (.split (.split (.leaf 45) (.leaf 46) (.split (.leaf 47) (.leaf 48) (.leaf 49))) (.leaf 50) (.split (.leaf 51) (.leaf 52) (.leaf 53))) (.split (.split (.leaf 54) (.leaf 55) (.split (.leaf 56) (.leaf 57) (.leaf 58))) (.split (.leaf 59) (.leaf 60) (.leaf 61)) (.split (.leaf 62) (.leaf 63) (.leaf 64)))) (.split (.leaf 65) (.split (.split (.leaf 66) (.leaf 67) (.leaf 68)) (.split (.leaf 69) (.leaf 70) (.leaf 71)) (.leaf 72)) (.split (.leaf 73) (.leaf 74) (.leaf 75)))) (.split (.split (.leaf 76) (.leaf 77) (.split (.leaf 78) (.split (.leaf 79) (.leaf 80) (.leaf 81)) (.split (.leaf 82) (.leaf 83) (.leaf 84)))) (.split (.leaf 85) (.leaf 86) (.leaf 87)) (.split (.leaf 88) (.split (.split (.leaf 89) (.split (.leaf 90) (.leaf 91) (.leaf 92)) (.leaf 93)) (.split (.leaf 94) (.leaf 95) (.leaf 96)) (.split (.leaf 97) (.leaf 98) (.leaf 99))) (.split (.split (.leaf 100) (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.leaf 104)) (.split (.split (.split (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.leaf 108) (.leaf 109)) (.leaf 110) (.leaf 111)) (.split (.leaf 112) (.leaf 113) (.leaf 114)) (.leaf 115)) (.split (.leaf 116) (.leaf 117) (.leaf 118))))) (.split (.split (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.leaf 122) (.split (.leaf 123) (.split (.leaf 124) (.leaf 125) (.leaf 126)) (.leaf 127))) (.split (.leaf 128) (.split (.leaf 129) (.split (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133) (.leaf 134)) (.leaf 135)) (.leaf 136)) (.split (.leaf 137) (.split (.leaf 138) (.leaf 139) (.leaf 140)) (.split (.split (.leaf 141) (.leaf 142) (.leaf 143)) (.split (.leaf 144) (.leaf 145) (.leaf 146)) (.split (.leaf 147) (.leaf 148) (.split (.leaf 149) (.leaf 150) (.leaf 151))))))) (.leaf 152))
theorem sector920_2187 : Span 920 2187 := section_paid cover920_2187 paths (by decide +kernel)
private def cover1638_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 153) (.split (.split (.split (.leaf 154) (.leaf 155) (.split (.leaf 156) (.leaf 157) (.split (.leaf 158) (.split (.leaf 159) (.leaf 160) (.leaf 161)) (.leaf 162)))) (.leaf 163) (.leaf 164)) (.leaf 165) (.split (.split (.leaf 166) (.leaf 167) (.leaf 168)) (.leaf 169) (.split (.leaf 170) (.leaf 171) (.leaf 172)))) (.split (.split (.split (.split (.split (.leaf 173) (.leaf 174) (.leaf 175)) (.leaf 176) (.split (.leaf 177) (.leaf 178) (.split (.leaf 179) (.leaf 180) (.leaf 181)))) (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.split (.split (.split (.split (.leaf 185) (.leaf 186) (.leaf 187)) (.leaf 188) (.leaf 189)) (.leaf 190) (.leaf 191)) (.leaf 192) (.leaf 193))) (.split (.split (.leaf 194) (.split (.leaf 195) (.leaf 196) (.leaf 197)) (.split (.leaf 198) (.leaf 199) (.split (.leaf 200) (.leaf 201) (.leaf 202)))) (.split (.leaf 203) (.leaf 204) (.leaf 205)) (.split (.leaf 206) (.leaf 207) (.leaf 208))) (.leaf 209)) (.split (.split (.split (.split (.leaf 210) (.leaf 211) (.leaf 212)) (.leaf 213) (.split (.split (.leaf 214) (.leaf 215) (.leaf 216)) (.split (.leaf 217) (.split (.leaf 218) (.leaf 219) (.leaf 220)) (.leaf 221)) (.split (.leaf 222) (.leaf 223) (.leaf 224)))) (.leaf 225) (.split (.leaf 226) (.leaf 227) (.leaf 228))) (.split (.leaf 229) (.leaf 230) (.leaf 231)) (.split (.leaf 232) (.leaf 233) (.split (.leaf 234) (.leaf 235) (.leaf 236)))) (.split (.leaf 237) (.leaf 238) (.split (.split (.leaf 239) (.split (.leaf 240) (.leaf 241) (.leaf 242)) (.leaf 243)) (.split (.leaf 244) (.leaf 245) (.split (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.leaf 249) (.leaf 250))) (.split (.split (.leaf 251) (.leaf 252) (.leaf 253)) (.leaf 254) (.leaf 255))))))
theorem sector1638_2187 : Span 1638 2187 := section_paid cover1638_2187 paths (by decide +kernel)
#print axioms sector920_2187
end CollatzConjecture.Row314Shared32DirectPage0745
