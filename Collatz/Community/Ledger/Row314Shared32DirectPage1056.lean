import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C66
import Collatz.Community.Ledger.Row314Common34C71
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C80
import Collatz.Community.Ledger.Row314Common34C83
import Collatz.Community.Ledger.Row314Common34C85
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F17
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F32
import Collatz.Community.Ledger.Row314Common34F33
import Collatz.Community.Ledger.Row314Common34F48
import Collatz.Community.Ledger.Row314Exact30ComplementWallet013
import Collatz.Community.Ledger.Row314Exact30ComplementWallet053
import Collatz.Community.Ledger.Row314Exact30ComplementWallet068
import Collatz.Community.Ledger.Row314Exact30PositiveWallet003
import Collatz.Community.Ledger.Row314Exact30PositiveWallet006
import Collatz.Community.Ledger.Row314Exact30PositiveWallet020
import Collatz.Community.Ledger.Row314Exact62Wallet11
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry025
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor024

namespace CollatzConjecture.Row314Shared32DirectPage1056
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p1 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p2 : Price := ⟨(18108213778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry313 k⟩
private def p3 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p4 : Price := ⟨(4827498130,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry120 k⟩
private def p5 : Price := ⟨(1203619474,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry184 k⟩
private def p6 : Price := ⟨(895361842,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet254 k⟩
private def p7 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p8 : Price := ⟨(326609238322,347892350976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet544 k⟩
private def p9 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p10 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p11 : Price := ⟨(7982714674,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet277 k⟩
private def p12 : Price := ⟨(85292126002,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet279 k⟩
private def p13 : Price := ⟨(162601537330,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet278 k⟩
private def p14 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p15 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p16 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p17 : Price := ⟨(1568218258,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry93 k⟩
private def p18 : Price := ⟨(27451025938,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray491 k⟩
private def p19 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p20 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p21 : Price := ⟨(25852192786,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry879 k⟩
private def p22 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p23 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p24 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p25 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p26 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p27 : Price := ⟨(43075975474,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet599 k⟩
private def p28 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p29 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p30 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p31 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p32 : Price := ⟨(6222652210,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet434 k⟩
private def p33 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p34 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p35 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p36 : Price := ⟨(5110906258,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry545 k⟩
private def p37 : Price := ⟨(39912160402,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2684 k⟩
private def p38 : Price := ⟨(73764357778,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2288 k⟩
private def p39 : Price := ⟨(57172114,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry925 k⟩
private def p40 : Price := ⟨(80683943986,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet134 k⟩
private def p41 : Price := ⟨(54437004946,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2750 k⟩
private def p42 : Price := ⟨(12833732242,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1040 k⟩
private def p43 : Price := ⟨(961749010,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry945 k⟩
private def p44 : Price := ⟨(891233938,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1060 k⟩
private def p45 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p46 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p47 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p48 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p49 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p50 : Price := ⟨(3284811154,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry606 k⟩
private def p51 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p52 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p53 : Price := ⟨(149830354,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry709 k⟩
private def p54 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p55 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p56 : Price := ⟨(13844877202,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry502 k⟩
private def p57 : Price := ⟨(47963834002,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2683 k⟩
private def p58 : Price := ⟨(10979576722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry332 k⟩
private def p59 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p60 : Price := ⟨(9375378130,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry311 k⟩
private def p61 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p62 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p63 : Price := ⟨(132185465650,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet943 k⟩
private def p64 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p65 : Price := ⟨(163754112466,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry35 k⟩
private def p66 : Price := ⟨(86444701138,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry268 k⟩
private def p67 : Price := ⟨(47252205586,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry293 k⟩
private def p68 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p69 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p70 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p71 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p72 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p73 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p74 : Price := ⟨(63418936978,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray325 k⟩
private def p75 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p76 : Price := ⟨(11668571794,24461180928),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry984 k⟩
private def p77 : Price := ⟨(297576082,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry206 k⟩
private def p78 : Price := ⟨(6035457682,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry874 k⟩
private def p79 : Price := ⟨(33823389959218,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet372 k⟩
private def p80 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p81 : Price := ⟨(4289871250,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry246 k⟩
private def p82 : Price := ⟨(81638316370,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry305 k⟩
private def p83 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p84 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p85 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p86 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p87 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p88 : Price := ⟨(111920202178354,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1080 k⟩
private def p89 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p90 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p91 : Price := ⟨(63711992927026,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray160 k⟩
private def p92 : Price := ⟨(103294411526962,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1648 k⟩
private def p93 : Price := ⟨(24129574327090,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1285 k⟩
private def p94 : Price := ⟨(18663780088882,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray79 k⟩
private def p95 : Price := ⟨(995730706,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry460 k⟩
private def p96 : Price := ⟨(28970190226,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry41 k⟩
private def p97 : Price := ⟨(11032602418,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet193 k⟩
private def p98 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p99 : Price := ⟨(1156059707698,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet265 k⟩
private def p100 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p101 : Price := ⟨(536323474,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1055 k⟩
private def p102 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p103 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p104 : Price := ⟨(6169633394482,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1538 k⟩
private def p105 : Price := ⟨(217548082,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet590 k⟩
private def p106 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p107 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p108 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p109 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p110 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p111 : Price := ⟨(109714860946,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry278 k⟩
private def p112 : Price := ⟨(71060155282,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry195 k⟩
private def p113 : Price := ⟨(89045665426,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2128 k⟩
private def p114 : Price := ⟨(60054636178,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2575 k⟩
private def p115 : Price := ⟨(79381989010,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry616 k⟩
private def p116 : Price := ⟨(57921209650,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet348 k⟩
private def p117 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p118 : Price := ⟨(541757478813490,633318697598976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1053 k⟩
private def p119 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p120 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p121 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p122 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122]
private def entries : Array Entry := #[
  ⟨438,59049,0,8971422743919369668990,1208925819614629174706176,false,112⟩,
  ⟨20121,59049,1,421833416651566859507421481,1237940039285380274899124224,false,125⟩,
  ⟨39804,177147,2,1061096314002177282299,4722366482869645213696,false,103⟩,
  ⟨98853,177147,3,353693036492585055466306218100,633825300114114700748351602688,false,126⟩,
  ⟨157902,1594323,0,122605932406819290158221942,1237940039285380274899124224,true,122⟩,
  ⟨689343,1594323,4,1045415258141821709227732,2417851639229258349412352,false,108⟩,
  ⟨1220784,1594323,5,1851365804551574492365183,2417851639229258349412352,false,108⟩,
  ⟨335049,531441,6,1560928953964502590882092722,2475880078570760549798248448,true,118⟩,
  ⟨512196,531441,3,39095866384188857398310364616178,40564819207303340847894502572032,false,132⟩,
  ⟨6999,59049,7,2292744220995384003070586,19342813113834066795298816,false,115⟩,
  ⟨26682,177147,8,355645694672583262864,2361183241434822606848,false,103⟩,
  ⟨85731,531441,9,97510978146206503692600,604462909807314587353088,false,105⟩,
  ⟨262878,531441,10,597997229497289398953916,1208925819614629174706176,false,104⟩,
  ⟨440025,1594323,11,1303349612893445039743,4722366482869645213696,false,105⟩,
  ⟨971466,1594323,12,2877471773849993444308,4722366482869645213696,false,105⟩,
  ⟨1502907,1594323,13,4451593934806541848873,4722366482869645213696,false,105⟩,
  ⟨144780,177147,14,247010285520528853431078,302231454903657293676544,false,104⟩,
  ⟨46365,59049,15,1944057979334582852258508758,2475880078570760549798248448,true,116⟩,
  ⟨13560,59049,16,4337837576257869229917,18889465931478580854784,false,101⟩,
  ⟨33243,177147,17,56716406507115001856960,302231454903657293676544,false,104⟩,
  ⟨92292,1594323,18,8747790267129672208285,151115727451828646838272,false,109⟩,
  ⟨623733,4782969,19,315305063561275846156673,2417851639229258349412352,false,110⟩,
  ⟨2218056,4782969,20,4485022439884114517176498,9671406556917033397649408,false,115⟩,
  ⟨3812379,4782969,15,240900769547597676553946,302231454903657293676544,false,103⟩,
  ⟨1155174,1594323,21,3421612767760899065639,4722366482869645213696,false,101⟩,
  ⟨269439,531441,22,4788454996999910348183,9444732965739290427392,false,91⟩,
  ⟨446586,531441,23,7936699318913007157314,9444732965739290427392,false,91⟩,
  ⟨151341,177147,24,8068876347173537426291,9444732965739290427392,true,105⟩,
  ⟨52926,177147,25,180595358548376068975375,604462909807314587353088,true,114⟩,
  ⟨111975,177147,26,3056663961206514118076923,4835703278458516698824704,false,117⟩,
  ⟨171024,1594323,24,1062357914516143145950506302,9903520314283042199192993792,false,125⟩,
  ⟨702465,1594323,27,4161387779818048997575,9444732965739290427392,false,107⟩,
  ⟨1233906,1594323,28,14970126544345386612133800,19342813113834066795298816,true,110⟩,
  ⟨348171,531441,16,396011180520189015965730,604462909807314587353088,false,106⟩,
  ⟨525318,531441,29,597498817122627211750092,604462909807314587353088,false,111⟩,
  ⟨2625,59049,30,26873226550008373254957,604462909807314587353088,false,110⟩,
  ⟨22308,177147,26,311788698490807048928353316,2475880078570760549798248448,false,126⟩,
  ⟨81357,177147,31,568541029007196949430566151,1237940039285380274899124224,true,123⟩,
  ⟨140406,1594323,32,13308210025621071701347,151115727451828646838272,false,109⟩,
  ⟨671847,1594323,33,63680119176230620647438,151115727451828646838272,false,102⟩,
  ⟨1203288,1594323,34,3649664906458885426992809,4835703278458516698824704,true,110⟩,
  ⟨317553,4782969,1,41094958297303160172149418,618970019642690137449562112,false,124⟩,
  ⟨1911876,4782969,25,989673192712799490621346975,2475880078570760549798248448,true,126⟩,
  ⟨3506199,4782969,3,443107068417086508924335,604462909807314587353088,false,106⟩,
  ⟨848994,1594323,3,21094925745459596351976156182,39614081257132168796771975168,false,122⟩,
  ⟨1380435,1594323,35,130842664710376685908892,151115727451828646838272,false,110⟩,
  ⟨494700,531441,36,140668448378082312996222,151115727451828646838272,true,96⟩,
  ⟨41991,59049,20,880329727498003998358948972,1237940039285380274899124224,false,122⟩,
  ⟨9186,177147,15,7836314340346203209702,151115727451828646838272,true,102⟩,
  ⟨68235,531441,37,1212671322728244836578,9444732965739290427392,false,105⟩,
  ⟨245382,531441,38,2180457822320670822854,4722366482869645213696,false,102⟩,
  ⟨422529,1594323,39,625763330546203204570,2361183241434822606848,false,99⟩,
  ⟨953970,4782969,15,493817923204800807122657750,2475880078570760549798248448,true,116⟩,
  ⟨2548293,4782969,25,1319111282728387657055399444,2475880078570760549798248448,true,126⟩,
  ⟨4142616,4782969,3,16753161267593550835844958,19342813113834066795298816,false,111⟩,
  ⟨1485411,1594323,40,1126341371649408823877306,1208925819614629174706176,false,115⟩,
  ⟨127284,531441,41,1131043048349638553144,4722366482869645213696,false,102⟩,
  ⟨304431,531441,28,21641321674449495661679,37778931862957161709568,false,101⟩,
  ⟨481578,1594323,42,1426429123420911787425,4722366482869645213696,false,101⟩,
  ⟨1013019,1594323,43,375068910547182523998,590295810358705651712,false,96⟩,
  ⟨1544460,1594323,44,73194775125344137544892,75557863725914323419136,false,102⟩,
  ⟨28869,177147,29,50435995082511809587336032,309485009821345068724781056,false,120⟩,
  ⟨87918,177147,25,2399963515983752591077023,4835703278458516698824704,true,117⟩,
  ⟨146967,531441,45,10698305623475355086271798,38685626227668133590597632,false,124⟩,
  ⟨324114,531441,46,11796757183015699808235176,19342813113834066795298816,false,110⟩,
  ⟨501261,531441,47,35633518660729925924482,37778931862957161709568,true,100⟩,
  ⟨48552,1594323,48,4601954123046581760047,151115727451828646838272,true,105⟩,
  ⟨579993,1594323,34,54973863273656130706138,151115727451828646838272,true,105⟩,
  ⟨1111434,1594323,49,105345772424265679652229,151115727451828646838272,true,105⟩,
  ⟨225699,531441,50,64177771519749294226233,151115727451828646838272,true,96⟩,
  ⟨402846,1594323,51,152732907560478457563086,604462909807314587353088,false,111⟩,
  ⟨934287,1594323,52,354220544162916653347449,604462909807314587353088,false,113⟩,
  ⟨1465728,1594323,46,569045177103723365510987208,618970019642690137449562112,false,115⟩,
  ⟨107601,177147,53,2801193123108788598,4611686018427387904,true,85⟩,
  ⟨166650,177147,3,72786639569222826871096943,77371252455336267181195264,false,113⟩,
  ⟨15747,177147,54,110044718160759810579038661,1237940039285380274899124224,false,121⟩,
  ⟨74796,177147,55,15951275571366981065228,37778931862957161709568,false,102⟩,
  ⟨133845,177147,56,55750493865272203714,73786976294838206464,true,98⟩,
  ⟨35430,59049,55,2901487633765909596497837,4835703278458516698824704,false,109⟩,
  ⟨55113,531441,57,15304188119118296857,147573952589676412928,false,98⟩,
  ⟨232260,531441,58,1031928090384166951998,2361183241434822606848,false,98⟩,
  ⟨409407,531441,59,116415306935196233874031,151115727451828646838272,false,104⟩,
  ⟨114162,531441,60,126805175849662704285,590295810358705651712,false,99⟩,
  ⟨291309,1594323,9,883563031126647479928480,4835703278458516698824704,false,108⟩,
  ⟨822750,1594323,61,2555355262920860719312369049,4951760157141521099596496896,false,124⟩,
  ⟨1354191,1594323,62,2053682608382829306239190,2417851639229258349412352,false,107⟩,
  ⟨468456,531441,63,532823773274931000757577,604462909807314587353088,false,112⟩,
  ⟨173211,177147,64,36939571050787626459433,37778931862957161709568,false,101⟩,
  ⟨4812,177147,47,131361977941485497800250,4835703278458516698824704,true,107⟩,
  ⟨63861,177147,65,3404810685080060672023,9444732965739290427392,true,106⟩,
  ⟨122910,177147,66,6553055006993157481154,9444732965739290427392,true,106⟩,
  ⟨24495,59049,25,2005987026643962059675652,4835703278458516698824704,true,117⟩,
  ⟨44178,59049,67,55204591666617853178,73786976294838206464,false,98⟩,
  ⟨11373,177147,25,19403881210367187822756,302231454903657293676544,true,113⟩,
  ⟨70422,531441,29,40049233170528761904979,302231454903657293676544,false,110⟩,
  ⟨247569,1594323,68,93862034314498573198117,604462909807314587353088,false,107⟩,
  ⟨779010,4782969,25,6452012011070789364012024143,39614081257132168796771975168,true,130⟩,
  ⟨2373333,4782969,55,599875053816167570890378,1208925819614629174706176,false,107⟩,
  ⟨3967656,4782969,7,16045605232336703399345666,19342813113834066795298816,false,115⟩,
  ⟨1310451,1594323,55,15898793840619998872539085,19342813113834066795298816,false,111⟩,
  ⟨424716,531441,26,15458359665469885292119181,19342813113834066795298816,false,119⟩,
  ⟨129471,531441,16,2300953310550056079241,9444732965739290427392,true,100⟩,
  ⟨306618,4782969,69,2421865614428067950387,37778931862957161709568,false,102⟩,
  ⟨1900941,4782969,70,30029685804160910373820,75557863725914323419136,false,107⟩,
  ⟨3495264,4782969,71,59287342414375536592882939804295,81129638414606681695789005144064,false,138⟩,
  ⟨838059,1594323,72,20335179910079069273789950,38685626227668133590597632,true,120⟩,
  ⟨1369500,1594323,73,259612411348711826593658,302231454903657293676544,false,112⟩,
  ⟨483765,531441,25,17607561122562559380485633,19342813113834066795298816,true,119⟩,
  ⟨31056,59049,7,325540786037392714466571042,618970019642690137449562112,false,120⟩,
  ⟨50739,59049,25,2127456503673157707799031423,2475880078570760549798248448,true,126⟩,
  ⟨17934,531441,74,318725404160328458677,9444732965739290427392,false,103⟩,
  ⟨195081,1594323,9,18490505205724934761641,151115727451828646838272,false,103⟩,
  ⟨726522,4782969,55,752161197876122787378354570,4951760157141521099596496896,false,119⟩,
  ⟨2320845,4782969,25,586608378155101681456019,1208925819614629174706176,true,115⟩,
  ⟨3915168,4782969,3,129706708351055045987499401130,158456325028528675187087900672,false,124⟩,
  ⟨1257963,1594323,75,1907749176111104522461208,2417851639229258349412352,true,114⟩,
  ⟨372228,1594323,76,35281141589261451077007,151115727451828646838272,false,102⟩,
  ⟨903669,1594323,25,10963590494703488002956671,19342813113834066795298816,true,119⟩,
  ⟨1435110,1594323,77,1088199679123844391753517,1208925819614629174706176,false,103⟩,
  ⟨76983,177147,47,525365828402442519700963,1208925819614629174706176,true,105⟩,
  ⟨136032,531441,78,2417554952102392998098,9444732965739290427392,false,100⟩,
  ⟨313179,1594323,79,237474102357994231775094,1208925819614629174706176,false,123⟩,
  ⟨844620,1594323,80,640449375562870623343822,1208925819614629174706176,false,102⟩,
  ⟨1376061,1594323,81,65214040547984188432033,75557863725914323419136,true,95⟩,
  ⟨490326,531441,82,544627724745536663522,590295810358705651712,true,100⟩,
  ⟨37617,59049,0,100944699562075721035346019783,158456325028528675187087900672,false,129⟩,
  ⟨57300,177147,3,97760184333537597294517,302231454903657293676544,true,105⟩,
  ⟨116349,177147,83,99252001317378347593341,151115727451828646838272,false,102⟩,
  ⟨175398,177147,84,149623910467987896539431,151115727451828646838272,false,102⟩,
  ⟨655,531441,61,2980915828707492987914,2417851639229258349412352,false,113⟩,
  ⟨177802,531441,3,51771613583261457672023454,154742504910672534362390528,false,114⟩,
  ⟨354949,1594323,47,4205421897521388175163,18889465931478580854784,true,99⟩,
  ⟨886390,1594323,64,672122274646245234779193,1208925819614629174706176,false,106⟩,
  ⟨1417831,4782969,25,1467866518666064727173694223,4951760157141521099596496896,true,127⟩,
  ⟨3012154,4782969,85,48725831839269350422487383,77371252455336267181195264,false,115⟩,
  ⟨4606477,4782969,1,74516249324381439482885804,77371252455336267181195264,false,121⟩,
  ⟨59704,1594323,86,362174797287055672044884,9671406556917033397649408,false,115⟩,
  ⟨591145,1594323,3,3672040430516292407905053162,9903520314283042199192993792,false,120⟩,
  ⟨1122586,4782969,87,70935199672552895178589,302231454903657293676544,false,112⟩,
  ⟨2716909,4782969,19,180018497950865941406176350869,316912650057057350374175801344,false,127⟩,
  ⟨4311232,4782969,9,278960984345590877146062906,309485009821345068724781056,false,114⟩,
  ⟨236851,531441,88,16837213193360070893299,37778931862957161709568,false,118⟩,
  ⟨413998,531441,3,482184240840908113999008498,618970019642690137449562112,false,116⟩,
  ⟨118753,1594323,25,22511720004244833961647,302231454903657293676544,true,113⟩,
  ⟨650194,1594323,9,61627769152731965926914,151115727451828646838272,false,103⟩,
  ⟨1181635,4782969,47,74666452202227676582003,302231454903657293676544,true,103⟩,
  ⟨2775958,4782969,89,22991374975427775623880357386,39614081257132168796771975168,false,122⟩,
  ⟨4370281,4782969,3,35347723366997231662894578,38685626227668133590597632,false,112⟩,
  ⟨295900,4782969,3,9802960998029567213326500574,158456325028528675187087900672,false,124⟩,
  ⟨1890223,4782969,19,489232312558899418820493449,1237940039285380274899124224,false,119⟩,
  ⟨3484546,4782969,47,1803757984641385687573741027,2475880078570760549798248448,true,116⟩,
  ⟨827341,1594323,25,1284807156306222813057485863,2475880078570760549798248448,true,126⟩,
  ⟨1358782,1594323,25,257580629373756062376735,302231454903657293676544,true,113⟩,
  ⟨473047,1594323,26,91826447911312280804456540,309485009821345068724781056,false,123⟩,
  ⟨1004488,1594323,25,48747029462940159261510771,77371252455336267181195264,true,121⟩,
  ⟨1535929,4782969,1,1552863478084421840039810,4835703278458516698824704,false,117⟩,
  ⟨3130252,4782969,28,202544932537851354004141656,309485009821345068724781056,true,114⟩,
  ⟨4724575,4782969,69,152853301239149855122866483,154742504910672534362390528,false,114⟩,
  ⟨20338,531441,90,11295285222278106282,295147905179352825856,true,102⟩,
  ⟨197485,1594323,87,2395950727868413412819487,19342813113834066795298816,false,118⟩,
  ⟨728926,1594323,3,1131975052690743766773642866,2475880078570760549798248448,false,118⟩,
  ⟨1260367,4782969,1,326211402035721769451061401,1237940039285380274899124224,false,125⟩,
  ⟨2854690,4782969,61,23089315056172349825544969,38685626227668133590597632,false,117⟩,
  ⟨4449013,4782969,61,287876190389827154845953625,309485009821345068724781056,false,120⟩,
  ⟨374632,531441,25,3490676878050115200910865299,4951760157141521099596496896,true,127⟩,
  ⟨79387,4782969,7,5016404981631757051604,302231454903657293676544,false,109⟩,
  ⟨1673710,4782969,3,54149234320819637731219402,154742504910672534362390528,false,114⟩,
  ⟨3268033,4782969,61,211460138582087631704032377,309485009821345068724781056,false,120⟩,
  ⟨610828,1594323,16,57896516623057184523500,151115727451828646838272,false,104⟩,
  ⟨1142269,1594323,7,13858358499029341884107482,19342813113834066795298816,false,115⟩,
  ⟨256534,531441,71,583565852543619645426561,1208925819614629174706176,false,112⟩,
  ⟨433681,531441,28,63138632047903746367697413,77371252455336267181195264,false,112⟩,
  ⟨138436,177147,28,967420939490412700817635621,1237940039285380274899124224,false,116⟩,
  ⟨40021,1594323,91,463056023287701925,18446744073709551616,false,106⟩,
  ⟨571462,1594323,92,6611970714524219130,18446744073709551616,false,106⟩,
  ⟨1102903,1594323,93,12760885405760736336,18446744073709551616,false,106⟩,
  ⟨217168,531441,94,7538082761099622981,18446744073709551616,false,105⟩,
  ⟨394315,531441,25,229629712649293128528216871,309485009821345068724781056,true,123⟩,
  ⟨99070,177147,95,676096829084521892096405,1208925819614629174706176,false,108⟩,
  ⟨158119,531441,96,44961337595391595152713,151115727451828646838272,false,108⟩,
  ⟨335266,1594323,97,2033775930581357740774503,9671406556917033397649408,false,114⟩,
  ⟨866707,1594323,25,336484999438103607892755730,618970019642690137449562112,true,124⟩,
  ⟨1398148,4782969,35,5521731967356367191324,18889465931478580854784,false,107⟩,
  ⟨2992471,4782969,98,387259452987230152608501741,618970019642690137449562112,false,121⟩,
  ⟨4586794,4782969,3,74197849108515858136460591,77371252455336267181195264,false,113⟩,
  ⟨512413,531441,99,9106572243538168315305,9444732965739290427392,false,110⟩,
  ⟨7216,59049,100,18034571813656719844,147573952589676412928,false,90⟩,
  ⟨26899,177147,101,22408629781182952495,147573952589676412928,false,90⟩,
  ⟨85948,1594323,46,16683996967035083048234018,309485009821345068724781056,false,114⟩,
  ⟨617389,4782969,68,10226830242771920152731406880,79228162514264337593543950336,false,124⟩,
  ⟨2211712,4782969,9,17888778197034521167275240,38685626227668133590597632,false,111⟩,
  ⟨3806035,4782969,35,123135947758362262789898308,154742504910672534362390528,false,120⟩,
  ⟨1148830,4782969,102,148671557898621197020947589,618970019642690137449562112,false,123⟩,
  ⟨2743153,4782969,103,173337352431405229250065,302231454903657293676544,false,113⟩,
  ⟨4337476,4782969,90,35082389853775913874207632,38685626227668133590597632,false,119⟩,
  ⟨263095,531441,104,9575853802597100336643477,19342813113834066795298816,false,122⟩,
  ⟨440242,531441,7,4005864543468780650435772,4835703278458516698824704,false,113⟩,
  ⟨144997,177147,105,30922563799287610311975,37778931862957161709568,true,104⟩,
  ⟨46582,177147,47,81381526076350176606374243,309485009821345068724781056,true,113⟩,
  ⟨105631,4782969,0,3417466592903676534221182,154742504910672534362390528,false,119⟩,
  ⟨1699954,4782969,26,859348461923872728984664,2417851639229258349412352,false,116⟩,
  ⟨3294277,4782969,46,26644784133338008193953840,38685626227668133590597632,false,111⟩,
  ⟨637072,4782969,3,2701535248337478515576525289842,20282409603651670423947251286016,false,131⟩,
  ⟨2231395,4782969,87,144383826439738494723899277,309485009821345068724781056,false,122⟩,
  ⟨3825718,4782969,106,990181985520747403861981198,1237940039285380274899124224,false,119⟩,
  ⟨1168513,1594323,0,232272014784838422209034655623,316912650057057350374175801344,false,130⟩,
  ⟨282778,531441,107,10292254288294658366099003,19342813113834066795298816,true,121⟩,
  ⟨459925,4782969,29,1904623918600269440705262332,19807040628566084398385987584,false,126⟩,
  ⟨2054248,4782969,61,531685674674310265010453625,1237940039285380274899124224,false,122⟩,
  ⟨3648571,4782969,85,7554658835488829519814628551,9903520314283042199192993792,false,122⟩,
  ⟨991366,4782969,108,1002296438150187428513817,4835703278458516698824704,false,111⟩,
  ⟨2585689,4782969,9,653549382742423248697179,1208925819614629174706176,false,106⟩,
  ⟨4180012,4782969,109,4226098623789198561063619,4835703278458516698824704,false,111⟩,
  ⟨1522807,1594323,25,18918565508178197921039778719,19807040628566084398385987584,true,129⟩,
  ⟨164680,1594323,25,249743807254554591223579,2417851639229258349412352,true,116⟩,
  ⟨696121,1594323,15,33782219317257835979553010,77371252455336267181195264,true,111⟩,
  ⟨1227562,1594323,3,930822450037030078749215,1208925819614629174706176,false,107⟩,
  ⟨341827,531441,25,796253167704789277085794207,1237940039285380274899124224,true,125⟩,
  ⟨518974,531441,110,1180566257291584669972820,1208925819614629174706176,false,115⟩,
  ⟨13777,177147,3,1504342951284095890621006,19342813113834066795298816,false,111⟩,
  ⟨72826,177147,111,3882786778594784255722,9444732965739290427392,false,105⟩,
  ⟨131875,177147,112,7031031100507881064853,9444732965739290427392,false,105⟩,
  ⟨33460,531441,113,1189304820435146477534,18889465931478580854784,false,104⟩,
  ⟨210607,531441,68,1916363126850903064523861,4835703278458516698824704,false,110⟩,
  ⟨387754,531441,114,13782282108087533714057,18889465931478580854784,false,104⟩,
  ⟨92509,177147,29,646473521897906703621566378,1237940039285380274899124224,false,122⟩,
  ⟨151558,531441,115,5386963916319275556375,18889465931478580854784,false,104⟩,
  ⟨328705,531441,116,23366905120290938349274,37778931862957161709568,false,110⟩,
  ⟨505852,531441,117,1150716237054186418745507,1208925819614629174706176,false,114⟩,
  ⟨53143,531441,118,241781077727893502806419,2417851639229258349412352,false,127⟩,
  ⟨230290,531441,119,536438591558474898403258036,1237940039285380274899124224,true,122⟩,
  ⟨407437,531441,90,463420542636849767270288,604462909807314587353088,false,113⟩,
  ⟨112192,1594323,61,340287506576318509234824,4835703278458516698824704,false,114⟩,
  ⟨643633,1594323,61,244023574924478009438702,604462909807314587353088,false,111⟩,
  ⟨1175074,1594323,120,111377802881729051305769,151115727451828646838272,false,120⟩,
  ⟨289339,531441,22,5265527225096922187958368,9671406556917033397649408,false,101⟩,
  ⟨466486,1594323,47,707444117561327776709039,2417851639229258349412352,true,106⟩,
  ⟨997927,1594323,26,11823395812274066873800,18889465931478580854784,false,109⟩,
  ⟨1529368,1594323,47,9728038893281170813810932575779,10141204801825835211973625643008,false,128⟩,
  ⟨171241,4782969,3,11080269397348437687436598,309485009821345068724781056,false,115⟩,
  ⟨1765564,4782969,52,6972774617785448848207,18889465931478580854784,false,108⟩,
  ⟨3359887,4782969,120,1658657907701455308308,2361183241434822606848,false,114⟩,
  ⟨702682,1594323,121,8525154883280854331494396,19342813113834066795298816,false,118⟩,
  ⟨1234123,4782969,47,319418864097256034060671770,1237940039285380274899124224,true,115⟩,
  ⟨2828446,4782969,15,22877048245595295594595222,38685626227668133590597632,true,110⟩,
  ⟨4422769,4782969,102,1117883030879729378899826,1208925819614629174706176,true,114⟩,
  ⟨348388,4782969,25,180341417348074929269817295,2475880078570760549798248448,true,126⟩,
  ⟨1942711,4782969,3,502817388435830889601282294,1237940039285380274899124224,false,117⟩,
  ⟨3537034,4782969,46,57216504262351519660478610,77371252455336267181195264,false,112⟩,
  ⟨879829,4782969,61,7287027261694995401291441545,39614081257132168796771975168,false,127⟩,
  ⟨2474152,4782969,61,80045785211220253907092724,154742504910672534362390528,false,119⟩,
  ⟨4068475,4782969,55,526506480725777728111553432,618970019642690137449562112,false,116⟩,
  ⟨1411270,4782969,109,22829280948868734246614081,77371252455336267181195264,true,115⟩,
  ⟨3005593,4782969,16,3038731152123801456688272,4835703278458516698824704,false,109⟩,
  ⟨4599916,4782969,122,74410115919092912367410924,77371252455336267181195264,true,115⟩,
  ⟨525535,531441,64,597745633705141897793221,604462909807314587353088,false,105⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover438_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.leaf 1) (.split (.leaf 2) (.leaf 3) (.split (.split (.leaf 4) (.leaf 5) (.leaf 6)) (.leaf 7) (.leaf 8)))) (.split (.leaf 9) (.split (.leaf 10) (.split (.leaf 11) (.leaf 12) (.split (.leaf 13) (.leaf 14) (.leaf 15))) (.leaf 16)) (.leaf 17)) (.split (.leaf 18) (.split (.leaf 19) (.split (.split (.leaf 20) (.split (.leaf 21) (.leaf 22) (.leaf 23)) (.leaf 24)) (.leaf 25) (.leaf 26)) (.leaf 27)) (.split (.leaf 28) (.leaf 29) (.split (.split (.leaf 30) (.leaf 31) (.leaf 32)) (.leaf 33) (.leaf 34))))) (.split (.split (.leaf 35) (.split (.leaf 36) (.leaf 37) (.split (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.split (.split (.leaf 41) (.leaf 42) (.leaf 43)) (.leaf 44) (.leaf 45)) (.leaf 46))) (.leaf 47)) (.split (.split (.leaf 48) (.split (.leaf 49) (.leaf 50) (.split (.leaf 51) (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55))) (.split (.leaf 56) (.leaf 57) (.split (.leaf 58) (.leaf 59) (.leaf 60)))) (.split (.leaf 61) (.leaf 62) (.split (.leaf 63) (.leaf 64) (.leaf 65))) (.split (.split (.split (.leaf 66) (.leaf 67) (.leaf 68)) (.leaf 69) (.split (.leaf 70) (.leaf 71) (.leaf 72))) (.leaf 73) (.leaf 74))) (.split (.split (.leaf 75) (.leaf 76) (.leaf 77)) (.leaf 78) (.split (.split (.leaf 79) (.leaf 80) (.leaf 81)) (.split (.leaf 82) (.split (.leaf 83) (.leaf 84) (.leaf 85)) (.leaf 86)) (.leaf 87)))) (.split (.split (.split (.leaf 88) (.leaf 89) (.leaf 90)) (.leaf 91) (.leaf 92)) (.split (.split (.leaf 93) (.split (.leaf 94) (.split (.leaf 95) (.split (.leaf 96) (.leaf 97) (.leaf 98)) (.leaf 99)) (.leaf 100)) (.split (.leaf 101) (.split (.split (.leaf 102) (.leaf 103) (.leaf 104)) (.leaf 105) (.leaf 106)) (.leaf 107))) (.leaf 108) (.leaf 109)) (.split (.split (.split (.leaf 110) (.split (.leaf 111) (.split (.leaf 112) (.leaf 113) (.leaf 114)) (.leaf 115)) (.split (.leaf 116) (.leaf 117) (.leaf 118))) (.leaf 119) (.split (.leaf 120) (.split (.leaf 121) (.leaf 122) (.leaf 123)) (.leaf 124))) (.leaf 125) (.split (.leaf 126) (.leaf 127) (.leaf 128)))))
theorem sector438_2187 : Span 438 2187 := section_paid cover438_2187 paths (by decide +kernel)
private def cover655_6561 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 129) (.leaf 130) (.split (.leaf 131) (.leaf 132) (.split (.leaf 133) (.leaf 134) (.leaf 135)))) (.split (.split (.leaf 136) (.leaf 137) (.split (.leaf 138) (.leaf 139) (.leaf 140))) (.leaf 141) (.leaf 142)) (.split (.split (.leaf 143) (.leaf 144) (.split (.leaf 145) (.leaf 146) (.leaf 147))) (.split (.split (.leaf 148) (.leaf 149) (.leaf 150)) (.leaf 151) (.leaf 152)) (.split (.leaf 153) (.leaf 154) (.split (.leaf 155) (.leaf 156) (.leaf 157))))) (.split (.split (.leaf 158) (.split (.leaf 159) (.leaf 160) (.split (.leaf 161) (.leaf 162) (.leaf 163))) (.leaf 164)) (.split (.split (.split (.leaf 165) (.leaf 166) (.leaf 167)) (.leaf 168) (.leaf 169)) (.leaf 170) (.leaf 171)) (.leaf 172)) (.split (.split (.split (.leaf 173) (.leaf 174) (.leaf 175)) (.leaf 176) (.leaf 177)) (.leaf 178) (.split (.leaf 179) (.split (.leaf 180) (.leaf 181) (.split (.leaf 182) (.leaf 183) (.leaf 184))) (.leaf 185)))) (.split (.leaf 186) (.split (.leaf 187) (.split (.split (.leaf 188) (.split (.leaf 189) (.leaf 190) (.leaf 191)) (.split (.leaf 192) (.leaf 193) (.leaf 194))) (.leaf 195) (.leaf 196)) (.leaf 197)) (.split (.leaf 198) (.split (.split (.split (.leaf 199) (.leaf 200) (.leaf 201)) (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.leaf 205)) (.leaf 206) (.split (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.split (.leaf 210) (.leaf 211) (.leaf 212)) (.leaf 213))) (.split (.split (.leaf 214) (.leaf 215) (.leaf 216)) (.leaf 217) (.leaf 218)))) (.split (.split (.leaf 219) (.leaf 220) (.leaf 221)) (.split (.split (.leaf 222) (.leaf 223) (.leaf 224)) (.leaf 225) (.split (.leaf 226) (.leaf 227) (.leaf 228))) (.split (.split (.leaf 229) (.leaf 230) (.leaf 231)) (.split (.split (.leaf 232) (.leaf 233) (.leaf 234)) (.leaf 235) (.split (.leaf 236) (.leaf 237) (.leaf 238))) (.split (.split (.split (.leaf 239) (.leaf 240) (.leaf 241)) (.leaf 242) (.split (.leaf 243) (.leaf 244) (.leaf 245))) (.split (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.split (.leaf 249) (.leaf 250) (.leaf 251)) (.split (.leaf 252) (.leaf 253) (.leaf 254))) (.leaf 255)))))
theorem sector655_6561 : Span 655 6561 := section_paid cover655_6561 paths (by decide +kernel)
#print axioms sector438_2187
end CollatzConjecture.Row314Shared32DirectPage1056
