import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C68
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34C94
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Exact30ComplementWallet031
import Collatz.Community.Ledger.Row314Exact30ComplementWallet035
import Collatz.Community.Ledger.Row314Exact30ComplementWallet060
import Collatz.Community.Ledger.Row314Exact30ComplementWallet113
import Collatz.Community.Ledger.Row314Exact30ComplementWallet129
import Collatz.Community.Ledger.Row314Exact30PositiveWallet012
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314Shared32DirectPage0575
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p1 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p2 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p3 : Price := ⟨(17945880274,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry3024 k⟩
private def p4 : Price := ⟨(3450365650,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry3025 k⟩
private def p5 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p6 : Price := ⟨(46936909522,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry3026 k⟩
private def p7 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p8 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p9 : Price := ⟨(42105071314,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry732 k⟩
private def p10 : Price := ⟨(2399629330,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry411 k⟩
private def p11 : Price := ⟨(76561598098,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1642 k⟩
private def p12 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p13 : Price := ⟨(8756107570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet399 k⟩
private def p14 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p15 : Price := ⟨(134543656594,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1641 k⟩
private def p16 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p17 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p18 : Price := ⟨(93792451474,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1028 k⟩
private def p19 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p20 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p21 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p22 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p23 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p24 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p25 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p26 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p27 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p28 : Price := ⟨(27291511954,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry77 k⟩
private def p29 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p30 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p31 : Price := ⟨(3240576658,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry280 k⟩
private def p32 : Price := ⟨(149482165042,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet238 k⟩
private def p33 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p34 : Price := ⟨(72172753714,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet518 k⟩
private def p35 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p36 : Price := ⟨(143977254706,173946175488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet395 k⟩
private def p37 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p38 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p39 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p40 : Price := ⟨(3835528210,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1161 k⟩
private def p41 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p42 : Price := ⟨(66895971634,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet527 k⟩
private def p43 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p44 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p45 : Price := ⟨(34935284530,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet237 k⟩
private def p46 : Price := ⟨(10867295890,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry123 k⟩
private def p47 : Price := ⟨(3619538578,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry4 k⟩
private def p48 : Price := ⟨(1203619474,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry184 k⟩
private def p49 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p50 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p51 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p52 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p53 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p54 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p55 : Price := ⟨(1781573266,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry520 k⟩
private def p56 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p57 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p58 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p59 : Price := ⟨(25940764306,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry298 k⟩
private def p60 : Price := ⟨(11445249682,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2204 k⟩
private def p61 : Price := ⟨(4310198866,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry156 k⟩
private def p62 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p63 : Price := ⟨(52991618770,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry431 k⟩
private def p64 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p65 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p66 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p67 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p68 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p69 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p70 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p71 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p72 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p73 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p74 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p75 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p76 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p77 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p78 : Price := ⟨(6391318834,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet392 k⟩
private def p79 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p80 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p81 : Price := ⟨(1770156946,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray859 k⟩
private def p82 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p83 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p84 : Price := ⟨(72658357138,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry381 k⟩
private def p85 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p86 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p87 : Price := ⟨(6033134386,6115295232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet409 k⟩
private def p88 : Price := ⟨(316830610,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry238 k⟩
private def p89 : Price := ⟨(2919216646450,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet343 k⟩
private def p90 : Price := ⟨(7888315186,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1235 k⟩
private def p91 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p92 : Price := ⟨(4525026706,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry234 k⟩
private def p93 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p94 : Price := ⟨(18217313938,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1238 k⟩
private def p95 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p96 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p97 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p98 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p99 : Price := ⟨(829293202,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry150 k⟩
private def p100 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p101 : Price := ⟨(352477679410,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet625 k⟩
private def p102 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p103 : Price := ⟨(2043299681074,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet42 k⟩
private def p104 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p105 : Price := ⟨(15813191314,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry712 k⟩
private def p106 : Price := ⟨(8565434002,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry685 k⟩
private def p107 : Price := ⟨(6753494674,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry265 k⟩
private def p108 : Price := ⟨(1581128210091826,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1444 k⟩
private def p109 : Price := ⟨(314490814893874,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2724 k⟩
private def p110 : Price := ⟨(2847765605289778,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3102 k⟩
private def p111 : Price := ⟨(14408894098,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry673 k⟩
private def p112 : Price := ⟨(693842722896178,1266637395197952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray293 k⟩
private def p113 : Price := ⟨(4362825106,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry76 k⟩
private def p114 : Price := ⟨(33736246930,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry272 k⟩
private def p115 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p116 : Price := ⟨(196116274,1358954496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet124 k⟩
private def p117 : Price := ⟨(1814342566698802,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray752 k⟩
private def p118 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p119 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p120 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p121 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p122 : Price := ⟨(3220664338,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry599 k⟩
private def p123 : Price := ⟨(10979576722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry332 k⟩
private def p124 : Price := ⟨(64883771794,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry720 k⟩
private def p125 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p126 : Price := ⟨(3952834642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry423 k⟩
private def p127 : Price := ⟨(932935762,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry59 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127]
private def entries : Array Entry := #[
  ⟨477,19683,0,234477121808937823459960,9671406556917033397649408,true,118⟩,
  ⟨7038,177147,1,11726478771457075181,295147905179352825856,false,100⟩,
  ⟨66087,531441,2,587248607099953869157,4722366482869645213696,false,107⟩,
  ⟨243234,531441,3,17290966144452018189786,37778931862957161709568,true,104⟩,
  ⟨420381,1594323,4,9961314477368135142103,37778931862957161709568,true,104⟩,
  ⟨951822,1594323,5,2886949345922626864464087,4835703278458516698824704,false,116⟩,
  ⟨1483263,1594323,6,35147269052672909615148,37778931862957161709568,true,104⟩,
  ⟨125136,531441,7,71165183621470080256836,302231454903657293676544,false,105⟩,
  ⟨302283,531441,8,171909001922689178149018,302231454903657293676544,false,105⟩,
  ⟨479430,531441,9,34081602527988534505149,37778931862957161709568,true,104⟩,
  ⟨26721,531441,10,15196395676348359205625,302231454903657293676544,false,107⟩,
  ⟨203868,1594323,11,19323368996261242849634,151115727451828646838272,false,108⟩,
  ⟨735309,4782969,12,2903969922786282991488,18889465931478580854784,false,111⟩,
  ⟨2329632,4782969,13,588829348263198503023992,1208925819614629174706176,true,112⟩,
  ⟨3923955,4782969,14,495902310734037447296358,604462909807314587353088,false,108⟩,
  ⟨1266750,1594323,15,120067187297480340741815,151115727451828646838272,false,108⟩,
  ⟨381015,1594323,16,36114005379797759164997,151115727451828646838272,false,102⟩,
  ⟨912456,1594323,17,86485914530407308111088,151115727451828646838272,false,102⟩,
  ⟨1443897,1594323,18,534600873753972097879,590295810358705651712,false,103⟩,
  ⟨85770,531441,19,1560885390189484538763245,9671406556917033397649408,false,117⟩,
  ⟨262917,531441,20,598085946978561958914125,1208925819614629174706176,false,102⟩,
  ⟨440064,1594323,8,21355972697246684810301023,77371252455336267181195264,false,113⟩,
  ⟨971505,1594323,21,94292780364717547741395606,154742504910672534362390528,false,116⟩,
  ⟨1502946,1594323,22,1194996656823842618263107279839,1267650600228229401496703205376,false,127⟩,
  ⟨144819,531441,23,329435764841977697868317,1208925819614629174706176,false,109⟩,
  ⟨321966,531441,24,732411038046854089437042,1208925819614629174706176,false,109⟩,
  ⟨499113,531441,21,1135386311251730481005768,1208925819614629174706176,false,109⟩,
  ⟨46404,177147,25,4832181384040412002,18446744073709551616,true,94⟩,
  ⟨105453,177147,26,10981096075276929207,18446744073709551616,true,94⟩,
  ⟨164502,177147,27,17130010766513446413,18446744073709551616,true,94⟩,
  ⟨13599,1594323,21,82494833247987161587158,9671406556917033397649408,false,112⟩,
  ⟨545040,1594323,24,3306297018886998294136960,9671406556917033397649408,false,112⟩,
  ⟨1076481,1594323,23,6530099204526009426686763,9671406556917033397649408,false,112⟩,
  ⟨190746,531441,22,222162347864510247507920652,618970019642690137449562112,false,116⟩,
  ⟨367893,1594323,28,69740509073145664061052,302231454903657293676544,true,111⟩,
  ⟨899334,4782969,5,227312436499153015937644,1208925819614629174706176,false,114⟩,
  ⟨2493657,4782969,29,5042301677632235260050902,9671406556917033397649408,true,108⟩,
  ⟨4087980,4782969,30,504522940873489159704,590295810358705651712,false,104⟩,
  ⟨1430775,1594323,31,4339650330809341757526654,4835703278458516698824704,false,106⟩,
  ⟨72648,531441,32,40346839242257645536,295147905179352825856,false,101⟩,
  ⟨249795,531441,33,568235926741163707686818,1208925819614629174706176,false,105⟩,
  ⟨426942,531441,34,237112109361826196107,295147905179352825856,false,101⟩,
  ⟨131697,531441,35,299585744604579446641001,1208925819614629174706176,false,105⟩,
  ⟨308844,531441,36,343047371977273358500,590295810358705651712,false,100⟩,
  ⟨485991,531441,37,138192036376791528722296,151115727451828646838272,false,109⟩,
  ⟨33282,1594323,8,100947457098790083248209,4835703278458516698824704,false,109⟩,
  ⟨564723,4782969,29,17842172394982246349197,151115727451828646838272,true,102⟩,
  ⟨2159046,4782969,23,2182850609458937449449262,4835703278458516698824704,false,111⟩,
  ⟨3753369,4782969,38,248692847560520041478499437572,316912650057057350374175801344,false,130⟩,
  ⟨1096164,1594323,39,3324749642737801215798007,4835703278458516698824704,false,109⟩,
  ⟨210429,1594323,24,2493155552234213302108,18889465931478580854784,false,103⟩,
  ⟨741870,1594323,21,8789644196060406920370,18889465931478580854784,false,103⟩,
  ⟨1273311,1594323,23,15086132839886600538631,18889465931478580854784,false,103⟩,
  ⟨387576,531441,40,440830569616922672786796,604462909807314587353088,false,108⟩,
  ⟨92331,1594323,41,68370990850385642239,1180591620717411303424,false,96⟩,
  ⟨623772,1594323,42,15135589370741481255095689,38685626227668133590597632,false,118⟩,
  ⟨1155213,1594323,8,448492769812760412564722034,618970019642690137449562112,false,116⟩,
  ⟨269478,531441,43,39232701254224709409778658,77371252455336267181195264,false,104⟩,
  ⟨446625,531441,44,65023118739336798470177079,77371252455336267181195264,false,104⟩,
  ⟨151380,531441,45,84072454824383990107,295147905179352825856,false,100⟩,
  ⟨328527,1594323,44,973093812715564082096,4722366482869645213696,false,90⟩,
  ⟨859968,1594323,46,652087289260060796585623,1208925819614629174706176,false,107⟩,
  ⟨1391409,1594323,47,1055062562464937188154349,1208925819614629174706176,false,107⟩,
  ⟨505674,1594323,48,383437107123476535539807,1208925819614629174706176,false,107⟩,
  ⟨1037115,4782969,49,274871049371727666298585507334,1267650600228229401496703205376,false,133⟩,
  ⟨2631438,4782969,22,2660450933257309469086242,4835703278458516698824704,false,109⟩,
  ⟨4225761,4782969,50,273430529668916162263115585,309485009821345068724781056,true,123⟩,
  ⟨1568556,1594323,51,9515101228265834549418071,9671406556917033397649408,false,109⟩,
  ⟨52965,177147,52,1445827478162279271325480,4835703278458516698824704,true,110⟩,
  ⟨112014,531441,53,2038485713987856558400202,9671406556917033397649408,false,110⟩,
  ⟨289161,1594323,54,27407749477223269223694,151115727451828646838272,false,109⟩,
  ⟨820602,1594323,55,77779658627832818169789,151115727451828646838272,false,106⟩,
  ⟨1352043,4782969,56,333728041089693664364,1180591620717411303424,true,92⟩,
  ⟨2946366,4782969,8,1525171788350920097541607007,2475880078570760549798248448,false,118⟩,
  ⟨4540689,4782969,57,4700930295749013894948711558,4951760157141521099596496896,false,118⟩,
  ⟨466308,1594323,58,1414348347544313137249980,4835703278458516698824704,false,115⟩,
  ⟨997749,1594323,59,94570295011369334485152,151115727451828646838272,false,106⟩,
  ⟨1529190,1594323,60,144942204161978883431243,151115727451828646838272,false,106⟩,
  ⟨171063,177147,5,9120370437111895320068,9444732965739290427392,false,107⟩,
  ⟨2664,531441,50,1515136400874160726437,302231454903657293676544,true,113⟩,
  ⟨179811,531441,61,3195592334440414331831,9444732965739290427392,false,102⟩,
  ⟨356958,531441,62,6496088736105995408345685,9671406556917033397649408,false,117⟩,
  ⟨61713,177147,63,6580576718990098754468,18889465931478580854784,false,107⟩,
  ⟨120762,4782969,41,7630853548335580665319,302231454903657293676544,false,104⟩,
  ⟨1715085,4782969,64,3551221247166207706972252600,9903520314283042199192993792,false,122⟩,
  ⟨3309408,4782969,65,3345895842412380423194945,4835703278458516698824704,false,113⟩,
  ⟨652203,1594323,64,3956364126279226876420665,9671406556917033397649408,false,112⟩,
  ⟨1183644,4782969,8,2393388770639412669656751,9671406556917033397649408,false,110⟩,
  ⟨2777967,4782969,8,2876001769614552986729793874,4951760157141521099596496896,false,119⟩,
  ⟨4372290,4782969,66,70727945135339479478050906,77371252455336267181195264,true,111⟩,
  ⟨297909,1594323,67,451790667296638197013535,2417851639229258349412352,false,115⟩,
  ⟨829350,4782969,29,6707953139767418560804950,38685626227668133590597632,true,110⟩,
  ⟨2423673,4782969,8,313650590117175409456068783,618970019642690137449562112,false,116⟩,
  ⟨4017996,4782969,38,519973929998072121939256153,618970019642690137449562112,false,121⟩,
  ⟨1360791,1594323,66,33019068161858300212614875,38685626227668133590597632,true,110⟩,
  ⟨475056,531441,64,2161322548299667374178056,2417851639229258349412352,false,110⟩,
  ⟨22347,177147,68,2382917623105969675627,18889465931478580854784,false,101⟩,
  ⟨81396,531441,29,5925141344892356808628438,38685626227668133590597632,true,110⟩,
  ⟨258543,4782969,50,2091150009716489037647519,38685626227668133590597632,true,120⟩,
  ⟨1852866,4782969,37,479563480072721074171095178,1237940039285380274899124224,false,122⟩,
  ⟨3447189,4782969,52,27881567494828578098045936,38685626227668133590597632,false,113⟩,
  ⟨789984,1594323,69,2396082346463188955392711,4835703278458516698824704,false,117⟩,
  ⟨1321425,1594323,70,1001995859820673630416905,1208925819614629174706176,false,114⟩,
  ⟨435690,1594323,71,169149647093357044634810042,618970019642690137449562112,false,128⟩,
  ⟨967131,1594323,38,1466691355368178738742169,2417851639229258349412352,false,113⟩,
  ⟨1498572,1594323,72,72724540856893808700148067,77371252455336267181195264,false,120⟩,
  ⟨140445,4782969,8,36350379587831839947952114,1237940039285380274899124224,false,117⟩,
  ⟨1734768,4782969,70,7015579052337894764286357,19342813113834066795298816,false,118⟩,
  ⟨3329091,4782969,62,6731591711807958514692949,9671406556917033397649408,false,117⟩,
  ⟨671886,4782969,8,89036427694982646580945837554,633825300114114700748351602688,false,126⟩,
  ⟨2266209,4782969,73,73318244075444550821223071,154742504910672534362390528,false,114⟩,
  ⟨3860532,4782969,74,1951548110088573889719062,2417851639229258349412352,false,106⟩,
  ⟨1203327,1594323,75,58396531142942648111037833,77371252455336267181195264,true,119⟩,
  ⟨317592,531441,8,46237506003267499031121386,77371252455336267181195264,false,113⟩,
  ⟨494739,1594323,56,93786358708827588660832,302231454903657293676544,true,100⟩,
  ⟨1026180,1594323,51,778120708040186746212057,1208925819614629174706176,false,106⟩,
  ⟨1557621,4782969,5,201573714132490775514582297,618970019642690137449562112,false,123⟩,
  ⟨3151944,4782969,8,50987131751673435999721198,77371252455336267181195264,false,113⟩,
  ⟨4746267,4782969,8,628961683347747021292504833586,633825300114114700748351602688,false,126⟩,
  ⟨42030,177147,76,4481747171048034215048,18889465931478580854784,false,100⟩,
  ⟨101079,4782969,77,52323145360266473724724937,2475880078570760549798248448,false,126⟩,
  ⟨1695402,4782969,78,438808252441926661828737291,1237940039285380274899124224,false,124⟩,
  ⟨3289725,4782969,68,53215933262732505424694251,77371252455336267181195264,false,113⟩,
  ⟨632520,1594323,79,239810252833102116969463,604462909807314587353088,false,111⟩,
  ⟨1163961,1594323,50,27581118089721269547113,37778931862957161709568,true,110⟩,
  ⟨278226,1594323,29,226527659996564267721079624013782,1298074214633706907132624082305024,true,135⟩,
  ⟨809667,1594323,24,2455782386937985457847344,4835703278458516698824704,false,111⟩,
  ⟨1341108,4782969,23,173554495136319617029215375,618970019642690137449562112,false,118⟩,
  ⟨2935431,4782969,21,379877835017216329512402746,618970019642690137449562112,false,118⟩,
  ⟨4529754,4782969,64,2344804699592452167982362680,2475880078570760549798248448,false,120⟩,
  ⟨455373,531441,66,1011607659954820615476,1180591620717411303424,false,95⟩,
  ⟨160128,177147,8,34969035691418463132816730,38685626227668133590597632,false,112⟩,
  ⟨9225,19683,80,1160417289214537216049361351,2475880078570760549798248448,false,123⟩,
  ⟨15786,59049,5,5171121481088864755161746,19342813113834066795298816,false,118⟩,
  ⟨35469,177147,81,945534330433503175477,4722366482869645213696,false,105⟩,
  ⟨94518,177147,82,80629007724481650561356,151115727451828646838272,false,103⟩,
  ⟨153567,531441,83,349335778333576532019856,1208925819614629174706176,true,110⟩,
  ⟨330714,531441,29,734678761268020433191,1180591620717411303424,false,95⟩,
  ⟨507861,531441,84,36102697648229041098665,37778931862957161709568,false,108⟩,
  ⟨55152,59049,8,72265320894579637141442135,77371252455336267181195264,false,113⟩,
  ⟨4851,19683,29,39054189836724009563382096342,158456325028528675187087900672,true,122⟩,
  ⟨11412,59049,85,14602814490991205844730,75557863725914323419136,false,108⟩,
  ⟨31095,531441,86,70735589451192853898271,1208925819614629174706176,false,104⟩,
  ⟨208242,531441,87,3614127064941934550,9223372036854775808,false,86⟩,
  ⟨385389,531441,85,6849110436413637789341,9444732965739290427392,false,105⟩,
  ⟨90144,177147,22,76897755194806869157942,151115727451828646838272,false,104⟩,
  ⟨149193,531441,88,647326987433962087,2305843009213693952,false,87⟩,
  ⟨326340,531441,23,185590261198163376628203,302231454903657293676544,false,107⟩,
  ⟨503487,531441,64,4473969992177851164380,4722366482869645213696,false,101⟩,
  ⟨50778,531441,89,1804853434488909855300,18889465931478580854784,false,113⟩,
  ⟨227925,1594323,35,86414315502027770384653,604462909807314587353088,false,104⟩,
  ⟨759366,1594323,90,287901952104465966169023,604462909807314587353088,true,111⟩,
  ⟨1290807,1594323,21,1957558354827616647813546,2417851639229258349412352,false,110⟩,
  ⟨405072,1594323,22,1228614888289390685168875,4835703278458516698824704,false,109⟩,
  ⟨936513,1594323,33,355064497638612031430470,604462909807314587353088,false,104⟩,
  ⟨1467954,1594323,91,556552134241050227214832,604462909807314587353088,false,104⟩,
  ⟨109827,177147,57,1499014265253494167572906,2417851639229258349412352,false,107⟩,
  ⟨168876,177147,8,36879436986611951211365588,38685626227668133590597632,true,112⟩,
  ⟨17973,59049,38,1471880491696605696154507,4835703278458516698824704,false,114⟩,
  ⟨37656,59049,92,24092043629032119237727,37778931862957161709568,false,102⟩,
  ⟨57339,177147,93,782613779555936138117392,2417851639229258349412352,false,101⟩,
  ⟨116388,531441,94,8273772531071296464868,37778931862957161709568,false,103⟩,
  ⟨293535,531441,50,85470207257492208440890259,154742504910672534362390528,true,122⟩,
  ⟨470682,531441,72,261404118018563054202,295147905179352825856,false,102⟩,
  ⟨175437,531441,95,798171624125147234797428,2417851639229258349412352,false,106⟩,
  ⟨352584,531441,96,1604122170534900017934879,2417851639229258349412352,false,106⟩,
  ⟨529731,531441,85,18828693101130100008377,18889465931478580854784,false,106⟩,
  ⟨48,177147,5,20559363112270276043,75557863725914323419136,false,110⟩,
  ⟨59097,531441,29,2150955856078254485255574,19342813113834066795298816,true,109⟩,
  ⟨236244,1594323,97,89568335701627882816199,604462909807314587353088,false,104⟩,
  ⟨767685,1594323,98,291055972304066078600562,604462909807314587353088,false,104⟩,
  ⟨1299126,4782969,62,2626899247501356130052941,9671406556917033397649408,false,117⟩,
  ⟨2893449,4782969,99,357098476143821244055,590295810358705651712,false,97⟩,
  ⟨4487772,4782969,57,72596028950235027161220350,77371252455336267181195264,false,112⟩,
  ⟨413391,1594323,100,156730881235773948077653,604462909807314587353088,false,104⟩,
  ⟨944832,1594323,101,44777314729776517982752,75557863725914323419136,false,112⟩,
  ⟨1476273,1594323,102,559706154440650339646379,604462909807314587353088,false,104⟩,
  ⟨118146,531441,8,34401258505367428588967410,154742504910672534362390528,false,114⟩,
  ⟨295293,531441,103,2623965254992419638359,4722366482869645213696,false,110⟩,
  ⟨472440,531441,80,34390732111453946207642935,38685626227668133590597632,false,117⟩,
  ⟨19731,177147,52,16831755109761056867440,151115727451828646838272,false,105⟩,
  ⟨78780,177147,50,68816552202619500353069220,154742504910672534362390528,true,122⟩,
  ⟨137829,177147,38,940604587287841238077078,1208925819614629174706176,false,112⟩,
  ⟨39414,177147,104,137717315556546859756818816,618970019642690137449562112,false,124⟩,
  ⟨98463,4782969,105,12443600095393647722800,604462909807314587353088,false,105⟩,
  ⟨1692786,4782969,8,54766396594644951937833935,154742504910672534362390528,false,114⟩,
  ⟨3287109,4782969,38,106347231564869130058630777,154742504910672534362390528,false,119⟩,
  ⟨629904,1594323,106,238818436888619138952764,604462909807314587353088,false,105⟩,
  ⟨1161345,1594323,107,440306073491057334737127,604462909807314587353088,false,105⟩,
  ⟨275610,531441,8,1224531396331957130037,2361183241434822606848,false,98⟩,
  ⟨452757,1594323,21,10985977046686276716243962,38685626227668133590597632,false,114⟩,
  ⟨984198,1594323,22,191049486313938569971544555,309485009821345068724781056,false,115⟩,
  ⟨1515639,1594323,14,1149262329118698930520074,1208925819614629174706176,false,109⟩,
  ⟨157512,531441,21,358309892785377789533329,1208925819614629174706176,false,109⟩,
  ⟨334659,1594323,108,7930053812398481053146,37778931862957161709568,false,122⟩,
  ⟨866100,1594323,109,20523031100050868289669,37778931862957161709568,false,122⟩,
  ⟨1397541,1594323,110,33116008387703255526191,37778931862957161709568,false,122⟩,
  ⟨511806,531441,24,1164260439195130572670779,1208925819614629174706176,false,109⟩,
  ⟨6609,531441,8,60138640221191601676919,4835703278458516698824704,false,109⟩,
  ⟨183756,1594323,111,34834161105014524332329,302231454903657293676544,true,107⟩,
  ⟨715197,4782969,29,2892330227332983940789430,19342813113834066795298816,true,109⟩,
  ⟨2309520,4782969,50,18679869197222012411778345,38685626227668133590597632,true,120⟩,
  ⟨3903843,4782969,68,1973442371236128558873578,2417851639229258349412352,false,108⟩,
  ⟨1246638,1594323,112,29540224713431590014586,37778931862957161709568,false,122⟩,
  ⟨360903,4782969,50,46704936190011772220112275,618970019642690137449562112,true,124⟩,
  ⟨1955226,14348907,29,42171379345151414117216790,309485009821345068724781056,true,113⟩,
  ⟨6738195,14348907,66,595284169873816659389687587227,1267650600228229401496703205376,true,125⟩,
  ⟨11521164,43046721,68,323560832325583498177608,1208925819614629174706176,false,107⟩,
  ⟨25870071,43046721,64,2975891888252763708400986078,4951760157141521099596496896,false,121⟩,
  ⟨40218978,129140163,8,98698210289065331376351713556,316912650057057350374175801344,false,125⟩,
  ⟨83265699,129140163,5,51083940077021112041935903561,79228162514264337593543950336,false,130⟩,
  ⟨126312420,129140163,67,4843332973860993202486492945,4951760157141521099596496896,false,126⟩,
  ⟨3549549,4782969,113,224292781226467381438714,302231454903657293676544,true,107⟩,
  ⟨892344,1594323,114,169159252173306654855237,302231454903657293676544,true,107⟩,
  ⟨1423785,1594323,76,69095186041478592703339358,77371252455336267181195264,false,112⟩,
  ⟨65658,1594323,50,796585339325813498357663,19342813113834066795298816,true,119⟩,
  ⟨597099,1594323,115,113190464228184933804022,302231454903657293676544,true,110⟩,
  ⟨1128540,4782969,76,149550902825034907959917228816,633825300114114700748351602688,false,125⟩,
  ⟨2722863,4782969,66,11011535731905308274618563,19342813113834066795298816,true,109⟩,
  ⟨4317186,4782969,14,279346241650933288635492634,309485009821345068724781056,false,117⟩,
  ⟨242805,531441,8,138083756082116605627716,302231454903657293676544,false,105⟩,
  ⟨419952,531441,116,3821241190133371256318334,4835703278458516698824704,false,106⟩,
  ⟨124707,177147,117,12986061501703590154,18446744073709551616,false,110⟩,
  ⟨26292,4782969,76,425313354036588638294728,77371252455336267181195264,false,112⟩,
  ⟨1620615,4782969,37,13107865419574338849346574,38685626227668133590597632,false,117⟩,
  ⟨3214938,4782969,118,6500768540532595844886441,9671406556917033397649408,false,121⟩,
  ⟨557733,1594323,12,216530860377774839802261629,618970019642690137449562112,true,126⟩,
  ⟨1089174,1594323,119,3303548439520871502230068,4835703278458516698824704,false,108⟩,
  ⟨203439,531441,5,1807753764126061206362,4722366482869645213696,false,106⟩,
  ⟨380586,1594323,120,9234775859425579310908265,38685626227668133590597632,false,120⟩,
  ⟨912027,4782969,75,59013292271950996909619936,309485009821345068724781056,true,121⟩,
  ⟨2506350,4782969,121,1297399697699194825209707988,2475880078570760549798248448,false,122⟩,
  ⟨4100673,4782969,66,1061346528611390837571228867,1237940039285380274899124224,true,115⟩,
  ⟨1443468,1594323,122,1068884074235158336526,1180591620717411303424,false,99⟩,
  ⟨85341,4782969,123,10785265637760411543505,604462909807314587353088,false,106⟩,
  ⟨1679664,4782969,68,434734903787926747807474995,1237940039285380274899124224,false,117⟩,
  ⟨3273987,4782969,71,103440134710659200778057,151115727451828646838272,false,116⟩,
  ⟨616782,1594323,119,116921716757859715207440,302231454903657293676544,false,104⟩,
  ⟨1148223,1594323,71,3482648560945261009593918,4835703278458516698824704,false,121⟩,
  ⟨262488,531441,51,1194220109369127598703666,2417851639229258349412352,false,107⟩,
  ⟨439635,1594323,66,5333788415410347684909627,19342813113834066795298816,false,109⟩,
  ⟨971076,4782969,124,30680710382000963411482,151115727451828646838272,false,111⟩,
  ⟨2565399,4782969,125,162105239065221024715144,302231454903657293676544,false,110⟩,
  ⟨4159722,4782969,8,525698114732880245214650,604462909807314587353088,false,106⟩,
  ⟨1502517,4782969,79,97221318175820758480580469,309485009821345068724781056,false,120⟩,
  ⟨3096840,4782969,50,200382988116269114722174287,309485009821345068724781056,true,123⟩,
  ⟨4691163,4782969,104,1214178632226869883855071364,1237940039285380274899124224,false,125⟩,
  ⟨144390,177147,126,240571195713852200907,295147905179352825856,false,94⟩,
  ⟨45975,531441,68,104584720767492654101086,1208925819614629174706176,false,107⟩,
  ⟨223122,531441,67,507559993972369045669894,1208925819614629174706176,false,114⟩,
  ⟨400269,1594323,68,9484742366429639971235,37778931862957161709568,false,102⟩,
  ⟨931710,1594323,85,90430339703119983442977506,154742504910672534362390528,false,119⟩,
  ⟨1463151,1594323,8,1136089397386753292510198238,1237940039285380274899124224,false,117⟩,
  ⟨105024,177147,73,11198897429802411779250,18889465931478580854784,true,101⟩,
  ⟨164073,177147,127,273365407400446959336,295147905179352825856,false,94⟩,
  ⟨13170,19683,104,808911094697919702887968,1208925819614629174706176,false,115⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover477_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 0) (.split (.split (.leaf 1) (.split (.leaf 2) (.leaf 3) (.split (.leaf 4) (.leaf 5) (.leaf 6))) (.split (.leaf 7) (.leaf 8) (.leaf 9))) (.split (.split (.leaf 10) (.split (.leaf 11) (.split (.leaf 12) (.leaf 13) (.leaf 14)) (.leaf 15)) (.split (.leaf 16) (.leaf 17) (.leaf 18))) (.split (.leaf 19) (.leaf 20) (.split (.leaf 21) (.leaf 22) (.leaf 23))) (.split (.leaf 24) (.leaf 25) (.leaf 26))) (.split (.leaf 27) (.leaf 28) (.leaf 29))) (.split (.split (.split (.split (.leaf 30) (.leaf 31) (.leaf 32)) (.leaf 33) (.split (.leaf 34) (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.leaf 38))) (.split (.leaf 39) (.leaf 40) (.leaf 41)) (.split (.leaf 42) (.leaf 43) (.leaf 44))) (.split (.split (.split (.leaf 45) (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.leaf 49)) (.split (.leaf 50) (.leaf 51) (.leaf 52)) (.leaf 53)) (.split (.split (.leaf 54) (.leaf 55) (.leaf 56)) (.leaf 57) (.leaf 58)) (.split (.leaf 59) (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.split (.leaf 63) (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.leaf 67)))) (.split (.leaf 68) (.split (.leaf 69) (.split (.leaf 70) (.leaf 71) (.split (.leaf 72) (.leaf 73) (.leaf 74))) (.split (.leaf 75) (.leaf 76) (.leaf 77))) (.leaf 78)))) (.split (.split (.split (.split (.leaf 79) (.leaf 80) (.leaf 81)) (.leaf 82) (.split (.split (.split (.leaf 83) (.leaf 84) (.leaf 85)) (.leaf 86) (.split (.leaf 87) (.leaf 88) (.leaf 89))) (.split (.leaf 90) (.split (.leaf 91) (.leaf 92) (.leaf 93)) (.leaf 94)) (.leaf 95))) (.split (.leaf 96) (.split (.leaf 97) (.split (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.leaf 101) (.leaf 102)) (.split (.leaf 103) (.leaf 104) (.leaf 105))) (.split (.split (.split (.leaf 106) (.leaf 107) (.leaf 108)) (.split (.leaf 109) (.leaf 110) (.leaf 111)) (.leaf 112)) (.leaf 113) (.split (.leaf 114) (.leaf 115) (.split (.leaf 116) (.leaf 117) (.leaf 118))))) (.split (.leaf 119) (.split (.split (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.leaf 123) (.leaf 124)) (.split (.leaf 125) (.leaf 126) (.split (.leaf 127) (.leaf 128) (.leaf 129))) (.leaf 130)) (.leaf 131))) (.leaf 132) (.split (.leaf 133) (.split (.leaf 134) (.leaf 135) (.split (.leaf 136) (.leaf 137) (.leaf 138))) (.leaf 139))) (.split (.leaf 140) (.split (.leaf 141) (.split (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.leaf 145) (.split (.leaf 146) (.leaf 147) (.leaf 148))) (.split (.split (.leaf 149) (.split (.leaf 150) (.leaf 151) (.leaf 152)) (.split (.leaf 153) (.leaf 154) (.leaf 155))) (.leaf 156) (.leaf 157))) (.split (.leaf 158) (.leaf 159) (.split (.leaf 160) (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.split (.leaf 164) (.leaf 165) (.leaf 166))))))
theorem sector477_2187 : Span 477 2187 := section_paid cover477_2187 paths (by decide +kernel)
private def cover48_6561 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 167) (.split (.leaf 168) (.split (.leaf 169) (.leaf 170) (.split (.leaf 171) (.leaf 172) (.leaf 173))) (.split (.leaf 174) (.leaf 175) (.leaf 176))) (.split (.leaf 177) (.leaf 178) (.leaf 179))) (.split (.leaf 180) (.leaf 181) (.leaf 182)) (.split (.leaf 183) (.split (.split (.split (.leaf 184) (.leaf 185) (.leaf 186)) (.leaf 187) (.leaf 188)) (.leaf 189) (.split (.leaf 190) (.leaf 191) (.leaf 192))) (.split (.leaf 193) (.split (.leaf 194) (.leaf 195) (.leaf 196)) (.leaf 197)))) (.split (.split (.split (.leaf 198) (.split (.leaf 199) (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203)) (.split (.split (.leaf 204) (.split (.leaf 205) (.leaf 206) (.split (.leaf 207) (.leaf 208) (.split (.leaf 209) (.leaf 210) (.leaf 211)))) (.leaf 212)) (.leaf 213) (.leaf 214))) (.split (.split (.leaf 215) (.leaf 216) (.split (.leaf 217) (.leaf 218) (.leaf 219))) (.leaf 220) (.leaf 221)) (.leaf 222)) (.split (.split (.split (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.leaf 226) (.leaf 227)) (.leaf 228) (.split (.leaf 229) (.split (.leaf 230) (.leaf 231) (.leaf 232)) (.leaf 233))) (.split (.split (.split (.leaf 234) (.leaf 235) (.leaf 236)) (.leaf 237) (.leaf 238)) (.leaf 239) (.split (.leaf 240) (.split (.leaf 241) (.leaf 242) (.leaf 243)) (.split (.leaf 244) (.leaf 245) (.leaf 246)))) (.leaf 247)) (.split (.split (.leaf 248) (.leaf 249) (.split (.leaf 250) (.leaf 251) (.leaf 252))) (.leaf 253) (.leaf 254))) (.leaf 255))
theorem sector48_6561 : Span 48 6561 := section_paid cover48_6561 paths (by decide +kernel)
#print axioms sector477_2187
end CollatzConjecture.Row314Shared32DirectPage0575
