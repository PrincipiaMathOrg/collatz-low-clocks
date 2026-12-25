import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13CarryCompact11
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C25
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C45
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C53
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C79
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F20
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F30
import Collatz.Community.Ledger.Row314Common34F36
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Common34F40
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet030
import Collatz.Community.Ledger.Row314Exact30ComplementWallet172
import Collatz.Community.Ledger.Row314Exact30PositiveWallet005
import Collatz.Community.Ledger.Row314Exact30PositiveWallet021
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0934
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p1 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p2 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p3 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p4 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p5 : Price := ⟨(110936277298,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet436 k⟩
private def p6 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p7 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p8 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p9 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p10 : Price := ⟨(4179501874,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet149 k⟩
private def p11 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p12 : Price := ⟨(55751129468722,89060441849856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def p13 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p14 : Price := ⟨(60487527826,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1690 k⟩
private def p15 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p16 : Price := ⟨(6233596210,27518828544),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet393 k⟩
private def p17 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p18 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p19 : Price := ⟨(477765010,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry215 k⟩
private def p20 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p21 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p22 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p23 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p24 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p25 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p26 : Price := ⟨(687961663282,4174708211712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet185 k⟩
private def p27 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p28 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p29 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p30 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p31 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p32 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p33 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p34 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p35 : Price := ⟨(130474785682,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray723 k⟩
private def p36 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p37 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p38 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p39 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p40 : Price := ⟨(870364882,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1782 k⟩
private def p41 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p42 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p43 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p44 : Price := ⟨(16464357010,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1720 k⟩
private def p45 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p46 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p47 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p48 : Price := ⟨(2583512722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry107 k⟩
private def p49 : Price := ⟨(6207391378,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry363 k⟩
private def p50 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p51 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p52 : Price := ⟨(12650494258,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet224 k⟩
private def p53 : Price := ⟨(110517765778,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry550 k⟩
private def p54 : Price := ⟨(52535707282,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2551 k⟩
private def p55 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p56 : Price := ⟨(129845118610,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1712 k⟩
private def p57 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p58 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p59 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p60 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p61 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p62 : Price := ⟨(1713984274,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry145 k⟩
private def p63 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p64 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p65 : Price := ⟨(3274810642,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry315 k⟩
private def p66 : Price := ⟨(5012431331122,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1309 k⟩
private def p67 : Price := ⟨(92517054206770,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet525 k⟩
private def p68 : Price := ⟨(3671170606227250,7599824371187712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet235 k⟩
private def p69 : Price := ⟨(117480674098,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet106 k⟩
private def p70 : Price := ⟨(40171262770,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet379 k⟩
private def p71 : Price := ⟨(194790085426,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet108 k⟩
private def p72 : Price := ⟨(15900626879794,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet663 k⟩
private def p73 : Price := ⟨(19887474322,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry776 k⟩
private def p74 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p75 : Price := ⟨(135769113298,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry809 k⟩
private def p76 : Price := ⟨(15055636114,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry384 k⟩
private def p77 : Price := ⟨(980899255090,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet109 k⟩
private def p78 : Price := ⟨(24171016978,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2262 k⟩
private def p79 : Price := ⟨(62825722642,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2264 k⟩
private def p80 : Price := ⟨(4843664146,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2263 k⟩
private def p81 : Price := ⟨(2966564583730,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet989 k⟩
private def p82 : Price := ⟨(43160676765490,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray134 k⟩
private def p83 : Price := ⟨(23369467465522,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray132 k⟩
private def p84 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p85 : Price := ⟨(305018578,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry798 k⟩
private def p86 : Price := ⟨(1518460636978,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet165 k⟩
private def p87 : Price := ⟨(281510055730,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet166 k⟩
private def p88 : Price := ⟨(899985346354,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet181 k⟩
private def p89 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p90 : Price := ⟨(95773158802,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry173 k⟩
private def p91 : Price := ⟨(196116274,1358954496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet124 k⟩
private def p92 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p93 : Price := ⟨(4718786194,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry491 k⟩
private def p94 : Price := ⟨(28394210962,12230590464),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry389 k⟩
private def p95 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p96 : Price := ⟨(10117889938,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4150 k⟩
private def p97 : Price := ⟨(437068594,1019215872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet410 k⟩
private def p98 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p99 : Price := ⟨(67715090578,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry162 k⟩
private def p100 : Price := ⟨(524068498,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry209 k⟩
private def p101 : Price := ⟨(2109515410,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry207 k⟩
private def p102 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p103 : Price := ⟨(373073554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry205 k⟩
private def p104 : Price := ⟨(5493556882,24461180928),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry793 k⟩
private def p105 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p106 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p107 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p108 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p109 : Price := ⟨(7305496210,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1163 k⟩
private def p110 : Price := ⟨(190590538546,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1180 k⟩
private def p111 : Price := ⟨(77580516770866,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1160 k⟩
private def p112 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p113 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p114 : Price := ⟨(579693970,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry403 k⟩
private def p115 : Price := ⟨(4506783634,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1559 k⟩
private def p116 : Price := ⟨(3721799314,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1237 k⟩
private def p117 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p118 : Price := ⟨(18217313938,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1238 k⟩
private def p119 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p120 : Price := ⟨(268571787058,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet117 k⟩
private def p121 : Price := ⟨(278866070578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet191 k⟩
private def p122 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p123 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p124 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p125 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p126 : Price := ⟨(64156647826,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry445 k⟩
private def p127 : Price := ⟨(3652126354,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry993 k⟩
private def p128 : Price := ⟨(7276005010,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry992 k⟩
private def p129 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def p130 : Price := ⟨(413363602,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1461 k⟩
private def p131 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p132 : Price := ⟨(658132936482610,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet425 k⟩
private def p133 : Price := ⟨(4647920914,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry376 k⟩
private def p134 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p135 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p136 : Price := ⟨(381513106,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry411 k⟩
private def p137 : Price := ⟨(77270271634,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1233 k⟩
private def p138 : Price := ⟨(48279242386,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1232 k⟩
private def p139 : Price := ⟨(87649487506,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1465 k⟩
private def p140 : Price := ⟨(116889082066,146767085568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray520 k⟩
private def p141 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p142 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141, p142]
private def entries : Array Entry := #[
  ⟨2104,177147,0,897497543383343728880,75557863725914323419136,true,103⟩,
  ⟨61153,177147,1,26083452118688118201925,75557863725914323419136,true,103⟩,
  ⟨120202,177147,2,6562484056831090262396520,9671406556917033397649408,false,110⟩,
  ⟨21787,177147,3,74342525881212815092512,604462909807314587353088,false,105⟩,
  ⟨80836,177147,4,34478770310456376359607,75557863725914323419136,true,103⟩,
  ⟨139885,4782969,5,70713748012753956542404,2417851639229258349412352,true,115⟩,
  ⟨1734208,4782969,6,28053257421520215669754854,77371252455336267181195264,false,118⟩,
  ⟨3328531,4782969,7,215374699626529218920615254,309485009821345068724781056,true,113⟩,
  ⟨671326,4782969,3,1390034657891689339241358946,9903520314283042199192993792,false,119⟩,
  ⟨2265649,4782969,8,586401011998254592371544217,1237940039285380274899124224,false,122⟩,
  ⟨3859972,4782969,9,62440480735003001083619416,77371252455336267181195264,false,121⟩,
  ⟨1202767,1594323,10,1781291344587663511623,2361183241434822606848,true,103⟩,
  ⟨317032,531441,11,1442374278524538392019101,2417851639229258349412352,false,115⟩,
  ⟨494179,531441,12,1124162412467145587578276,1208925819614629174706176,false,120⟩,
  ⟨41470,1594323,13,7861392856408826686331,302231454903657293676544,false,102⟩,
  ⟨572911,1594323,14,108605211157627924578512,302231454903657293676544,false,111⟩,
  ⟨1104352,1594323,15,6699168942683104719062211,9671406556917033397649408,true,109⟩,
  ⟨218617,531441,8,15540999608805697243896,37778931862957161709568,false,107⟩,
  ⟨395764,531441,7,1800574521373317406746838,2417851639229258349412352,true,106⟩,
  ⟨100519,177147,16,685985416035594152276656,1208925819614629174706176,true,102⟩,
  ⟨159568,531441,2,362986896413490181281789,1208925819614629174706176,false,107⟩,
  ⟨336715,531441,17,6127697356946932582804157,9671406556917033397649408,false,112⟩,
  ⟨513862,531441,18,9351499542585943715353960,9671406556917033397649408,false,112⟩,
  ⟨8665,177147,7,60554230835436417539132350,1237940039285380274899124224,false,115⟩,
  ⟨67714,177147,19,924220528510214536143618,2417851639229258349412352,true,100⟩,
  ⟨126763,177147,20,865085537459983659640538,1208925819614629174706176,false,115⟩,
  ⟨28348,177147,17,24182510264815375878245,151115727451828646838272,false,106⟩,
  ⟨87397,177147,18,74554419415424924824336,151115727451828646838272,false,106⟩,
  ⟨146446,177147,21,124926328566034473770426,151115727451828646838272,false,106⟩,
  ⟨48031,531441,22,27971001445274891737506423,309485009821345068724781056,false,115⟩,
  ⟨225178,4782969,15,14919983944331178436733051097,316912650057057350374175801344,false,124⟩,
  ⟨1819501,4782969,22,3767422936354696725878899422,9903520314283042199192993792,false,120⟩,
  ⟨3413824,4782969,23,862865768365361831739488,1208925819614629174706176,true,102⟩,
  ⟨756619,1594323,24,9399843865750790756349442431,19807040628566084398385987584,true,129⟩,
  ⟨1288060,14348907,25,108521801364064436549284,1208925819614629174706176,false,109⟩,
  ⟨6071029,14348907,2,2095092017434381631971372731,4951760157141521099596496896,false,119⟩,
  ⟨10853998,14348907,24,7491357472963110663673743643,9903520314283042199192993792,true,128⟩,
  ⟨2882383,4782969,6,728540677297069701216576,1208925819614629174706176,false,112⟩,
  ⟨4476706,14348907,25,188585991750324348797549,604462909807314587353088,false,108⟩,
  ⟨9259675,43046721,26,130024542784254181527304,604462909807314587353088,false,113⟩,
  ⟨23608582,43046721,27,347615715012580346231958799031,633825300114114700748351602688,false,131⟩,
  ⟨37957489,43046721,28,1065999631978261146192059,1208925819614629174706176,false,107⟩,
  ⟨14042644,43046721,29,100959789219020926355844467,309485009821345068724781056,false,123⟩,
  ⟨28391551,43046721,30,816485836637877130389752813,1237940039285380274899124224,false,118⟩,
  ⟨42740458,43046721,31,600162361523276638357483,604462909807314587353088,false,111⟩,
  ⟨402325,4782969,32,208261636734374759307283171,2475880078570760549798248448,true,116⟩,
  ⟨1996648,4782969,22,516777498128980804620016318,1237940039285380274899124224,false,117⟩,
  ⟨3590971,4782969,11,929424177890774229586391101,1237940039285380274899124224,false,124⟩,
  ⟨933766,4782969,22,3866875385937896340945591407,19807040628566084398385987584,false,121⟩,
  ⟨2528089,4782969,11,20938444524253182280815174569,39614081257132168796771975168,false,129⟩,
  ⟨4122412,4782969,8,17071569138315285939869583129,19807040628566084398385987584,false,126⟩,
  ⟨1465207,1594323,25,69438831459054503716654,75557863725914323419136,false,105⟩,
  ⟨107080,531441,22,7794778094844709643921034,38685626227668133590597632,false,112⟩,
  ⟨284227,531441,7,165519894699206033392962317,309485009821345068724781056,true,113⟩,
  ⟨461374,531441,7,1024938829954736288583,1180591620717411303424,true,95⟩,
  ⟨166129,1594323,33,7873164719420610560321,75557863725914323419136,false,110⟩,
  ⟨697570,4782969,21,722187480699707611182251332,4951760157141521099596496896,false,121⟩,
  ⟨2291893,4782969,25,593193549936720327761937565,1237940039285380274899124224,false,119⟩,
  ⟨3886216,4782969,17,4023360918794055010913249263,4951760157141521099596496896,false,121⟩,
  ⟨1229011,1594323,34,931921181920482552102585,1208925819614629174706176,false,114⟩,
  ⟨343276,531441,35,1525170272923956442312,2361183241434822606848,false,105⟩,
  ⟨520423,531441,7,151534393976568587524211382,154742504910672534362390528,true,112⟩,
  ⟨15226,59049,36,19483129013686547502008,75557863725914323419136,true,106⟩,
  ⟨34909,59049,37,182964566380508454809827326,309485009821345068724781056,false,127⟩,
  ⟨54592,59049,8,4470722442514950172678468,4835703278458516698824704,false,114⟩,
  ⟨4291,531441,38,312373022003548002941584,38685626227668133590597632,false,111⟩,
  ⟨181438,1594323,24,2201263627426598755523443,19342813113834066795298816,true,119⟩,
  ⟨712879,1594323,8,8648867998704621020622625,19342813113834066795298816,false,116⟩,
  ⟨1244320,4782969,15,5032157456660881095240891,19342813113834066795298816,false,110⟩,
  ⟨2838643,4782969,32,45919047311755613441361443,77371252455336267181195264,true,111⟩,
  ⟨4432966,4782969,39,280115096862764462897501,302231454903657293676544,false,110⟩,
  ⟨358585,531441,30,208822324056925096506718666,309485009821345068724781056,false,116⟩,
  ⟨63340,531441,40,18010843500737875701854,151115727451828646838272,false,108⟩,
  ⟨240487,1594323,41,11397125441891237441324,75557863725914323419136,false,100⟩,
  ⟨771928,1594323,42,292664640137568095314954,604462909807314587353088,false,104⟩,
  ⟨1303369,1594323,27,4048095451054131536685586887,4951760157141521099596496896,false,124⟩,
  ⟨417634,1594323,43,158339549069275964792045,604462909807314587353088,false,104⟩,
  ⟨949075,1594323,44,11244599552241067518012,18889465931478580854784,false,103⟩,
  ⟨1480516,1594323,45,561314822274152356360771,604462909807314587353088,false,104⟩,
  ⟨122389,177147,46,835235517222585408413225,1208925819614629174706176,false,114⟩,
  ⟨23974,59049,47,490830185643374267396040,1208925819614629174706176,true,110⟩,
  ⟨43657,1594323,48,66207811766537085849242,2417851639229258349412352,false,108⟩,
  ⟨575098,1594323,32,6813737173252264601458,18889465931478580854784,false,99⟩,
  ⟨1106539,1594323,49,1678108904586042652124143,2417851639229258349412352,false,108⟩,
  ⟨220804,531441,50,251143495427341010171284,604462909807314587353088,false,110⟩,
  ⟨397951,1594323,8,4828065408317644863527003,19342813113834066795298816,false,116⟩,
  ⟨929392,1594323,51,11011396269136393680299,18889465931478580854784,true,106⟩,
  ⟨1460833,1594323,52,2163485614120323412320,2361183241434822606848,true,106⟩,
  ⟨102706,1594323,53,9506706083906972627,147573952589676412928,false,98⟩,
  ⟨634147,1594323,54,58698023613799110270,147573952589676412928,false,98⟩,
  ⟨1165588,1594323,22,1767658965298237405806026,2417851639229258349412352,false,108⟩,
  ⟨279853,531441,22,2486765945011617776818,4722366482869645213696,false,99⟩,
  ⟨457000,1594323,55,84601835541003462111,295147905179352825856,false,86⟩,
  ⟨988441,1594323,56,91492235300393868698,147573952589676412928,false,98⟩,
  ⟨1519882,1594323,57,18007494762276608811700,18889465931478580854784,false,106⟩,
  ⟨161755,4782969,58,1277645485369409339651,37778931862957161709568,true,108⟩,
  ⟨1756078,4782969,59,909025134052756460416156585,2475880078570760549798248448,false,126⟩,
  ⟨3350401,4782969,60,1734318493576343310348906068,2475880078570760549798248448,false,118⟩,
  ⟨693196,4782969,22,179414780518515946897154538,1237940039285380274899124224,false,117⟩,
  ⟨2287519,4782969,61,18501920633759667870735293,38685626227668133590597632,false,119⟩,
  ⟨3881842,4782969,61,1004708140042102796829913481,1237940039285380274899124224,false,124⟩,
  ⟨1224637,1594323,62,116075564125652009968001,151115727451828646838272,false,107⟩,
  ⟨338902,531441,63,3083748691965065125553536,4835703278458516698824704,false,119⟩,
  ⟨516049,531441,28,4695649784784570691828215,4835703278458516698824704,false,109⟩,
  ⟨10852,59049,64,216972659674599615576,1180591620717411303424,true,102⟩,
  ⟨30535,59049,65,39072204794479149869932,75557863725914323419136,false,106⟩,
  ⟨50218,177147,66,334677913384291272619,1180591620717411303424,false,108⟩,
  ⟨109267,177147,2,372842728255195327365642,604462909807314587353088,false,106⟩,
  ⟨168316,177147,67,1095448236193911596,1152921504606846976,false,104⟩,
  ⟨17413,19683,11,1044448519262935947870,1180591620717411303424,false,104⟩,
  ⟨6478,59049,22,8488316338854096170770266,77371252455336267181195264,false,113⟩,
  ⟨26161,177147,32,11158441999988992588255,75557863725914323419136,true,101⟩,
  ⟨85210,177147,68,283940598244482555166,590295810358705651712,false,117⟩,
  ⟨144259,531441,69,10255058525099756922393,37778931862957161709568,true,108⟩,
  ⟨321406,531441,70,22848035812752144158916,37778931862957161709568,true,108⟩,
  ⟨498553,531441,71,35441013100404531395438,37778931862957161709568,true,108⟩,
  ⟨45844,531441,7,13348700290906283175902550,154742504910672534362390528,true,112⟩,
  ⟨222991,531441,72,15851937319611929027514,37778931862957161709568,true,116⟩,
  ⟨400138,531441,73,56889829214528632528074,75557863725914323419136,false,104⟩,
  ⟨104893,531441,74,233019347745114714682,1180591620717411303424,true,100⟩,
  ⟨282040,531441,75,5012399103874014526588,9444732965739290427392,false,107⟩,
  ⟨459187,531441,76,65285147406296890685756,75557863725914323419136,false,104⟩,
  ⟨163942,177147,7,1118810709477868795072694,1208925819614629174706176,true,105⟩,
  ⟨13039,19683,23,800865101588662149573568,1208925819614629174706176,true,102⟩,
  ⟨19600,177147,77,16720005205465813071420,151115727451828646838272,false,114⟩,
  ⟨78649,531441,78,22363971452025120672503,151115727451828646838272,true,108⟩,
  ⟨255796,1594323,79,24245293534211556539531,151115727451828646838272,true,108⟩,
  ⟨787237,1594323,80,74617202684821105485622,151115727451828646838272,true,108⟩,
  ⟨1318678,1594323,64,124989111835430654431709,151115727451828646838272,true,109⟩,
  ⟨432943,531441,81,480889803723610228768,590295810358705651712,false,109⟩,
  ⟨137698,531441,22,5011789802951889534445684,19342813113834066795298816,false,111⟩,
  ⟨314845,531441,82,5464264952769237422,9223372036854775808,false,104⟩,
  ⟨491992,531441,83,8538722298387496025,9223372036854775808,false,104⟩,
  ⟨39283,59049,84,6434043185088447242262362,9671406556917033397649408,false,109⟩,
  ⟨58966,177147,85,24561170885028733253,73786976294838206464,false,100⟩,
  ⟨118015,531441,86,1048679032532795777585,4722366482869645213696,false,108⟩,
  ⟨295162,531441,87,2622801193489344182151,4722366482869645213696,false,108⟩,
  ⟨472309,531441,88,4196923354445892586716,4722366482869645213696,false,108⟩,
  ⟨177064,177147,89,1208360770190063548754638,1208925819614629174706176,false,113⟩,
  ⟨992,6561,90,2724267594990268,18014398509481984,false,85⟩,
  ⟨3179,531441,91,28928285270947431059733,4835703278458516698824704,false,106⟩,
  ⟨180326,531441,50,51275918065326656166707,151115727451828646838272,false,108⟩,
  ⟨357473,531441,25,52043687534559337017751352,77371252455336267181195264,false,115⟩,
  ⟨62228,531441,18,283114324772057976575614,2417851639229258349412352,false,110⟩,
  ⟨239375,531441,92,68066554448863172482068,151115727451828646838272,false,97⟩,
  ⟨416522,4782969,84,421114537242569676189018,4835703278458516698824704,false,108⟩,
  ⟨2010845,4782969,61,508253907515518810615979,1208925819614629174706176,false,114⟩,
  ⟨3605168,4782969,22,14929578896922954992594195226,19807040628566084398385987584,false,121⟩,
  ⟨947963,1594323,8,5750489409094429189683694,9671406556917033397649408,false,115⟩,
  ⟨1479404,1594323,93,280446612335420010069802,302231454903657293676544,false,107⟩,
  ⟨121277,531441,22,35312928442153103207769934,154742504910672534362390528,false,114⟩,
  ⟨298424,531441,51,2715430106636790041517867,4835703278458516698824704,false,114⟩,
  ⟨475571,531441,94,8451818748938077358968,9444732965739290427392,false,97⟩,
  ⟨22862,59049,95,7313498672882939241452,18889465931478580854784,false,99⟩,
  ⟨42545,4782969,22,22023311821922215582558046,2475880078570760549798248448,false,118⟩,
  ⟨1636868,4782969,22,1735304542915602566175389458292,5070602400912917605986812821504,false,129⟩,
  ⟨3231191,4782969,8,102088014579412592495609,151115727451828646838272,false,109⟩,
  ⟨573986,1594323,15,6800562248148754094546,18889465931478580854784,true,100⟩,
  ⟨1105427,1594323,96,3274262722993736928202,4722366482869645213696,false,102⟩,
  ⟨219692,531441,97,999514810469616006031194,2417851639229258349412352,false,103⟩,
  ⟨396839,4782969,7,410843672320994142246376150,4951760157141521099596496896,true,117⟩,
  ⟨1991162,4782969,22,8245721565472671368447500820,19807040628566084398385987584,false,121⟩,
  ⟨3585485,4782969,5,58000267350239711593396336,77371252455336267181195264,true,120⟩,
  ⟨928280,4782969,22,62982667982387197304386792678996,324518553658426726783156020576256,false,135⟩,
  ⟨2522603,4782969,8,163226622773993275545856751,309485009821345068724781056,false,120⟩,
  ⟨4116926,4782969,6,16259051068996681627651,18889465931478580854784,true,106⟩,
  ⟨1459721,1594323,51,138357679902872614333194,151115727451828646838272,false,109⟩,
  ⟨101594,1594323,25,19721149704381759314754637,309485009821345068724781056,false,117⟩,
  ⟨633035,1594323,11,30720704911207528889086669,77371252455336267181195264,false,120⟩,
  ⟨1164476,1594323,24,1765972574884988060921417,2417851639229258349412352,true,116⟩,
  ⟨278741,1594323,60,13527093254466136182154388,77371252455336267181195264,false,113⟩,
  ⟨810182,1594323,24,157270042958312900970212884,309485009821345068724781056,true,123⟩,
  ⟨1341623,4782969,17,2712830342695429762622910,9671406556917033397649408,false,112⟩,
  ⟨2935946,4782969,18,5936632528334440895172713,9671406556917033397649408,false,112⟩,
  ⟨4530269,4782969,21,9160434713973452027722515,9671406556917033397649408,false,112⟩,
  ⟨455888,531441,24,8296462156063812200857475,9671406556917033397649408,true,118⟩,
  ⟨160643,177147,9,17129639726555431523094,18889465931478580854784,false,109⟩,
  ⟨9740,19683,7,9347518730996430487838,18889465931478580854784,true,99⟩,
  ⟨16301,59049,98,651833640617609337754,2361183241434822606848,false,104⟩,
  ⟨35984,177147,99,239815786849313923339,1180591620717411303424,true,104⟩,
  ⟨95033,177147,100,633346327088451024480,1180591620717411303424,false,93⟩,
  ⟨154082,531441,101,342292289109196041873,1180591620717411303424,false,93⟩,
  ⟨331229,531441,102,48222884944172360860655956,77371252455336267181195264,false,104⟩,
  ⟨508376,531441,55,74013302429284449921054377,77371252455336267181195264,false,104⟩,
  ⟨55667,177147,98,5935882137531087312852,18889465931478580854784,false,107⟩,
  ⟨114716,177147,103,764523173834830058194,1180591620717411303424,false,93⟩,
  ⟨173765,1594323,24,539692147239477416918931059,4951760157141521099596496896,true,127⟩,
  ⟨705206,1594323,28,16710501604359826025272,37778931862957161709568,false,102⟩,
  ⟨1236647,4782969,104,4883913148668702210299,18889465931478580854784,false,99⟩,
  ⟨2830970,4782969,105,1431091429439346666055750,2417851639229258349412352,false,110⟩,
  ⟨4425293,4782969,30,8948167903396397796772808,9671406556917033397649408,false,111⟩,
  ⟨350912,1594323,106,16630366825183135735181,75557863725914323419136,true,106⟩,
  ⟨882353,1594323,107,41816321400487910208227,75557863725914323419136,true,106⟩,
  ⟨1413794,1594323,108,67002275975792684681272,75557863725914323419136,true,106⟩,
  ⟨528059,1594323,109,6256421254237848473215,18889465931478580854784,false,99⟩,
  ⟨1059500,4782969,3,1071181644634798258472714,4835703278458516698824704,false,108⟩,
  ⟨2653823,4782969,110,10480791943180874315420,18889465931478580854784,true,108⟩,
  ⟨4248146,4782969,111,2147491915136904695511262,2417851639229258349412352,false,125⟩,
  ⟨1590941,4782969,24,12867856071263734244514554,38685626227668133590597632,true,120⟩,
  ⟨3185264,4782969,112,12881532406909889387357035,19342813113834066795298816,false,108⟩,
  ⟨4779587,4782969,113,1208071048636744478278539,1208925819614629174706176,false,109⟩,
  ⟨5366,59049,3,858309939185383568166,9444732965739290427392,false,99⟩,
  ⟨25049,531441,102,14587418891963889444809698,309485009821345068724781056,false,106⟩,
  ⟨202196,531441,55,117749088832412245686403383,309485009821345068724781056,false,106⟩,
  ⟨379343,1594323,114,280902555812658439544,1180591620717411303424,true,87⟩,
  ⟨910784,1594323,115,21581859073657457301952,37778931862957161709568,false,106⟩,
  ⟨1442225,1594323,37,8748758108495320201849450,9671406556917033397649408,false,122⟩,
  ⟨84098,1594323,116,3985566585729709868056,75557863725914323419136,false,104⟩,
  ⟨615539,1594323,117,59743275337798623930575886,154742504910672534362390528,false,116⟩,
  ⟨1146980,1594323,118,54357475736339258814146,75557863725914323419136,false,104⟩,
  ⟨261245,531441,119,9508519509118439443766739,19342813113834066795298816,false,111⟩,
  ⟨438392,4782969,22,113465769816152616596381844,1237940039285380274899124224,false,117⟩,
  ⟨2032715,4782969,8,263056224788973020781378841,618970019642690137449562112,false,121⟩,
  ⟨3627038,4782969,32,234689782334934866632283107,309485009821345068724781056,true,113⟩,
  ⟨969833,4782969,30,15688416441880234890740051,77371252455336267181195264,false,114⟩,
  ⟨2564156,4782969,24,41478833926992323951138463,77371252455336267181195264,true,121⟩,
  ⟨4158479,4782969,120,67269251412104413011536922,77371252455336267181195264,false,121⟩,
  ⟨1501274,1594323,121,72855666810752793732618662,77371252455336267181195264,false,121⟩,
  ⟨143147,177147,122,125042798278394190408808234,154742504910672534362390528,false,118⟩,
  ⟨44732,177147,123,4769865722007718124285,18889465931478580854784,true,102⟩,
  ⟨103781,177147,124,11066354365833911742546,18889465931478580854784,true,102⟩,
  ⟨162830,177147,125,17362843009660105360807,18889465931478580854784,true,102⟩,
  ⟨11927,177147,102,325585017712028302997698,4835703278458516698824704,false,100⟩,
  ⟨70976,177147,55,1937486110531533869272599,4835703278458516698824704,false,100⟩,
  ⟨130025,531441,126,288849870064374954064,1180591620717411303424,false,100⟩,
  ⟨307172,1594323,45,7278724376570795255531,37778931862957161709568,false,100⟩,
  ⟨838613,1594323,127,635894453255141839745731,1208925819614629174706176,false,107⟩,
  ⟨1370054,1594323,128,1038869726460018231314456,1208925819614629174706176,false,107⟩,
  ⟨484319,531441,129,137716601669459092012467,151115727451828646838272,false,104⟩,
  ⟨31610,4782969,8,16362863539867436090583066,2475880078570760549798248448,false,123⟩,
  ⟨1625933,4782969,18,26301756970732946438229078,77371252455336267181195264,false,115⟩,
  ⟨3220256,4782969,8,3333899165174082271912163870,4951760157141521099596496896,false,124⟩,
  ⟨563051,1594323,130,416937804290384844877,1180591620717411303424,true,87⟩,
  ⟨1094492,1594323,131,25934987024944702272601,37778931862957161709568,false,101⟩,
  ⟨208757,531441,15,7598118213924951365218713,19342813113834066795298816,true,110⟩,
  ⟨385904,531441,39,14045722585202973630317105,19342813113834066795298816,false,116⟩,
  ⟨90659,531441,132,402797277800244529844,2361183241434822606848,false,117⟩,
  ⟨267806,531441,63,152301869859650397712269,302231454903657293676544,false,115⟩,
  ⟨444953,1594323,133,329486573126132155734,1180591620717411303424,false,99⟩,
  ⟨976394,1594323,37,46273095255377232440082,75557863725914323419136,false,115⟩,
  ⟨1507835,1594323,134,2286689594581824221220103,2417851639229258349412352,true,114⟩,
  ⟨149708,531441,135,332575485646501298635,1180591620717411303424,false,97⟩,
  ⟨326855,1594323,136,242035341961879466592,1180591620717411303424,true,87⟩,
  ⟨858296,1594323,137,317782941100508283866,590295810358705651712,false,99⟩,
  ⟨1389737,1594323,138,514548211220076834437,590295810358705651712,false,99⟩,
  ⟨504002,531441,8,286626960927942528235177,302231454903657293676544,false,110⟩,
  ⟨51293,4782969,22,13920722195613503547597250627698,1298074214633706907132624082305024,false,137⟩,
  ⟨1645616,4782969,61,212961257492788222277230214,618970019642690137449562112,false,123⟩,
  ⟨3239939,4782969,21,3354276778989479478083342865,4951760157141521099596496896,false,121⟩,
  ⟨582734,1594323,139,431513009484426959734,1180591620717411303424,true,104⟩,
  ⟨1114175,1594323,140,3222826366107672112,4611686018427387904,false,88⟩,
  ⟨228440,531441,134,8514067148413449620146355640,19807040628566084398385987584,true,127⟩,
  ⟨405587,531441,7,15116414024602144419608351501,19807040628566084398385987584,true,119⟩,
  ⟨110342,177147,141,11765964215147933255686,18889465931478580854784,false,109⟩,
  ⟨169391,177147,142,18062452858974126873948,18889465931478580854784,false,107⟩,
  ⟨18488,19683,24,18168665008911041173015375,19342813113834066795298816,true,119⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover2104_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.leaf 3) (.leaf 4) (.split (.split (.split (.leaf 5) (.leaf 6) (.leaf 7)) (.split (.leaf 8) (.leaf 9) (.leaf 10)) (.leaf 11)) (.leaf 12) (.leaf 13))) (.split (.split (.split (.leaf 14) (.leaf 15) (.leaf 16)) (.leaf 17) (.leaf 18)) (.leaf 19) (.split (.leaf 20) (.leaf 21) (.leaf 22)))) (.split (.split (.leaf 23) (.leaf 24) (.leaf 25)) (.split (.leaf 26) (.leaf 27) (.leaf 28)) (.split (.split (.leaf 29) (.split (.split (.leaf 30) (.leaf 31) (.leaf 32)) (.leaf 33) (.split (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.leaf 37) (.split (.leaf 38) (.split (.leaf 39) (.leaf 40) (.leaf 41)) (.split (.leaf 42) (.leaf 43) (.leaf 44))))) (.split (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.split (.leaf 48) (.leaf 49) (.leaf 50)) (.leaf 51))) (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.split (.split (.leaf 55) (.split (.leaf 56) (.leaf 57) (.leaf 58)) (.leaf 59)) (.leaf 60) (.leaf 61)))) (.split (.leaf 62) (.leaf 63) (.leaf 64))) (.split (.split (.split (.split (.leaf 65) (.split (.leaf 66) (.leaf 67) (.split (.leaf 68) (.leaf 69) (.leaf 70))) (.leaf 71)) (.split (.leaf 72) (.split (.leaf 73) (.leaf 74) (.leaf 75)) (.split (.leaf 76) (.leaf 77) (.leaf 78))) (.leaf 79)) (.leaf 80) (.split (.split (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.leaf 84) (.split (.leaf 85) (.leaf 86) (.leaf 87))) (.split (.split (.leaf 88) (.leaf 89) (.leaf 90)) (.leaf 91) (.split (.leaf 92) (.leaf 93) (.leaf 94))) (.split (.split (.split (.leaf 95) (.leaf 96) (.leaf 97)) (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.leaf 101)) (.leaf 102) (.leaf 103)))) (.split (.leaf 104) (.leaf 105) (.split (.leaf 106) (.leaf 107) (.leaf 108))) (.leaf 109)) (.split (.split (.leaf 110) (.split (.leaf 111) (.leaf 112) (.split (.leaf 113) (.leaf 114) (.leaf 115))) (.split (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.leaf 122))) (.leaf 123) (.split (.split (.leaf 124) (.split (.leaf 125) (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.leaf 129)) (.split (.leaf 130) (.leaf 131) (.leaf 132))) (.leaf 133) (.split (.leaf 134) (.split (.leaf 135) (.leaf 136) (.leaf 137)) (.leaf 138)))))
theorem sector2104_2187 : Span 2104 2187 := section_paid cover2104_2187 paths (by decide +kernel)
private def cover992_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 139) (.split (.split (.split (.split (.leaf 140) (.leaf 141) (.leaf 142)) (.split (.leaf 143) (.leaf 144) (.split (.split (.leaf 145) (.leaf 146) (.leaf 147)) (.leaf 148) (.leaf 149))) (.split (.leaf 150) (.leaf 151) (.leaf 152))) (.leaf 153) (.split (.split (.split (.split (.leaf 154) (.leaf 155) (.leaf 156)) (.leaf 157) (.leaf 158)) (.leaf 159) (.split (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.split (.leaf 163) (.leaf 164) (.leaf 165)) (.leaf 166))) (.split (.split (.leaf 167) (.leaf 168) (.leaf 169)) (.split (.leaf 170) (.leaf 171) (.split (.leaf 172) (.leaf 173) (.leaf 174))) (.leaf 175)) (.leaf 176))) (.leaf 177) (.split (.leaf 178) (.split (.leaf 179) (.leaf 180) (.split (.leaf 181) (.leaf 182) (.leaf 183))) (.split (.leaf 184) (.leaf 185) (.split (.split (.leaf 186) (.leaf 187) (.split (.leaf 188) (.leaf 189) (.leaf 190))) (.split (.leaf 191) (.leaf 192) (.leaf 193)) (.split (.leaf 194) (.split (.leaf 195) (.leaf 196) (.leaf 197)) (.split (.leaf 198) (.leaf 199) (.leaf 200))))))) (.split (.split (.leaf 201) (.split (.split (.leaf 202) (.leaf 203) (.split (.leaf 204) (.leaf 205) (.leaf 206))) (.split (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.leaf 210) (.split (.split (.leaf 211) (.leaf 212) (.leaf 213)) (.split (.leaf 214) (.leaf 215) (.leaf 216)) (.leaf 217))) (.leaf 218)) (.split (.leaf 219) (.leaf 220) (.leaf 221))) (.split (.split (.leaf 222) (.leaf 223) (.split (.leaf 224) (.split (.leaf 225) (.leaf 226) (.leaf 227)) (.leaf 228))) (.split (.split (.split (.split (.leaf 229) (.leaf 230) (.leaf 231)) (.leaf 232) (.leaf 233)) (.leaf 234) (.leaf 235)) (.split (.leaf 236) (.leaf 237) (.split (.leaf 238) (.leaf 239) (.leaf 240))) (.split (.leaf 241) (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245))) (.split (.split (.split (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.leaf 249) (.leaf 250)) (.leaf 251) (.leaf 252)) (.leaf 253) (.leaf 254))) (.leaf 255)))
theorem sector992_2187 : Span 992 2187 := section_paid cover992_2187 paths (by decide +kernel)
#print axioms sector2104_2187
end CollatzConjecture.Row314Shared32DirectPage0934
