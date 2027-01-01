import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C11
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C25
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C43
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C47
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C49
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C53
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C71
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C79
import Collatz.Community.Ledger.Row314Common34C83
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F27
import Collatz.Community.Ledger.Row314Common34F28
import Collatz.Community.Ledger.Row314Common34F37
import Collatz.Community.Ledger.Row314Common34F45
import Collatz.Community.Ledger.Row314Exact30ComplementWallet050
import Collatz.Community.Ledger.Row314Exact30ComplementWallet173
import Collatz.Community.Ledger.Row314Exact30PositiveWallet003
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor023
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314Shared32DirectPage0933
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p1 : Price := ⟨(4496543506,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry269 k⟩
private def p2 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p3 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p4 : Price := ⟨(43461082162,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet62 k⟩
private def p5 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p6 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p7 : Price := ⟨(8097596722,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet563 k⟩
private def p8 : Price := ⟨(98160194098,130459631616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet219 k⟩
private def p9 : Price := ⟨(1266367334761522,2533274790395904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1453 k⟩
private def p10 : Price := ⟨(8075293594407730,20266198323167232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet913 k⟩
private def p11 : Price := ⟨(26421285682,115964116992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet325 k⟩
private def p12 : Price := ⟨(103730697010,115964116992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet284 k⟩
private def p13 : Price := ⟨(65075991346,115964116992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet285 k⟩
private def p14 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p15 : Price := ⟨(3804235282,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry480 k⟩
private def p16 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p17 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p18 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p19 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p20 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p21 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p22 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p23 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p24 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p25 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p26 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p27 : Price := ⟨(37025155378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet542 k⟩
private def p28 : Price := ⟨(20064642706,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1663 k⟩
private def p29 : Price := ⟨(5569128082,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1536 k⟩
private def p30 : Price := ⟨(826058386,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry256 k⟩
private def p31 : Price := ⟨(1146843154,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry323 k⟩
private def p32 : Price := ⟨(172350516399922,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet916 k⟩
private def p33 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p34 : Price := ⟨(330680190799666,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet917 k⟩
private def p35 : Price := ⟨(373073554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry205 k⟩
private def p36 : Price := ⟨(524068498,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry209 k⟩
private def p37 : Price := ⟨(297576082,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry206 k⟩
private def p38 : Price := ⟨(15232804498,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry82 k⟩
private def p39 : Price := ⟨(29728319122,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1538 k⟩
private def p40 : Price := ⟨(134601126418,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1537 k⟩
private def p41 : Price := ⟨(787572370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry98 k⟩
private def p42 : Price := ⟨(146588307346,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry441 k⟩
private def p43 : Price := ⟨(489805554401074,633318697598976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet637 k⟩
private def p44 : Price := ⟨(2238023314,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry885 k⟩
private def p45 : Price := ⟨(4049962642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1715 k⟩
private def p46 : Price := ⟨(28394210962,12230590464),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry389 k⟩
private def p47 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p48 : Price := ⟨(5544868110130,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet228 k⟩
private def p49 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p50 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p51 : Price := ⟨(6629400370,130459631616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1184 k⟩
private def p52 : Price := ⟨(124069267090,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry27 k⟩
private def p53 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p54 : Price := ⟨(147131191090,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet616 k⟩
private def p55 : Price := ⟨(13371210252082,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet387 k⟩
private def p56 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p57 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p58 : Price := ⟨(75437005330,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4154 k⟩
private def p59 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p60 : Price := ⟨(10181292562,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry103 k⟩
private def p61 : Price := ⟨(51764364946,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1535 k⟩
private def p62 : Price := ⟨(35102917522,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry182 k⟩
private def p63 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p64 : Price := ⟨(11854292626,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry617 k⟩
private def p65 : Price := ⟨(69836351122,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1919 k⟩
private def p66 : Price := ⟨(134117225362,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2419 k⟩
private def p67 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p68 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p69 : Price := ⟨(92420486866,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry492 k⟩
private def p70 : Price := ⟨(18988377490,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry258 k⟩
private def p71 : Price := ⟨(6970495762,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry98 k⟩
private def p72 : Price := ⟨(433892238130,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet891 k⟩
private def p73 : Price := ⟨(3959426962,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry170 k⟩
private def p74 : Price := ⟨(687961663282,4174708211712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet185 k⟩
private def p75 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p76 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p77 : Price := ⟨(8229752722,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1478 k⟩
private def p78 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p79 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p80 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p81 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p82 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p83 : Price := ⟨(5190558994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry856 k⟩
private def p84 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p85 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p86 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p87 : Price := ⟨(129307152178,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet352 k⟩
private def p88 : Price := ⟨(3177553042,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry513 k⟩
private def p89 : Price := ⟨(4057777810,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry218 k⟩
private def p90 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p91 : Price := ⟨(313507920178,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet511 k⟩
private def p92 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p93 : Price := ⟨(3083585665330,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet825 k⟩
private def p94 : Price := ⟨(16946262802,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1256 k⟩
private def p95 : Price := ⟨(152455474,339738624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet401 k⟩
private def p96 : Price := ⟨(51664178962,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry705 k⟩
private def p97 : Price := ⟨(90318884626,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1108 k⟩
private def p98 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p99 : Price := ⟨(8565434002,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry685 k⟩
private def p100 : Price := ⟨(3906160786,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry922 k⟩
private def p101 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p102 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p103 : Price := ⟨(1272844357426,25048249270272),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray82 k⟩
private def p104 : Price := ⟨(15813191314,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry712 k⟩
private def p105 : Price := ⟨(6753494674,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry265 k⟩
private def p106 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p107 : Price := ⟨(32089548178,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2443 k⟩
private def p108 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p109 : Price := ⟨(6703467922,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1584 k⟩
private def p110 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p111 : Price := ⟨(40526335378,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2284 k⟩
private def p112 : Price := ⟨(11535306130,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2285 k⟩
private def p113 : Price := ⟨(1871629714,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1057 k⟩
private def p114 : Price := ⟨(9278494354,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry710 k⟩
private def p115 : Price := ⟨(401573170,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet111 k⟩
private def p116 : Price := ⟨(27479205586,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1881 k⟩
private def p117 : Price := ⟨(41974720210,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2552 k⟩
private def p118 : Price := ⟨(20045547154,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry151 k⟩
private def p119 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p120 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p121 : Price := ⟨(135013846834,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet98 k⟩
private def p122 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p123 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p124 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p125 : Price := ⟨(301291573042,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet105 k⟩
private def p126 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p127 : Price := ⟨(44680062610,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2682 k⟩
private def p128 : Price := ⟨(86172042898,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry829 k⟩
private def p129 : Price := ⟨(1297148626,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry114 k⟩
private def p130 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p131 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p132 : Price := ⟨(3610912402,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry755 k⟩
private def p133 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p134 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p135 : Price := ⟨(672168641842,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1222 k⟩
private def p136 : Price := ⟨(124245142930,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry371 k⟩
private def p137 : Price := ⟨(10858615570,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry306 k⟩
private def p138 : Price := ⟨(3564095122,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1394 k⟩
private def p139 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p140 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p141 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p142 : Price := ⟨(27723286162,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1395 k⟩
private def p143 : Price := ⟨(13227771538,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry381 k⟩
private def p144 : Price := ⟨(20475528850,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry382 k⟩
private def p145 : Price := ⟨(3411438994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry244 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141, p142, p143, p144, p145]
private def entries : Array Entry := #[
  ⟨2075,59049,0,10621539350009495582218,302231454903657293676544,false,105⟩,
  ⟨21758,59049,0,435020928325111693259,1180591620717411303424,false,97⟩,
  ⟨41441,1594323,1,7855895405646210791360,302231454903657293676544,true,107⟩,
  ⟨572882,1594323,2,1696870526669770448180,4722366482869645213696,false,105⟩,
  ⟨1104323,1594323,3,104671766004042203287861,151115727451828646838272,false,110⟩,
  ⟨218588,531441,4,7769469032384858141641,18889465931478580854784,true,107⟩,
  ⟨395735,531441,5,28131915352422103519805,37778931862957161709568,false,101⟩,
  ⟨100490,531441,6,57148958984011665004809,302231454903657293676544,false,96⟩,
  ⟨277637,1594323,7,842094812187897402117290,4835703278458516698824704,false,112⟩,
  ⟨809078,1594323,0,19631967240059223747136726,38685626227668133590597632,false,112⟩,
  ⟨1340519,1594323,8,2032948498913454267333546,2417851639229258349412352,true,110⟩,
  ⟨454784,531441,9,1034546382345799443156693,1208925819614629174706176,false,128⟩,
  ⟨159539,177147,10,1063244903333023800416,1180591620717411303424,false,121⟩,
  ⟨8636,531441,11,2398156039338244803,147573952589676412928,false,99⟩,
  ⟨185783,531441,12,51589473569230382445,147573952589676412928,false,99⟩,
  ⟨362930,531441,13,100780791099122520088,147573952589676412928,false,99⟩,
  ⟨67685,177147,14,230956178013826547926442,604462909807314587353088,false,114⟩,
  ⟨126734,531441,15,4504623068919424413654,18889465931478580854784,true,105⟩,
  ⟨303881,1594323,16,115211858269286592340432,604462909807314587353088,true,109⟩,
  ⟨835322,4782969,17,26391624572643732343732,151115727451828646838272,false,111⟩,
  ⟨2429645,4782969,18,314423434130445440163112763,618970019642690137449562112,false,118⟩,
  ⟨4023968,4782969,19,520746774011342152646300134,618970019642690137449562112,false,118⟩,
  ⟨1366763,4782969,20,172729043824720994636385,604462909807314587353088,false,111⟩,
  ⟨2961086,4782969,21,1496866721708636761682989,2417851639229258349412352,false,109⟩,
  ⟨4555409,4782969,0,575704317029597386205111,604462909807314587353088,false,106⟩,
  ⟨481028,1594323,22,182374403803432657601886,604462909807314587353088,false,106⟩,
  ⟨1012469,4782969,0,524099639167482338490025586,2475880078570760549798248448,false,118⟩,
  ⟨2606792,4782969,23,172722303832456856118115119060,316912650057057350374175801344,false,130⟩,
  ⟨4201115,4782969,24,2123717146694000037456566,2417851639229258349412352,true,106⟩,
  ⟨1543910,1594323,0,4682797416066472393364895,4835703278458516698824704,false,109⟩,
  ⟨28319,59049,25,593701398193363460527260465,1237940039285380274899124224,false,122⟩,
  ⟨48002,59049,24,15724188718049326335838678,19342813113834066795298816,true,109⟩,
  ⟨15197,19683,26,233352254652466682531531,302231454903657293676544,false,103⟩,
  ⟨4262,19683,27,63912002751075702517,295147905179352825856,false,101⟩,
  ⟨10823,19683,5,1329517672946564938160594,2417851639229258349412352,true,107⟩,
  ⟨17384,177147,28,28964141430071583676,295147905179352825856,false,97⟩,
  ⟨76433,177147,21,16300387390701549947109,37778931862957161709568,true,103⟩,
  ⟨135482,177147,29,225729411549640134247,295147905179352825856,false,97⟩,
  ⟨37067,531441,30,168641476243910224841119,2417851639229258349412352,false,104⟩,
  ⟨214214,1594323,31,162432003775610501329762,1208925819614629174706176,false,107⟩,
  ⟨745655,4782969,32,92025923987709455224,590295810358705651712,false,113⟩,
  ⟨2339978,4782969,33,1240348734063546950469751509415,2535301200456458802993406410752,true,136⟩,
  ⟨3934301,4782969,34,485556464226846556365,590295810358705651712,false,113⟩,
  ⟨1277096,1594323,23,484191275092681642233592,604462909807314587353088,true,111⟩,
  ⟨391361,531441,35,1780542569063415791116021,2417851639229258349412352,false,104⟩,
  ⟨96116,531441,25,6996666534087911774191097,38685626227668133590597632,false,117⟩,
  ⟨273263,531441,36,1243242204790247269024387,2417851639229258349412352,false,104⟩,
  ⟨450410,531441,37,2049192751200000052161838,2417851639229258349412352,false,104⟩,
  ⟨155165,177147,24,16942604172409889926386253,19342813113834066795298816,true,109⟩,
  ⟨56750,177147,38,94552564803261100533,295147905179352825856,false,97⟩,
  ⟨115799,177147,39,192935199863045375818,295147905179352825856,false,97⟩,
  ⟨174848,177147,40,582635669845659302207,590295810358705651712,false,98⟩,
  ⟨6449,531441,23,895427911459911675,73786976294838206464,false,98⟩,
  ⟨183596,531441,14,52205745513279448057361,151115727451828646838272,false,112⟩,
  ⟨360743,531441,41,25644413665972249250861,37778931862957161709568,false,99⟩,
  ⟨65498,177147,42,3492088639913702892493,9444732965739290427392,false,107⟩,
  ⟨124547,177147,3,27198803811642571577854428,38685626227668133590597632,false,118⟩,
  ⟨26132,177147,43,21769673312056849266,147573952589676412928,false,113⟩,
  ⟨85181,177147,44,36332027311077881297631,75557863725914323419136,false,102⟩,
  ⟨144230,177147,45,61517981886382655770676,75557863725914323419136,false,102⟩,
  ⟨45815,531441,46,101778077747611275947,1180591620717411303424,false,94⟩,
  ⟨222962,531441,47,30956788624171773568,73786976294838206464,false,101⟩,
  ⟨400109,531441,48,13888111847279460597,18446744073709551616,false,103⟩,
  ⟨104864,531441,49,238545842681846077095014,1208925819614629174706176,false,112⟩,
  ⟨282011,531441,50,10023767435730038572870,18889465931478580854784,false,100⟩,
  ⟨459158,1594323,51,5312583359230544333,18446744073709551616,true,93⟩,
  ⟨990599,1594323,52,5868287001839135507652,9444732965739290427392,false,104⟩,
  ⟨1522040,4782969,33,787876529111235062816953747,2475880078570760549798248448,true,126⟩,
  ⟨3116363,4782969,53,1538438690790960228681,2361183241434822606848,false,104⟩,
  ⟨4710686,4782969,21,38100988252475136916913312,38685626227668133590597632,false,113⟩,
  ⟨163913,1594323,54,3884072226563939662686,37778931862957161709568,false,110⟩,
  ⟨695354,1594323,5,539919958481840599833292197,1237940039285380274899124224,false,116⟩,
  ⟨1226795,4782969,20,39690276593484751033318793,154742504910672534362390528,false,119⟩,
  ⟨2821118,4782969,55,43521457464079346253,73786976294838206464,false,106⟩,
  ⟨4415441,4782969,56,2179747719328813282393,2361183241434822606848,true,103⟩,
  ⟨341060,1594323,23,505108207653004296345,2361183241434822606848,false,103⟩,
  ⟨872501,1594323,57,1292169288131278498628,2361183241434822606848,false,105⟩,
  ⟨1403942,4782969,20,2906974750660173777213597796,9903520314283042199192993792,false,125⟩,
  ⟨2998265,4782969,58,11841102960118334154023,18889465931478580854784,false,108⟩,
  ⟨4592588,4782969,59,1160805862652449777426218,1208925819614629174706176,false,117⟩,
  ⟨518207,1594323,60,6139695209166098910183,18889465931478580854784,false,104⟩,
  ⟨1049648,1594323,61,49744735411969170113781,75557863725914323419136,false,102⟩,
  ⟨1581089,1594323,62,18732672496818486146706,18889465931478580854784,false,106⟩,
  ⟨13010,59049,63,532722618361049733068803,2417851639229258349412352,true,113⟩,
  ⟨32693,177147,64,851105476869457573,4611686018427387904,false,93⟩,
  ⟨91742,177147,65,2388334149678586874,4611686018427387904,false,93⟩,
  ⟨150791,177147,66,1962781411243858087,2305843009213693952,false,95⟩,
  ⟨52376,59049,67,65448721654680032328,73786976294838206464,false,97⟩,
  ⟨19571,531441,68,11397302051521905694062813,309485009821345068724781056,false,117⟩,
  ⟨196718,1594323,69,9322833007159038243462,75557863725914323419136,false,110⟩,
  ⟨728159,1594323,70,1078399611951994147390,2361183241434822606848,false,99⟩,
  ⟨1259600,1594323,71,238778968631074348758213,302231454903657293676544,false,110⟩,
  ⟨373865,531441,72,3244290380662957104,4611686018427387904,false,98⟩,
  ⟨78620,531441,33,23441676986882401847265001860,158456325028528675187087900672,true,132⟩,
  ⟨255767,531441,73,4545477151655671611008,9444732965739290427392,true,105⟩,
  ⟨432914,4782969,74,13677727064122254969136,151115727451828646838272,false,111⟩,
  ⟨2027237,4782969,33,67160911343498616022213414913,158456325028528675187087900672,true,132⟩,
  ⟨3621560,4782969,0,1874682599265752725279833775,2475880078570760549798248448,false,118⟩,
  ⟨964355,4782969,75,1949975260650161362208013,9671406556917033397649408,false,117⟩,
  ⟨2558678,4782969,5,20210068149567080057647,37778931862957161709568,false,101⟩,
  ⟨4153001,4782969,14,2050190339826216705885,2361183241434822606848,false,106⟩,
  ⟨1495796,4782969,76,3097165812937214368144668224,9903520314283042199192993792,false,119⟩,
  ⟨3090119,4782969,2,199948101594736305246113336,309485009821345068724781056,false,121⟩,
  ⟨4684442,4782969,25,1212439086140738645950833375,1237940039285380274899124224,false,122⟩,
  ⟨137669,1594323,17,6371478134670851748,73786976294838206464,false,100⟩,
  ⟨669110,4782969,33,676487427951098168830876,4835703278458516698824704,true,117⟩,
  ⟨2263433,4782969,23,572097130192650933776444,1208925819614629174706176,false,112⟩,
  ⟨3857756,4782969,33,62404633817441748822090867,77371252455336267181195264,true,121⟩,
  ⟨1200551,1594323,77,28448151380256250568495,37778931862957161709568,false,105⟩,
  ⟨314816,4782969,78,4973237267223736782861,75557863725914323419136,true,106⟩,
  ⟨1909139,14348907,0,20588674964499463684031838,154742504910672534362390528,false,114⟩,
  ⟨6692108,129140163,76,250588576162234867377878,4835703278458516698824704,false,108⟩,
  ⟨49738829,129140163,0,244120245892774682119737178482,633825300114114700748351602688,false,126⟩,
  ⟨92785550,129140163,79,27795126094409967999421451,38685626227668133590597632,true,117⟩,
  ⟨21041015,43046721,80,4840789650035118424900683900,9903520314283042199192993792,true,126⟩,
  ⟨35389922,43046721,24,508872693008091614039480149,618970019642690137449562112,true,114⟩,
  ⟨11475077,14348907,81,7734396556559238745351619,9671406556917033397649408,false,110⟩,
  ⟨3503462,4782969,63,55345146417833285728951,75557863725914323419136,false,108⟩,
  ⟨846257,1594323,82,5133525296252926057168512,9671406556917033397649408,false,118⟩,
  ⟨1377698,1594323,83,261166483809123037178697,302231454903657293676544,false,108⟩,
  ⟨491963,4782969,84,242864895764994463606,2361183241434822606848,false,106⟩,
  ⟨2086286,4782969,85,17279290567444186953661644656,39614081257132168796771975168,false,122⟩,
  ⟨3680609,4782969,33,58143585815089371781511,75557863725914323419136,true,111⟩,
  ⟨1023404,4782969,0,529760087449537117982015115,2475880078570760549798248448,false,118⟩,
  ⟨2617727,4782969,79,5420213787892495871659072224,9903520314283042199192993792,true,125⟩,
  ⟨4212050,4782969,0,279084391231578984684482307416,316912650057057350374175801344,false,125⟩,
  ⟨1554845,1594323,86,9658294487488792815515239452,9903520314283042199192993792,false,124⟩,
  ⟨39254,177147,22,32701077207588435409,147573952589676412928,false,94⟩,
  ⟨98303,531441,87,7155866642020702447403445,38685626227668133590597632,false,121⟩,
  ⟨275450,531441,88,78324513221002917881260,151115727451828646838272,false,107⟩,
  ⟨452597,531441,49,2059142757945799469237463,2417851639229258349412352,false,113⟩,
  ⟨157352,177147,89,4194678792555926742236,4722366482869645213696,false,97⟩,
  ⟨58937,177147,90,201106157776428296699128,604462909807314587353088,false,106⟩,
  ⟨117986,177147,91,12581056074339577890105,18889465931478580854784,true,110⟩,
  ⟨177035,531441,30,402720953987536458845234,1208925819614629174706176,false,103⟩,
  ⟨354182,531441,35,805696227192412850413960,1208925819614629174706176,false,103⟩,
  ⟨531329,1594323,92,12590328129138429603986,37778931862957161709568,false,104⟩,
  ⟨1062770,1594323,86,51575409493587592889362404,77371252455336267181195264,false,117⟩,
  ⟨1594211,1594323,23,2361017669027700254814,2361183241434822606848,false,103⟩,
  ⟨1167,6561,93,801190345598632,4503599627370496,false,92⟩,
  ⟨3354,531441,94,238442580620541222651,37778931862957161709568,false,107⟩,
  ⟨180501,531441,95,1642421743138934842774285,4835703278458516698824704,false,104⟩,
  ⟨357648,531441,24,208276661501340186179147958,309485009821345068724781056,true,113⟩,
  ⟨62403,531441,0,141955253648149449647754,1208925819614629174706176,false,107⟩,
  ⟨239550,531441,96,8514539482078528769007,18889465931478580854784,true,106⟩,
  ⟨416697,531441,97,14811028125904722387268,18889465931478580854784,true,106⟩,
  ⟨121452,177147,98,828841034149324740511979,1208925819614629174706176,true,112⟩,
  ⟨23037,177147,99,9595677417472173332,73786976294838206464,false,92⟩,
  ⟨82086,1594323,68,3890214250088475551846,75557863725914323419136,false,105⟩,
  ⟨613527,1594323,100,7269042206348312506222,18889465931478580854784,true,99⟩,
  ⟨1144968,4782969,24,37931973538006887823967314822,158456325028528675187087900672,true,122⟩,
  ⟨2739291,4782969,101,1384746529350531711115466,2417851639229258349412352,false,105⟩,
  ⟨4333614,4782969,102,2190697075760284494252917,2417851639229258349412352,false,105⟩,
  ⟨259233,1594323,26,12580385220461295318558915,77371252455336267181195264,true,111⟩,
  ⟨790674,1594323,33,37471487017161508182573,75557863725914323419136,true,111⟩,
  ⟨1322115,4782969,103,652681683254857110996,2361183241434822606848,false,106⟩,
  ⟨2916438,4782969,26,47177490882007246873517008,77371252455336267181195264,true,111⟩,
  ⟨4510761,4782969,78,583743266936954687471323432,618970019642690137449562112,false,119⟩,
  ⟨436380,531441,104,60588429590698218360,73786976294838206464,false,92⟩,
  ⟨141135,177147,105,58786994947364310975,73786976294838206464,false,92⟩,
  ⟨42720,59049,106,223903234464887975746825403,309485009821345068724781056,false,115⟩,
  ⟨9915,531441,107,88106143353736112259,4722366482869645213696,false,101⟩,
  ⟨187062,531441,49,6808487134454925380915655,19342813113834066795298816,false,116⟩,
  ⟨364209,1594323,0,276168573036103075958623,1208925819614629174706176,false,107⟩,
  ⟨895650,1594323,108,21223245195030608360230,37778931862957161709568,false,106⟩,
  ⟨1427091,1594323,5,138511247289069549964301083,154742504910672534362390528,false,113⟩,
  ⟨68964,531441,109,2451254121357008988459,18889465931478580854784,false,103⟩,
  ⟨246111,1594323,110,186618512323908322276686,1208925819614629174706176,false,107⟩,
  ⟨777552,1594323,111,9212402898887261153834,18889465931478580854784,false,103⟩,
  ⟨1308993,1594323,112,15508891542713454772096,18889465931478580854784,false,103⟩,
  ⟨423258,531441,113,15044231409009396224982,18889465931478580854784,false,103⟩,
  ⟨128013,531441,114,1137520917324768381969,4722366482869645213696,true,102⟩,
  ⟨305160,531441,26,177710240778244376922379459,309485009821345068724781056,true,113⟩,
  ⟨482307,531441,115,2246975285749541865311785708,2475880078570760549798248448,true,118⟩,
  ⟨29598,59049,33,1211943654983768788430495,2417851639229258349412352,true,116⟩,
  ⟨49281,59049,0,32286307222296345145087252,38685626227668133590597632,false,112⟩,
  ⟨16476,59049,23,345417364843827336365496376,1237940039285380274899124224,false,122⟩,
  ⟨36159,531441,116,1285237705833639799892,18889465931478580854784,true,103⟩,
  ⟨213306,1594323,117,2527242116553277806051,18889465931478580854784,true,103⟩,
  ⟨744747,1594323,20,2258875074657144684623993,4835703278458516698824704,false,114⟩,
  ⟨1276188,1594323,118,120961755233645320340591,151115727451828646838272,false,105⟩,
  ⟨390453,531441,26,444102879791552865165251,604462909807314587353088,true,104⟩,
  ⟨95208,177147,0,649740912724935233148110,1208925819614629174706176,false,107⟩,
  ⟨154257,177147,5,4210864743719246498867305,4835703278458516698824704,true,108⟩,
  ⟨55842,4782969,119,903326176209424526464698,77371252455336267181195264,false,120⟩,
  ⟨1650165,4782969,24,106774974645286054347452230,309485009821345068724781056,true,113⟩,
  ⟨3244488,4782969,33,839746578342937642356184271,1237940039285380274899124224,true,125⟩,
  ⟨587283,4782969,19,593758250286257554995677,4835703278458516698824704,false,111⟩,
  ⟨2181606,4782969,74,137853708944110195079411,302231454903657293676544,false,112⟩,
  ⟨3775929,4782969,120,3817560435925268687545480,4835703278458516698824704,false,111⟩,
  ⟨1118724,4782969,33,1131058614559426077087273,4835703278458516698824704,true,117⟩,
  ⟨2713047,4782969,68,1404395370178013001401452765,2475880078570760549798248448,false,120⟩,
  ⟨4307370,4782969,121,34838886401587497677096787,38685626227668133590597632,false,123⟩,
  ⟨232989,531441,122,1060011033468653431205646,2417851639229258349412352,false,110⟩,
  ⟨410136,1594323,76,10190638174909269138599105274,39614081257132168796771975168,false,121⟩,
  ⟨941577,1594323,26,22847003835240877673362307,38685626227668133590597632,true,110⟩,
  ⟨1473018,1594323,0,9150006419916012084111772350,9903520314283042199192993792,false,120⟩,
  ⟨114891,1594323,0,178418575085392182310916586,2475880078570760549798248448,false,118⟩,
  ⟨646332,1594323,90,7841499489132648689403387,19342813113834066795298816,false,111⟩,
  ⟨1177773,4782969,26,76208553922190245090683731,309485009821345068724781056,true,113⟩,
  ⟨2772096,4782969,0,2869923581802217621316442526,4951760157141521099596496896,false,119⟩,
  ⟨4366419,4782969,0,17658243362692934848366960,19342813113834066795298816,false,111⟩,
  ⟨292038,4782969,0,37793030132771205468486156,618970019642690137449562112,false,116⟩,
  ⟨1886361,4782969,123,15257273125854244871979571,38685626227668133590597632,false,117⟩,
  ⟨3480684,4782969,0,900879419789129260869712350,1237940039285380274899124224,false,117⟩,
  ⟨823479,1594323,33,5115238884467365262218273279,9903520314283042199192993792,true,128⟩,
  ⟨1354920,1594323,90,8219152658751672521434890,9671406556917033397649408,false,110⟩,
  ⟨469185,531441,5,33353308781484226177951,37778931862957161709568,false,101⟩,
  ⟨173940,1594323,124,16882364828417475630076360,154742504910672534362390528,true,120⟩,
  ⟨705381,1594323,0,273852799194566615003492842,618970019642690137449562112,false,116⟩,
  ⟨1236822,4782969,76,625229347754509540998262,2417851639229258349412352,false,107⟩,
  ⟨2831145,4782969,33,732764105812102309957494515,1237940039285380274899124224,true,125⟩,
  ⟨4425468,4782969,78,35794087049184241716370896,38685626227668133590597632,true,115⟩,
  ⟨351087,1594323,33,2180862495050167573568553363,9903520314283042199192993792,true,128⟩,
  ⟨882528,1594323,76,342627245821532185831208046,618970019642690137449562112,false,115⟩,
  ⟨1413969,4782969,0,357389704233352147340110,1208925819614629174706176,false,107⟩,
  ⟨3008292,4782969,20,24915639580695872762964724169,39614081257132168796771975168,false,127⟩,
  ⟨4602615,4782969,23,9530083333268315590472178936,9903520314283042199192993792,false,125⟩,
  ⟨528234,531441,23,307617528851401566263645652,309485009821345068724781056,false,120⟩,
  ⟨5541,59049,125,27696897845413390860,295147905179352825856,false,104⟩,
  ⟨25224,59049,50,8069090105932650633331,18889465931478580854784,false,100⟩,
  ⟨44907,177147,33,598565781239951843815,2361183241434822606848,true,106⟩,
  ⟨103956,177147,126,11351055251195707769643390,19342813113834066795298816,false,118⟩,
  ⟨163005,531441,127,2896917256262000331175,9444732965739290427392,false,101⟩,
  ⟨340152,531441,23,1511290394543774285076,2361183241434822606848,false,103⟩,
  ⟨517299,531441,128,9193405900088193949436,9444732965739290427392,false,103⟩,
  ⟨12102,59049,0,495543169286210758974834,2417851639229258349412352,false,108⟩,
  ⟨31785,177147,129,54228904820665147588007,302231454903657293676544,false,106⟩,
  ⟨90834,531441,130,1614299199186294223752,9444732965739290427392,false,99⟩,
  ⟨267981,531441,131,76200696337590256526117,151115727451828646838272,false,99⟩,
  ⟨445128,1594323,132,42190868496066601824070,151115727451828646838272,false,106⟩,
  ⟨976569,1594323,90,47392142155098189194321418,77371252455336267181195264,false,113⟩,
  ⟨1508010,4782969,133,381159164792761865910007,1208925819614629174706176,false,114⟩,
  ⟨3102333,4782969,134,802953664509581575658222589,1237940039285380274899124224,false,116⟩,
  ⟨4696656,4782969,0,37987510758480468769518666,38685626227668133590597632,false,112⟩,
  ⟨149883,531441,135,5202566353822903307,18446744073709551616,false,101⟩,
  ⟨327030,531441,18,23247833180281693210371,37778931862957161709568,false,104⟩,
  ⟨504177,531441,19,35840810467934080446894,37778931862957161709568,false,104⟩,
  ⟨51468,59049,136,128628189825788349929,147573952589676412928,false,101⟩,
  ⟨18663,531441,49,331681142110588116328,9444732965739290427392,false,105⟩,
  ⟨195810,531441,47,27839403712189479403673,75557863725914323419136,false,111⟩,
  ⟨372957,531441,137,13256339571873563469179,18889465931478580854784,false,105⟩,
  ⟨77712,177147,138,8286575496489722316232,18889465931478580854784,false,102⟩,
  ⟨136761,531441,139,77776342081684884983964,302231454903657293676544,true,115⟩,
  ⟨313908,531441,119,45701161058023419616293344,77371252455336267181195264,false,120⟩,
  ⟨491055,531441,140,279263978684123080768325,302231454903657293676544,false,113⟩,
  ⟨38346,1594323,49,7443645145280226622379582,309485009821345068724781056,false,120⟩,
  ⟨569787,1594323,90,110605315085728582863973267,309485009821345068724781056,false,115⟩,
  ⟨1101228,4782969,14,1140090586806277008563025255,4951760157141521099596496896,false,127⟩,
  ⟨2695551,4782969,141,10645589087880900224413,18889465931478580854784,false,106⟩,
  ⟨4289874,4782969,76,138789500778144512759187962,154742504910672534362390528,false,113⟩,
  ⟨215493,531441,142,7659460777361391364058,18889465931478580854784,false,102⟩,
  ⟨392640,531441,23,28581784414592174043790602,38685626227668133590597632,false,117⟩,
  ⟨97395,177147,143,10385405044431786855652,18889465931478580854784,false,102⟩,
  ⟨156444,177147,144,16681893688257980473913,18889465931478580854784,false,102⟩,
  ⟨58029,59049,145,37126475691285946660870,37778931862957161709568,false,105⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover2075_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.leaf 1) (.split (.split (.split (.leaf 2) (.leaf 3) (.leaf 4)) (.leaf 5) (.leaf 6)) (.split (.leaf 7) (.split (.leaf 8) (.leaf 9) (.leaf 10)) (.leaf 11)) (.leaf 12))) (.split (.split (.split (.leaf 13) (.leaf 14) (.leaf 15)) (.leaf 16) (.split (.leaf 17) (.split (.leaf 18) (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.split (.leaf 22) (.leaf 23) (.leaf 24))) (.split (.leaf 25) (.split (.leaf 26) (.leaf 27) (.leaf 28)) (.leaf 29)))) (.leaf 30) (.leaf 31)) (.leaf 32)) (.split (.leaf 33) (.leaf 34) (.split (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.split (.split (.leaf 38) (.split (.leaf 39) (.split (.leaf 40) (.leaf 41) (.leaf 42)) (.leaf 43)) (.leaf 44)) (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.leaf 48)) (.split (.leaf 49) (.leaf 50) (.leaf 51)))) (.split (.split (.split (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55) (.leaf 56)) (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.split (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.split (.leaf 63) (.leaf 64) (.split (.leaf 65) (.leaf 66) (.split (.leaf 67) (.leaf 68) (.leaf 69)))) (.split (.split (.leaf 70) (.leaf 71) (.split (.leaf 72) (.leaf 73) (.leaf 74))) (.split (.leaf 75) (.leaf 76) (.split (.leaf 77) (.leaf 78) (.leaf 79))) (.split (.leaf 80) (.leaf 81) (.leaf 82))))) (.split (.leaf 83) (.split (.leaf 84) (.leaf 85) (.leaf 86)) (.leaf 87)) (.split (.split (.split (.leaf 88) (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.leaf 92)) (.split (.leaf 93) (.leaf 94) (.split (.split (.leaf 95) (.leaf 96) (.leaf 97)) (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.split (.leaf 101) (.leaf 102) (.leaf 103)))) (.split (.split (.leaf 104) (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.leaf 108)) (.split (.split (.leaf 109) (.split (.leaf 110) (.split (.split (.leaf 111) (.leaf 112) (.leaf 113)) (.leaf 114) (.leaf 115)) (.leaf 116)) (.leaf 117)) (.leaf 118) (.leaf 119)) (.split (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.split (.leaf 123) (.leaf 124) (.leaf 125)) (.leaf 126)))) (.split (.leaf 127) (.split (.leaf 128) (.leaf 129) (.leaf 130)) (.leaf 131)) (.split (.leaf 132) (.leaf 133) (.split (.leaf 134) (.leaf 135) (.split (.leaf 136) (.leaf 137) (.leaf 138)))))))
theorem sector2075_2187 : Span 2075 2187 := section_paid cover2075_2187 paths (by decide +kernel)
private def cover1167_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 139) (.split (.split (.split (.split (.leaf 140) (.leaf 141) (.leaf 142)) (.split (.leaf 143) (.leaf 144) (.leaf 145)) (.leaf 146)) (.split (.leaf 147) (.split (.split (.leaf 148) (.leaf 149) (.split (.leaf 150) (.leaf 151) (.leaf 152))) (.split (.leaf 153) (.leaf 154) (.split (.leaf 155) (.leaf 156) (.leaf 157))) (.leaf 158)) (.leaf 159)) (.leaf 160)) (.split (.split (.split (.leaf 161) (.leaf 162) (.split (.leaf 163) (.leaf 164) (.leaf 165))) (.split (.leaf 166) (.split (.leaf 167) (.leaf 168) (.leaf 169)) (.leaf 170)) (.split (.leaf 171) (.leaf 172) (.leaf 173))) (.leaf 174) (.leaf 175)) (.split (.leaf 176) (.split (.split (.leaf 177) (.split (.leaf 178) (.leaf 179) (.leaf 180)) (.leaf 181)) (.leaf 182) (.leaf 183)) (.split (.split (.split (.split (.leaf 184) (.leaf 185) (.leaf 186)) (.split (.leaf 187) (.leaf 188) (.leaf 189)) (.split (.leaf 190) (.leaf 191) (.leaf 192))) (.leaf 193) (.split (.leaf 194) (.leaf 195) (.leaf 196))) (.split (.split (.leaf 197) (.leaf 198) (.split (.leaf 199) (.leaf 200) (.leaf 201))) (.split (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.leaf 205) (.leaf 206)) (.leaf 207)) (.split (.split (.leaf 208) (.leaf 209) (.split (.leaf 210) (.leaf 211) (.leaf 212))) (.split (.leaf 213) (.leaf 214) (.split (.leaf 215) (.leaf 216) (.leaf 217))) (.leaf 218))))) (.split (.split (.leaf 219) (.leaf 220) (.split (.leaf 221) (.leaf 222) (.split (.leaf 223) (.leaf 224) (.leaf 225)))) (.split (.leaf 226) (.split (.leaf 227) (.split (.leaf 228) (.leaf 229) (.split (.leaf 230) (.leaf 231) (.split (.leaf 232) (.leaf 233) (.leaf 234)))) (.split (.leaf 235) (.leaf 236) (.leaf 237))) (.leaf 238)) (.split (.split (.split (.leaf 239) (.leaf 240) (.leaf 241)) (.leaf 242) (.split (.leaf 243) (.leaf 244) (.leaf 245))) (.split (.split (.split (.leaf 246) (.leaf 247) (.split (.leaf 248) (.leaf 249) (.leaf 250))) (.leaf 251) (.leaf 252)) (.leaf 253) (.leaf 254)) (.leaf 255))))
theorem sector1167_2187 : Span 1167 2187 := section_paid cover1167_2187 paths (by decide +kernel)
#print axioms sector2075_2187
end CollatzConjecture.Row314Shared32DirectPage0933
