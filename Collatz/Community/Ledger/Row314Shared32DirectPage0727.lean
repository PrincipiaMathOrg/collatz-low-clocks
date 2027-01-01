import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C40
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C50
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34F17
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F31
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet034
import Collatz.Community.Ledger.Row314Exact30ComplementWallet049
import Collatz.Community.Ledger.Row314Exact30ComplementWallet168
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Carry025
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor024
import Collatz.Community.Ledger.Row314Shared54Floor025
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314Shared32DirectPage0727
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p1 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p2 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p3 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p4 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p5 : Price := ⟨(109715558194,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet640 k⟩
private def p6 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p7 : Price := ⟨(3411438994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry244 k⟩
private def p8 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p9 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p10 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p11 : Price := ⟨(80683943986,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet134 k⟩
private def p12 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p13 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p14 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p15 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p16 : Price := ⟨(2139818261554,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4053 k⟩
private def p17 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p18 : Price := ⟨(23220527410,48922361856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet133 k⟩
private def p19 : Price := ⟨(1006058386,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1188 k⟩
private def p20 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p21 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p22 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p23 : Price := ⟨(64219973266,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry495 k⟩
private def p24 : Price := ⟨(50436191890,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2714 k⟩
private def p25 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p26 : Price := ⟨(90318884626,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1108 k⟩
private def p27 : Price := ⟨(51664178962,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry705 k⟩
private def p28 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p29 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p30 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p31 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p32 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p33 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p34 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p35 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p36 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p37 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p38 : Price := ⟨(326185177906,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet570 k⟩
private def p39 : Price := ⟨(1691399890,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry500 k⟩
private def p40 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p41 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p42 : Price := ⟨(296101522,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry287 k⟩
private def p43 : Price := ⟨(69609106,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry261 k⟩
private def p44 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p45 : Price := ⟨(922273426,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry265 k⟩
private def p46 : Price := ⟨(469288594,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry264 k⟩
private def p47 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p48 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p49 : Price := ⟨(4122953362,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2251 k⟩
private def p50 : Price := ⟨(29206162,191102976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry230 k⟩
private def p51 : Price := ⟨(1073268370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry169 k⟩
private def p52 : Price := ⟨(620283538,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry168 k⟩
private def p53 : Price := ⟨(4525026706,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry234 k⟩
private def p54 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p55 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p56 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p57 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p58 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p59 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p60 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p61 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p62 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p63 : Price := ⟨(151359049522,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet998 k⟩
private def p64 : Price := ⟨(121864941586,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry231 k⟩
private def p65 : Price := ⟨(654015538,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet242 k⟩
private def p66 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p67 : Price := ⟨(52587464338,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1497 k⟩
private def p68 : Price := ⟨(206332646194,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet120 k⟩
private def p69 : Price := ⟨(23596435090,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry735 k⟩
private def p70 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p71 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p72 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p73 : Price := ⟨(3156453010,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry128 k⟩
private def p74 : Price := ⟨(1344513682,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry251 k⟩
private def p75 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p76 : Price := ⟨(136554130,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1304 k⟩
private def p77 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p78 : Price := ⟨(13891678354,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1180 k⟩
private def p79 : Price := ⟨(21139435666,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray822 k⟩
private def p80 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p81 : Price := ⟨(14261709394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry538 k⟩
private def p82 : Price := ⟨(33684735250,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry339 k⟩
private def p83 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p84 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p85 : Price := ⟨(63613805842,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2376 k⟩
private def p86 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p87 : Price := ⟨(217548082,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet590 k⟩
private def p88 : Price := ⟨(30782129554,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry613 k⟩
private def p89 : Price := ⟨(22023793234,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry518 k⟩
private def p90 : Price := ⟨(68956816402,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry63 k⟩
private def p91 : Price := ⟨(2382301025074,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet235 k⟩
private def p92 : Price := ⟨(4856202187570,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet229 k⟩
private def p93 : Price := ⟨(7330103350066,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet130 k⟩
private def p94 : Price := ⟨(3496117906,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry236 k⟩
private def p95 : Price := ⟨(5308057234,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry237 k⟩
private def p96 : Price := ⟨(182051325586,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry498 k⟩
private def p97 : Price := ⟨(124069267090,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry27 k⟩
private def p98 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p99 : Price := ⟨(2257630930,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry31 k⟩
private def p100 : Price := ⟨(3295407826,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1609 k⟩
private def p101 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p102 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p103 : Price := ⟨(9324701074,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry203 k⟩
private def p104 : Price := ⟨(5912037010,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry32 k⟩
private def p105 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p106 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p107 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p108 : Price := ⟨(455154241330,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet312 k⟩
private def p109 : Price := ⟨(300535418674,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet311 k⟩
private def p110 : Price := ⟨(145916596018,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet310 k⟩
private def p111 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p112 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p113 : Price := ⟨(4175917714,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry141 k⟩
private def p114 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p115 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p116 : Price := ⟨(2516196754,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry443 k⟩
private def p117 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p118 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p119 : Price := ⟨(671680991026,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet802 k⟩
private def p120 : Price := ⟨(5619483316018,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet800 k⟩
private def p121 : Price := ⟨(3145582153522,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet801 k⟩
private def p122 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p123 : Price := ⟨(85268089234,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 k⟩
private def p124 : Price := ⟨(747782442802,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet620 k⟩
private def p125 : Price := ⟨(1366257733426,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet351 k⟩
private def p126 : Price := ⟨(129307152178,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet352 k⟩
private def p127 : Price := ⟨(67756061458,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1680 k⟩
private def p128 : Price := ⟨(187024969522,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet639 k⟩
private def p129 : Price := ⟨(32406146866,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet641 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129]
private def entries : Array Entry := #[
  ⟨1520,531441,0,55330658445358145167319,19342813113834066795298816,false,106⟩,
  ⟨178667,1594323,1,17757347921164644106968855322,158456325028528675187087900672,true,122⟩,
  ⟨710108,1594323,2,16826658947628546357789,37778931862957161709568,false,102⟩,
  ⟨1241549,4782969,3,10041902501642558666858786,38685626227668133590597632,false,114⟩,
  ⟨2835872,4782969,4,358392363190603174954026,604462909807314587353088,false,105⟩,
  ⟨4430195,4782969,5,139969999948260342684598,151115727451828646838272,false,110⟩,
  ⟨355814,531441,6,6630676173312718169787668944,9903520314283042199192993792,true,123⟩,
  ⟨60569,531441,7,34445814305281753648966,302231454903657293676544,false,108⟩,
  ⟨237716,531441,1,17304272973632108997266627,38685626227668133590597632,true,110⟩,
  ⟨414863,1594323,3,78644483635906649811106,302231454903657293676544,false,107⟩,
  ⟨946304,1594323,8,179388301937125747703288,302231454903657293676544,false,107⟩,
  ⟨1477745,1594323,9,280132120238344845595469,302231454903657293676544,false,107⟩,
  ⟨119618,177147,10,816325044868257435356310,1208925819614629174706176,true,105⟩,
  ⟨21203,59049,2,434098768580390348225335,1208925819614629174706176,false,107⟩,
  ⟨40886,177147,11,34878085074386114158082,151115727451828646838272,false,112⟩,
  ⟨99935,531441,4,3637333086933148292444888,19342813113834066795298816,false,110⟩,
  ⟨277082,1594323,12,52525715928183179987210,302231454903657293676544,true,112⟩,
  ⟨808523,1594323,13,313896006101815865096994142,618970019642690137449562112,false,116⟩,
  ⟨1339964,4782969,14,5418951520653256016460234,19342813113834066795298816,false,113⟩,
  ⟨2934287,4782969,15,11866555891931278281559838,19342813113834066795298816,false,106⟩,
  ⟨4528610,4782969,16,17884922132040332565097,18889465931478580854784,false,115⟩,
  ⟨454229,531441,17,1033283864343074551415251,1208925819614629174706176,false,114⟩,
  ⟨158984,177147,18,8476368960975325753141,9444732965739290427392,true,99⟩,
  ⟨8081,1594323,19,382982838990291868471,75557863725914323419136,false,106⟩,
  ⟨539522,1594323,20,6545647978059536983428212,19342813113834066795298816,false,116⟩,
  ⟨1070963,1594323,21,25986504698675118497055631,38685626227668133590597632,false,117⟩,
  ⟨185228,1594323,22,287647368175896167256977663,2475880078570760549798248448,true,126⟩,
  ⟨716669,1594323,23,265345746922369722649,590295810358705651712,false,97⟩,
  ⟨1248110,1594323,24,28881938565121142076,36893488147419103232,true,96⟩,
  ⟨362375,531441,25,412166861340643396412031,604462909807314587353088,false,99⟩,
  ⟨67130,177147,10,1832499208077913682514262,4835703278458516698824704,true,107⟩,
  ⟨126179,531441,10,9185067469059784663437494,38685626227668133590597632,true,110⟩,
  ⟨303326,531441,26,5390692434476520799227,9444732965739290427392,true,105⟩,
  ⟨480473,531441,27,8538936756389617608358,9444732965739290427392,true,105⟩,
  ⟨27764,59049,22,568423859648682478748051,1208925819614629174706176,true,115⟩,
  ⟨47447,59049,1,7957701696336354265636719587,9903520314283042199192993792,true,118⟩,
  ⟨14642,59049,22,1199094710048392870809759,4835703278458516698824704,true,117⟩,
  ⟨34325,177147,28,7495988807647729165558962,38685626227668133590597632,false,111⟩,
  ⟨93374,177147,29,2548899693775471711969788,4835703278458516698824704,false,114⟩,
  ⟨152423,531441,4,43341674860364346648381,151115727451828646838272,false,103⟩,
  ⟨329570,531441,30,2998834688351164659023131,4835703278458516698824704,false,115⟩,
  ⟨506717,531441,31,18442943124682680901192130,19342813113834066795298816,false,111⟩,
  ⟨54008,177147,1,359936270807894206002,1180591620717411303424,true,95⟩,
  ⟨113057,531441,32,1028733352682880078020474,4835703278458516698824704,true,114⟩,
  ⟨290204,4782969,33,150222759566357938875469886,2475880078570760549798248448,false,130⟩,
  ⟨1884527,4782969,34,1951032238179889577616437332,4951760157141521099596496896,false,123⟩,
  ⟨3478850,4782969,35,1758603006458526990957977,2417851639229258349412352,false,115⟩,
  ⟨821645,1594323,36,38939258978963033037081,75557863725914323419136,false,108⟩,
  ⟨1353086,4782969,36,2868913490256209942516947684473,10141204801825835211973625643008,false,135⟩,
  ⟨2947409,4782969,20,3051423384211338710860104755,4951760157141521099596496896,false,124⟩,
  ⟨4541732,4782969,2,9629716691473433417166031446479,10141204801825835211973625643008,false,130⟩,
  ⟨467351,531441,37,1063133884580472802642546,1208925819614629174706176,true,115⟩,
  ⟨172106,531441,38,391508429239012150028021,1208925819614629174706176,false,121⟩,
  ⟨349253,531441,39,397241851221944270798373,604462909807314587353088,true,109⟩,
  ⟨526400,531441,40,1197458975648764933165454,1208925819614629174706176,false,112⟩,
  ⟨3707,59049,10,607188205852890667980662,9671406556917033397649408,true,108⟩,
  ⟨23390,531441,1,425665599054655755614467,9671406556917033397649408,true,108⟩,
  ⟨200537,4782969,3,395992598165545452274,9444732965739290427392,false,102⟩,
  ⟨1794860,4782969,9,3544236920078642261405,9444732965739290427392,false,102⟩,
  ⟨3389183,4782969,2,219299225337585305863327114,309485009821345068724781056,false,115⟩,
  ⟨731978,4782969,2,11840777192542844698501071,77371252455336267181195264,false,113⟩,
  ⟨2326301,4782969,1,2408396459369915760569567587,4951760157141521099596496896,true,117⟩,
  ⟨3920624,4782969,36,63421612162767022819297913,77371252455336267181195264,false,118⟩,
  ⟨1263419,1594323,41,245250996250962492623606522,309485009821345068724781056,false,114⟩,
  ⟨377684,1594323,42,143193124381930792098210,604462909807314587353088,false,102⟩,
  ⟨909125,1594323,43,344680760984368987882573,604462909807314587353088,false,102⟩,
  ⟨1440566,1594323,44,4266940606146931122397,4722366482869645213696,false,106⟩,
  ⟨82439,177147,1,1125199745700744599848319,2417851639229258349412352,true,106⟩,
  ⟨141488,177147,2,123593618695071832511089502,154742504910672534362390528,false,114⟩,
  ⟨43073,531441,45,12247903779741168286597,151115727451828646838272,false,101⟩,
  ⟨220220,531441,46,62619812930350717232688,151115727451828646838272,false,101⟩,
  ⟨397367,4782969,10,803496690353495226160205,9671406556917033397649408,false,108⟩,
  ⟨1991690,4782969,47,2013649437996253179355004,4835703278458516698824704,false,115⟩,
  ⟨3586013,4782969,48,3625550530815758745629906,4835703278458516698824704,false,117⟩,
  ⟨928808,1594323,49,44017908255464818836175,75557863725914323419136,false,105⟩,
  ⟨1460249,1594323,50,17716188884677015887160447,19342813113834066795298816,false,102⟩,
  ⟨102122,177147,48,2787699855674657721788292,4835703278458516698824704,false,117⟩,
  ⟨161171,531441,51,45829176546814200917324,151115727451828646838272,false,101⟩,
  ⟨338318,531441,52,96201085697423749863415,151115727451828646838272,false,101⟩,
  ⟨515465,531441,53,293145989696066597619011,302231454903657293676544,false,105⟩,
  ⟨10268,59049,31,205296500781155726582,1180591620717411303424,false,97⟩,
  ⟨29951,177147,54,6697767075892208769315924912,39614081257132168796771975168,true,125⟩,
  ⟨89000,1594323,55,16871525089068602132364,302231454903657293676544,false,103⟩,
  ⟨620441,1594323,56,117615343390287700024546,302231454903657293676544,false,103⟩,
  ⟨1151882,1594323,46,3493746587064108766667638,4835703278458516698824704,false,106⟩,
  ⟨266147,531441,57,4843468594189596937256818,9671406556917033397649408,true,115⟩,
  ⟨443294,1594323,36,21008517655803666848452,75557863725914323419136,false,108⟩,
  ⟨974735,1594323,2,46194472231108441321498,75557863725914323419136,false,103⟩,
  ⟨1506176,1594323,58,285521707225652863178178,302231454903657293676544,false,105⟩,
  ⟨148049,1594323,8,7184712365591794263707414,77371252455336267181195264,false,115⟩,
  ⟨679490,1594323,59,257618201958624088469571,604462909807314587353088,false,104⟩,
  ⟨1210931,1594323,60,459105838561062284253933,604462909807314587353088,false,104⟩,
  ⟨325196,531441,61,5918069322735933981440085,9671406556917033397649408,false,118⟩,
  ⟨502343,1594323,29,95227828212239011604058,302231454903657293676544,false,110⟩,
  ⟨1033784,1594323,62,391943293026916218992479,604462909807314587353088,false,104⟩,
  ⟨1565225,1594323,63,4747447437034835318214779,4835703278458516698824704,false,118⟩,
  ⟨49634,177147,64,1323143441679239905152,4722366482869645213696,false,105⟩,
  ⟨108683,177147,36,11589062410543153238873,18889465931478580854784,false,106⟩,
  ⟨167732,177147,2,17885551054369346857135,18889465931478580854784,false,101⟩,
  ⟨16829,19683,13,64602882725286673976881,75557863725914323419136,false,103⟩,
  ⟨5894,59049,1,3954231085882039020374007075,39614081257132168796771975168,true,120⟩,
  ⟨25577,59049,35,4189190634340680815258221,9671406556917033397649408,false,117⟩,
  ⟨45260,59049,65,463312051248730746737985,604462909807314587353088,true,107⟩,
  ⟨12455,177147,66,20751843030273505929,295147905179352825856,false,99⟩,
  ⟨71504,531441,67,39711492696685927071,295147905179352825856,false,98⟩,
  ⟨248651,531441,68,565633547290501948854008,1208925819614629174706176,false,116⟩,
  ⟨425798,531441,69,236476762816254477642,295147905179352825856,false,98⟩,
  ⟨130553,531441,70,296983365153917687808197,1208925819614629174706176,false,114⟩,
  ⟨307700,531441,36,699958638358794079376926,1208925819614629174706176,false,112⟩,
  ⟨484847,531441,4,34466684736364702217051,37778931862957161709568,false,101⟩,
  ⟨32138,177147,71,219324640120292410810051,1208925819614629174706176,true,113⟩,
  ⟨91187,177147,72,9956798613202700838060595,19342813113834066795298816,false,118⟩,
  ⟨150236,1594323,73,444997910820332115428,4722366482869645213696,false,98⟩,
  ⟨681677,1594323,29,529300212095878567033263562,1237940039285380274899124224,false,122⟩,
  ⟨1213118,1594323,74,3593242232733428924559,4722366482869645213696,false,98⟩,
  ⟨327383,4782969,14,169468283725344189148250072,2475880078570760549798248448,false,120⟩,
  ⟨1921706,4782969,75,60715432327205263615783,151115727451828646838272,false,103⟩,
  ⟨3516029,4782969,32,910027501386258944506865172,1237940039285380274899124224,true,122⟩,
  ⟨858824,1594323,76,2543827458762396654849,4722366482869645213696,false,98⟩,
  ⟨1390265,1594323,77,16471798478875780237657,18889465931478580854784,false,108⟩,
  ⟨504530,1594323,34,382569647306589282595540,1208925819614629174706176,false,111⟩,
  ⟨1035971,1594323,78,49096557531966604635266,75557863725914323419136,true,104⟩,
  ⟨1567412,1594323,79,74282512107271379108311,75557863725914323419136,true,104⟩,
  ⟨51821,1594323,61,39294414576509393481434,1208925819614629174706176,false,115⟩,
  ⟨583262,4782969,80,150961386762713014630456775,1237940039285380274899124224,false,122⟩,
  ⟨2177585,4782969,9,563608066524506439596831565,1237940039285380274899124224,false,119⟩,
  ⟨3771908,4782969,34,3905018985145199458252823626,4951760157141521099596496896,false,123⟩,
  ⟨1114703,1594323,81,52827810061641386038680,75557863725914323419136,false,107⟩,
  ⟨228968,1594323,82,43404876411200381001087,302231454903657293676544,false,111⟩,
  ⟨760409,1594323,10,4612758230797423324584589,9671406556917033397649408,true,108⟩,
  ⟨1291850,1594323,41,8024637866430908884105626726,9903520314283042199192993792,false,119⟩,
  ⟨406115,531441,83,14781340642228495417308385,19342813113834066795298816,false,119⟩,
  ⟨110870,1594323,29,336277779730427081289642,4835703278458516698824704,false,114⟩,
  ⟨642311,4782969,28,41561149281065229814710260,309485009821345068724781056,false,114⟩,
  ⟨2236634,4782969,54,72361409610756793028151680,154742504910672534362390528,true,117⟩,
  ⟨3830957,4782969,84,495768978323923884595795077,618970019642690137449562112,false,121⟩,
  ⟨1173752,1594323,85,217290036948818250356,295147905179352825856,false,102⟩,
  ⟨288017,1594323,86,27954500608115059308200899,154742504910672534362390528,false,114⟩,
  ⟨819458,1594323,87,303403227151257466999,590295810358705651712,true,98⟩,
  ⟨1350899,1594323,88,64021567650665730248923,75557863725914323419136,false,109⟩,
  ⟨465164,531441,61,1058158881207573094104660,1208925819614629174706176,false,115⟩,
  ⟨169919,531441,9,6039584779158006898283,18889465931478580854784,false,103⟩,
  ⟨347066,531441,3,12336073422984200516544,18889465931478580854784,false,103⟩,
  ⟨524213,531441,8,18632562066810394134806,18889465931478580854784,false,103⟩,
  ⟨19016,59049,31,97330934556073242846091,302231454903657293676544,false,105⟩,
  ⟨38699,531441,2,1408531575874078867470814,19342813113834066795298816,false,111⟩,
  ⟨215846,531441,89,1918001940222680940569,4722366482869645213696,false,105⟩,
  ⟨392993,531441,90,55873985618867669522153,75557863725914323419136,false,109⟩,
  ⟨97748,531441,22,3643118625757955026778772883,19807040628566084398385987584,true,129⟩,
  ⟨274895,531441,6,20490931003893299652481691920,39614081257132168796771975168,true,125⟩,
  ⟨452042,531441,70,1028308860970174842877347,1208925819614629174706176,false,114⟩,
  ⟨156797,531441,91,5442556848582675022,18446744073709551616,false,102⟩,
  ⟨333944,531441,92,11591471539819192227,18446744073709551616,false,102⟩,
  ⟨511091,531441,93,17740386231055709432,18446744073709551616,false,102⟩,
  ⟨58382,59049,29,1223960867465262852630311380,1237940039285380274899124224,false,122⟩,
  ⟨1295,59049,94,3236939791379051451,147573952589676412928,false,93⟩,
  ⟨20978,59049,29,214746141987926790530314,604462909807314587353088,false,111⟩,
  ⟨40661,59049,95,101619574851163326736,147573952589676412928,false,93⟩,
  ⟨7856,59049,22,20587789035426472961895631,154742504910672534362390528,true,122⟩,
  ⟨27539,177147,96,1468274414177462790581,9444732965739290427392,false,104⟩,
  ⟨86588,177147,97,4616518736090559599712,9444732965739290427392,false,104⟩,
  ⟨145637,4782969,2,4711773257123403948240277,154742504910672534362390528,true,114⟩,
  ⟨1739960,4782969,2,3689192372787451138476426002846,10141204801825835211973625643008,false,130⟩,
  ⟨3334283,4782969,29,215746886395143520379668106,309485009821345068724781056,false,120⟩,
  ⟨677078,4782969,2,700972317243673492965522398,4951760157141521099596496896,false,119⟩,
  ⟨2271401,4782969,37,143527773211111278859315,302231454903657293676544,true,113⟩,
  ⟨3865724,4782969,20,125067054854313152896766385,154742504910672534362390528,false,119⟩,
  ⟨1208519,1594323,10,3665530928494330252697341,4835703278458516698824704,false,107⟩,
  ⟨322784,1594323,2,1002525805699571345652908350,4951760157141521099596496896,false,119⟩,
  ⟨854225,1594323,72,2590930199947993208514027,4835703278458516698824704,false,116⟩,
  ⟨1385666,1594323,98,2101415646383749387394487,2417851639229258349412352,false,105⟩,
  ⟨499931,531441,1,9097976828409936985984794,9671406556917033397649408,true,108⟩,
  ⟨47222,59049,2,3867170592996088412609094,4835703278458516698824704,true,109⟩,
  ⟨14417,177147,99,12010383825991269960,147573952589676412928,false,100⟩,
  ⟨73466,531441,57,167121445835798958360433,1208925819614629174706176,true,112⟩,
  ⟨250613,1594323,100,47508059920056279160763,302231454903657293676544,false,109⟩,
  ⟨782054,1594323,10,4857917545554751555270889430,9903520314283042199192993792,true,118⟩,
  ⟨1313495,1594323,101,497991393044988949890249,604462909807314587353088,false,113⟩,
  ⟨427760,4782969,22,110713968895493887032648065,1237940039285380274899124224,true,125⟩,
  ⟨2022083,4782969,48,2044377533817528562496180,4835703278458516698824704,false,117⟩,
  ⟨3616406,4782969,102,468003664209540368482698762,618970019642690137449562112,false,116⟩,
  ⟨959201,1594323,103,363666301976696819367342,604462909807314587353088,false,107⟩,
  ⟨1490642,4782969,77,753538584772180020202274,2417851639229258349412352,false,115⟩,
  ⟨3084965,4782969,31,49903652197821849706871216,77371252455336267181195264,false,113⟩,
  ⟨4679288,4782969,28,2422210229853886040552610750,2475880078570760549798248448,false,117⟩,
  ⟨132515,177147,104,110393018885775545245,147573952589676412928,false,93⟩,
  ⟨34100,59049,86,44681117831196021894809783,77371252455336267181195264,false,113⟩,
  ⟨53783,59049,105,2202235478634628467350241,2417851639229258349412352,false,113⟩,
  ⟨3482,177147,41,23764013709024855444150,1208925819614629174706176,false,106⟩,
  ⟨62531,531441,106,35561607242825103917739,302231454903657293676544,false,106⟩,
  ⟨239678,531441,14,136305425544044201809931,302231454903657293676544,false,107⟩,
  ⟨416825,1594323,20,632131316920702132538970,2417851639229258349412352,false,113⟩,
  ⟨948266,1594323,107,179760232916306864459552,302231454903657293676544,false,112⟩,
  ⟨1479707,1594323,14,2244032409740207698813848,2417851639229258349412352,false,110⟩,
  ⟨121580,531441,108,540178750077329191784,2361183241434822606848,false,105⟩,
  ⟨298727,531441,109,1327239830555603394067,2361183241434822606848,false,105⟩,
  ⟨475874,531441,110,2114300911033877596350,2361183241434822606848,false,105⟩,
  ⟨23165,531441,80,210785473036422647956126,4835703278458516698824704,false,114⟩,
  ⟨200312,1594323,1,155535920286372540947726147,1237940039285380274899124224,true,115⟩,
  ⟨731753,1594323,86,277432910179768538043994,604462909807314587353088,false,106⟩,
  ⟨1263194,1594323,111,14966267086943960432136,18889465931478580854784,false,109⟩,
  ⟨377459,531441,14,13416358041700913205101,18889465931478580854784,false,103⟩,
  ⟨82214,531441,14,2992343349238364680190850,19342813113834066795298816,false,113⟩,
  ⟨259361,531441,22,9218698945816784126260,18889465931478580854784,true,109⟩,
  ⟨436508,531441,33,7943776045897204605195125,9671406556917033397649408,false,122⟩,
  ⟨141263,1594323,36,1754980627227661233001150452,19807040628566084398385987584,false,126⟩,
  ⟨672704,1594323,112,16322905280110070375904646,38685626227668133590597632,false,107⟩,
  ⟨1204145,4782969,1,38957485363554819874805075,154742504910672534362390528,true,112⟩,
  ⟨2798468,4782969,113,176832656901912105460160,302231454903657293676544,false,110⟩,
  ⟨4392791,4782969,34,1136953242432025408931190556,1237940039285380274899124224,false,121⟩,
  ⟨318410,531441,4,5794574588804530516828832,9671406556917033397649408,true,109⟩,
  ⟨495557,531441,114,281824274201360676543082,302231454903657293676544,false,113⟩,
  ⟨42848,531441,2,1559542377843248621280576,19342813113834066795298816,false,111⟩,
  ⟨219995,531441,13,8007146749121270886380126,19342813113834066795298816,false,111⟩,
  ⟨397142,1594323,48,4705322630338311572747,18889465931478580854784,false,109⟩,
  ⟨928583,4782969,115,3667270424721501730336,18889465931478580854784,false,108⟩,
  ⟨2522906,4782969,2,637680580387052502310242,1208925819614629174706176,false,107⟩,
  ⟨4117229,4782969,22,2131263188156270374664108969,2475880078570760549798248448,true,126⟩,
  ⟨1460024,1594323,47,17298299917990698809269,18889465931478580854784,false,107⟩,
  ⟨101897,177147,116,42443204898100922122,73786976294838206464,true,85⟩,
  ⟨160946,1594323,31,488162107669049733167803,4835703278458516698824704,false,109⟩,
  ⟨692387,4782969,14,700021066829518433147566,4835703278458516698824704,false,111⟩,
  ⟨2286710,4782969,101,36990754554384383990759513,77371252455336267181195264,false,120⟩,
  ⟨3881033,4782969,20,62781172039496473051157937,77371252455336267181195264,false,118⟩,
  ⟨1223828,1594323,10,7602102872694908652989657046,9903520314283042199192993792,true,118⟩,
  ⟨338093,531441,117,769096853956663691444578,1208925819614629174706176,false,109⟩,
  ⟨515240,531441,2,18753154034584641328212852,19342813113834066795298816,false,111⟩,
  ⟨10043,1594323,31,121847189449106190729333,19342813113834066795298816,true,111⟩,
  ⟨541484,1594323,13,26277806242908513823315727,77371252455336267181195264,false,113⟩,
  ⟨1072925,1594323,2,208272894912082411534856706,309485009821345068724781056,false,115⟩,
  ⟨187190,1594323,118,18168389172334242232767122,154742504910672534362390528,false,116⟩,
  ⟨718631,4782969,22,92998965523411227138085247,618970019642690137449562112,true,124⟩,
  ⟨2312954,4782969,2,299322305404307939621272030,618970019642690137449562112,false,116⟩,
  ⟨3907277,4782969,47,126411411321301163026115006,154742504910672534362390528,false,120⟩,
  ⟨1250072,1594323,114,121330059112782598474360807,154742504910672534362390528,false,122⟩,
  ⟨364337,531441,36,13260750310903363102387209,19342813113834066795298816,false,116⟩,
  ⟨69092,531441,31,1257371512719996330277258,9671406556917033397649408,true,110⟩,
  ⟨246239,1594323,119,364678849150309852118,2361183241434822606848,false,109⟩,
  ⟨777680,1594323,120,1151739929628584054400,2361183241434822606848,false,109⟩,
  ⟨1309121,1594323,121,1938801010106858256683,2361183241434822606848,false,109⟩,
  ⟨423386,531441,122,1881097627929203758636,2361183241434822606848,false,106⟩,
  ⟨128141,177147,123,6831949925584961057988,9444732965739290427392,false,106⟩,
  ⟨29726,531441,3,540971027022438300821784,9671406556917033397649408,false,112⟩,
  ⟨206873,531441,4,58824581447835147396430,151115727451828646838272,false,103⟩,
  ⟨384020,531441,32,873571924787557570740174,1208925819614629174706176,true,112⟩,
  ⟨88775,177147,1,37864963021143172148547,75557863725914323419136,false,101⟩,
  ⟨147824,1594323,124,27365849651236087943,295147905179352825856,false,104⟩,
  ⟨679265,1594323,125,125748484711020363228,295147905179352825856,false,104⟩,
  ⟨1210706,1594323,126,224131119770804638514,295147905179352825856,false,104⟩,
  ⟨324971,531441,17,739246833719265440217265,1208925819614629174706176,false,114⟩,
  ⟨502118,531441,127,278862819073276814400,295147905179352825856,false,101⟩,
  ⟨49409,59049,22,1011567678605119479993235,1208925819614629174706176,true,115⟩,
  ⟨16604,19683,14,509913334895488241068034,604462909807314587353088,false,108⟩,
  ⟨5669,19683,5,1328282220647872274,4611686018427387904,false,95⟩,
  ⟨12230,19683,128,2865510893457001575,4611686018427387904,false,95⟩,
  ⟨18791,19683,129,4402739566266130877,4611686018427387904,false,95⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1520_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.leaf 0) (.split (.leaf 1) (.leaf 2) (.split (.leaf 3) (.leaf 4) (.leaf 5))) (.leaf 6)) (.split (.leaf 7) (.leaf 8) (.split (.leaf 9) (.leaf 10) (.leaf 11))) (.leaf 12)) (.leaf 13) (.split (.leaf 14) (.split (.leaf 15) (.split (.leaf 16) (.leaf 17) (.split (.leaf 18) (.leaf 19) (.leaf 20))) (.leaf 21)) (.leaf 22))) (.split (.split (.split (.split (.leaf 23) (.leaf 24) (.leaf 25)) (.split (.leaf 26) (.leaf 27) (.leaf 28)) (.leaf 29)) (.leaf 30) (.split (.leaf 31) (.leaf 32) (.leaf 33))) (.leaf 34) (.leaf 35)) (.split (.leaf 36) (.split (.leaf 37) (.leaf 38) (.split (.leaf 39) (.leaf 40) (.leaf 41))) (.split (.leaf 42) (.split (.leaf 43) (.split (.split (.leaf 44) (.leaf 45) (.leaf 46)) (.leaf 47) (.split (.leaf 48) (.leaf 49) (.leaf 50))) (.leaf 51)) (.split (.leaf 52) (.leaf 53) (.leaf 54))))) (.split (.split (.leaf 55) (.split (.split (.leaf 56) (.split (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.leaf 63)) (.split (.leaf 64) (.leaf 65) (.leaf 66))) (.leaf 67) (.leaf 68)) (.split (.split (.leaf 69) (.leaf 70) (.split (.split (.leaf 71) (.leaf 72) (.leaf 73)) (.leaf 74) (.leaf 75))) (.leaf 76) (.split (.leaf 77) (.leaf 78) (.leaf 79)))) (.split (.leaf 80) (.split (.leaf 81) (.split (.split (.leaf 82) (.leaf 83) (.leaf 84)) (.leaf 85) (.split (.leaf 86) (.leaf 87) (.leaf 88))) (.split (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.leaf 92) (.split (.leaf 93) (.leaf 94) (.leaf 95)))) (.split (.leaf 96) (.leaf 97) (.leaf 98))) (.leaf 99)) (.split (.split (.leaf 100) (.leaf 101) (.leaf 102)) (.split (.split (.leaf 103) (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.split (.leaf 107) (.leaf 108) (.leaf 109))) (.split (.leaf 110) (.leaf 111) (.split (.split (.leaf 112) (.leaf 113) (.leaf 114)) (.split (.split (.leaf 115) (.leaf 116) (.leaf 117)) (.leaf 118) (.leaf 119)) (.split (.leaf 120) (.leaf 121) (.leaf 122)))) (.split (.split (.split (.leaf 123) (.split (.leaf 124) (.leaf 125) (.leaf 126)) (.leaf 127)) (.split (.leaf 128) (.leaf 129) (.leaf 130)) (.leaf 131)) (.split (.split (.leaf 132) (.split (.leaf 133) (.leaf 134) (.leaf 135)) (.leaf 136)) (.split (.leaf 137) (.leaf 138) (.leaf 139)) (.leaf 140)) (.split (.leaf 141) (.leaf 142) (.leaf 143)))) (.split (.leaf 144) (.split (.split (.leaf 145) (.leaf 146) (.leaf 147)) (.split (.leaf 148) (.leaf 149) (.leaf 150)) (.split (.leaf 151) (.leaf 152) (.leaf 153))) (.leaf 154))))
theorem sector1520_2187 : Span 1520 2187 := section_paid cover1520_2187 paths (by decide +kernel)
private def cover1295_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 155) (.leaf 156) (.leaf 157)) (.split (.leaf 158) (.split (.leaf 159) (.leaf 160) (.split (.split (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.split (.leaf 164) (.leaf 165) (.leaf 166)) (.leaf 167)) (.split (.leaf 168) (.leaf 169) (.leaf 170)) (.leaf 171))) (.leaf 172)) (.split (.split (.leaf 173) (.split (.leaf 174) (.split (.leaf 175) (.leaf 176) (.leaf 177)) (.split (.split (.leaf 178) (.leaf 179) (.leaf 180)) (.leaf 181) (.split (.leaf 182) (.leaf 183) (.leaf 184)))) (.leaf 185)) (.leaf 186) (.leaf 187))) (.split (.split (.split (.leaf 188) (.split (.leaf 189) (.leaf 190) (.split (.leaf 191) (.leaf 192) (.leaf 193))) (.split (.leaf 194) (.leaf 195) (.leaf 196))) (.split (.split (.leaf 197) (.split (.leaf 198) (.leaf 199) (.leaf 200)) (.leaf 201)) (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.split (.split (.leaf 205) (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209))) (.leaf 210) (.leaf 211))) (.split (.split (.leaf 212) (.leaf 213) (.split (.leaf 214) (.split (.leaf 215) (.leaf 216) (.leaf 217)) (.leaf 218))) (.leaf 219) (.split (.split (.leaf 220) (.split (.leaf 221) (.leaf 222) (.leaf 223)) (.leaf 224)) (.leaf 225) (.leaf 226)))) (.split (.split (.split (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.split (.leaf 230) (.split (.leaf 231) (.leaf 232) (.leaf 233)) (.leaf 234)) (.leaf 235)) (.split (.leaf 236) (.split (.leaf 237) (.leaf 238) (.leaf 239)) (.leaf 240)) (.leaf 241)) (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.split (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.leaf 249) (.leaf 250))) (.leaf 251)) (.leaf 252)) (.split (.leaf 253) (.leaf 254) (.leaf 255)))
theorem sector1295_2187 : Span 1295 2187 := section_paid cover1295_2187 paths (by decide +kernel)
#print axioms sector1520_2187
end CollatzConjecture.Row314Shared32DirectPage0727
