import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13CarryCompact11
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C43
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C50
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C68
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C72
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C78
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C82
import Collatz.Community.Ledger.Row314Common34C88
import Collatz.Community.Ledger.Row314Common34C89
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F23
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Exact30ComplementWallet015
import Collatz.Community.Ledger.Row314Exact30ComplementWallet181
import Collatz.Community.Ledger.Row314Exact30PositiveWallet018
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor024

namespace CollatzConjecture.Row314Shared32DirectPage0254
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p1 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p2 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p3 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p4 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p5 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p6 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p7 : Price := ⟨(658769554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry52 k⟩
private def p8 : Price := ⟨(11433045394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry96 k⟩
private def p9 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p10 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p11 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p12 : Price := ⟨(1974445986610,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet506 k⟩
private def p13 : Price := ⟨(27455077522,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry259 k⟩
private def p14 : Price := ⟨(3411438994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry244 k⟩
private def p15 : Price := ⟨(25375900690,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry102 k⟩
private def p16 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p17 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p18 : Price := ⟨(37139350546,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1085 k⟩
private def p19 : Price := ⟨(24569605522,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry566 k⟩
private def p20 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p21 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p22 : Price := ⟨(22938265234,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry750 k⟩
private def p23 : Price := ⟨(6365908882,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2628 k⟩
private def p24 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p25 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p26 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p27 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p28 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p29 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p30 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p31 : Price := ⟨(461729170,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry977 k⟩
private def p32 : Price := ⟨(15686273746,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry546 k⟩
private def p33 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p34 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p35 : Price := ⟨(9926902162,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry418 k⟩
private def p36 : Price := ⟨(104015127250,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry31 k⟩
private def p37 : Price := ⟨(43749769618,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1652 k⟩
private def p38 : Price := ⟨(14758740370,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry912 k⟩
private def p39 : Price := ⟨(5095063954,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2429 k⟩
private def p40 : Price := ⟨(19590578578,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2430 k⟩
private def p41 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p42 : Price := ⟨(624612754,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry102 k⟩
private def p43 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p44 : Price := ⟨(5872778290,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet527 k⟩
private def p45 : Price := ⟨(13626325942066,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4347 k⟩
private def p46 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p47 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p48 : Price := ⟨(133933176658,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2178 k⟩
private def p49 : Price := ⟨(70373609362,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry557 k⟩
private def p50 : Price := ⟨(494380306,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry84 k⟩
private def p51 : Price := ⟨(832594387762,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet592 k⟩
private def p52 : Price := ⟨(4833101458,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2832 k⟩
private def p53 : Price := ⟨(71126626834,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2862 k⟩
private def p54 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p55 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p56 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p57 : Price := ⟨(268571787058,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet117 k⟩
private def p58 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p59 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p60 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p61 : Price := ⟨(654015538,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet242 k⟩
private def p62 : Price := ⟨(36541304722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 k⟩
private def p63 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p64 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p65 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p66 : Price := ⟨(8256179602,82556485632),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry752 k⟩
private def p67 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p68 : Price := ⟨(58497520402,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2445 k⟩
private def p69 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p70 : Price := ⟨(118508436370,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry772 k⟩
private def p71 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p72 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p73 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p74 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p75 : Price := ⟨(94681055026,1043677052928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet342 k⟩
private def p76 : Price := ⟨(8565434002,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry685 k⟩
private def p77 : Price := ⟨(182051325586,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry498 k⟩
private def p78 : Price := ⟨(27198932626,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2497 k⟩
private def p79 : Price := ⟨(85180991122,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2444 k⟩
private def p80 : Price := ⟨(6391318834,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet392 k⟩
private def p81 : Price := ⟨(50275357544242,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet533 k⟩
private def p82 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p83 : Price := ⟨(3240576658,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry280 k⟩
private def p84 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p85 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p86 : Price := ⟨(6778482706,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry576 k⟩
private def p87 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p88 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p89 : Price := ⟨(28904738194,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry655 k⟩
private def p90 : Price := ⟨(3554025490,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1380 k⟩
private def p91 : Price := ⟨(7630961554,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1774 k⟩
private def p92 : Price := ⟨(3621176791858,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet364 k⟩
private def p93 : Price := ⟨(1147275629362,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet363 k⟩
private def p94 : Price := ⟨(6095077954354,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet362 k⟩
private def p95 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p96 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p97 : Price := ⟨(42692626,75497472),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry489 k⟩
private def p98 : Price := ⟨(1016603460658,2087354105856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet166 k⟩
private def p99 : Price := ⟨(835500053421874,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray377 k⟩
private def p100 : Price := ⟨(55751129468722,89060441849856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def p101 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p102 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p103 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p104 : Price := ⟨(55737767314,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1113 k⟩
private def p105 : Price := ⟨(193818055474,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet132 k⟩
private def p106 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p107 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p108 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p109 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p110 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p111 : Price := ⟨(32813617042,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1981 k⟩
private def p112 : Price := ⟨(53124024162212146,162129586585337856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray437 k⟩
private def p113 : Price := ⟨(29256033682,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry421 k⟩
private def p114 : Price := ⟨(1265698450,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry114 k⟩
private def p115 : Price := ⟨(2171668114,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry200 k⟩
private def p116 : Price := ⟨(2473658002,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry110 k⟩
private def p117 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p118 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p119 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p120 : Price := ⟨(661718674,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry12 k⟩
private def p121 : Price := ⟨(20770440850,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1624 k⟩
private def p122 : Price := ⟨(99227799442,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry711 k⟩
private def p123 : Price := ⟨(13522683538,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2869 k⟩
private def p124 : Price := ⟨(8690845330,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2244 k⟩
private def p125 : Price := ⟨(1443088018,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2305 k⟩
private def p126 : Price := ⟨(437068594,1019215872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet410 k⟩
private def p127 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p128 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p129 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p130 : Price := ⟨(118234074898,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1029 k⟩
private def p131 : Price := ⟨(4989020050,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry316 k⟩
private def p132 : Price := ⟨(195543486226,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1416 k⟩
private def p133 : Price := ⟨(1430746612786,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet818 k⟩
private def p134 : Price := ⟨(17597563282,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry258 k⟩
private def p135 : Price := ⟨(220604050,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry122 k⟩
private def p136 : Price := ⟨(230398267186,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet594 k⟩
private def p137 : Price := ⟨(385017089842,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet740 k⟩
private def p138 : Price := ⟨(75779444530,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet593 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138]
private def entries : Array Entry := #[
  ⟨516,177147,0,901831458715771643968854,309485009821345068724781056,true,113⟩,
  ⟨59565,4782969,1,1927101877762298664547442,154742504910672534362390528,false,114⟩,
  ⟨1653888,4782969,2,107015873695972953570688339,309485009821345068724781056,false,120⟩,
  ⟨3248211,4782969,3,13136096477276331863267635,19342813113834066795298816,false,111⟩,
  ⟨591006,1594323,4,57362140603511074114439039,154742504910672534362390528,true,122⟩,
  ⟨1122447,4782969,3,594973903933359457540702657955,2535301200456458802993406410752,false,128⟩,
  ⟨2716770,4782969,5,43947580080734631099604401,77371252455336267181195264,false,115⟩,
  ⟨4311093,4782969,4,34868998782923360080001299,38685626227668133590597632,true,120⟩,
  ⟨236712,531441,6,34462375935042433050861579,77371252455336267181195264,false,104⟩,
  ⟨413859,531441,7,117681237148739300998554,151115727451828646838272,true,100⟩,
  ⟨118614,177147,8,12648020711646269783151,18889465931478580854784,false,105⟩,
  ⟨20199,177147,9,8822263693049639264457194,77371252455336267181195264,false,104⟩,
  ⟨79248,177147,10,34612681178161728324855615,77371252455336267181195264,false,104⟩,
  ⟨138297,531441,11,1258397888818204528859483,4835703278458516698824704,false,117⟩,
  ⟨315444,531441,12,179393686352356880945896,302231454903657293676544,false,116⟩,
  ⟨492591,531441,13,140068752326787989419039,151115727451828646838272,false,109⟩,
  ⟨39882,177147,14,34021620159024093003757,151115727451828646838272,false,107⟩,
  ⟨98931,177147,1,5401185875816553084790346,9671406556917033397649408,false,110⟩,
  ⟨157980,177147,15,67382719230121595447967,75557863725914323419136,false,107⟩,
  ⟨7077,177147,16,188663318326976014942,4722366482869645213696,false,105⟩,
  ⟨66126,177147,17,1762785479283524419507,4722366482869645213696,false,98⟩,
  ⟨125175,177147,18,53390522243841165185165,75557863725914323419136,false,108⟩,
  ⟨26760,59049,1,273934350839996985521994,604462909807314587353088,false,106⟩,
  ⟨46443,177147,1,20284671464210567735746420,77371252455336267181195264,false,113⟩,
  ⟨105492,177147,19,703050063313639172304,1180591620717411303424,false,103⟩,
  ⟨164541,177147,20,4386322414211105093783,4722366482869645213696,false,104⟩,
  ⟨13638,4782969,21,3447142216585305061709,1208925819614629174706176,false,106⟩,
  ⟨1607961,14348907,22,135474138473820565543478,1208925819614629174706176,false,109⟩,
  ⟨6390930,14348907,23,269224705839348478556102,604462909807314587353088,false,113⟩,
  ⟨11173899,14348907,24,3765698739534293394723717,4835703278458516698824704,true,115⟩,
  ⟨3202284,4782969,25,3237590754505352352796646,4835703278458516698824704,false,114⟩,
  ⟨545079,4782969,26,269086393134526241376,2361183241434822606848,true,101⟩,
  ⟨2139402,4782969,27,17303920207672122468907023,38685626227668133590597632,false,114⟩,
  ⟨3733725,4782969,6,943722779694630218722069,1208925819614629174706176,false,98⟩,
  ⟨1076520,1594323,1,13060671568952139173161330,19342813113834066795298816,false,111⟩,
  ⟨190785,531441,28,54249944144268017140504,151115727451828646838272,false,101⟩,
  ⟨367932,531441,29,104621853294877566086595,151115727451828646838272,false,101⟩,
  ⟨72687,531441,30,10334335688597492254893,75557863725914323419136,false,108⟩,
  ⟨249834,531441,31,1136649288444872535294044,2417851639229258349412352,true,98⟩,
  ⟨426981,531441,32,15176561209801760300246,18889465931478580854784,false,106⟩,
  ⟨131736,531441,2,2397395696686816052809354,9671406556917033397649408,false,115⟩,
  ⟨308883,531441,33,87831216911341049771231,151115727451828646838272,false,101⟩,
  ⟨486030,531441,34,138203126061950598717322,151115727451828646838272,false,101⟩,
  ⟨33321,177147,35,3553092670563990112329,18889465931478580854784,false,103⟩,
  ⟨92370,531441,36,3283193771463394576863,18889465931478580854784,false,108⟩,
  ⟨269517,531441,37,9579682415289588195124,18889465931478580854784,false,103⟩,
  ⟨446664,531441,38,15876171059115781813386,18889465931478580854784,false,103⟩,
  ⟨151419,531441,39,5382023319405459116284,18889465931478580854784,false,103⟩,
  ⟨328566,531441,40,11678511963231652734545,18889465931478580854784,false,103⟩,
  ⟨505713,1594323,5,46809897414213141543,147573952589676412928,false,96⟩,
  ⟨1037154,1594323,0,1536019439105684466982,2361183241434822606848,true,96⟩,
  ⟨1568595,1594323,41,145192532473997416829,147573952589676412928,false,96⟩,
  ⟨53004,177147,42,5651922218506054651750,18889465931478580854784,false,103⟩,
  ⟨112053,531441,43,7965607241554832180005,37778931862957161709568,false,108⟩,
  ⟨289200,531441,26,21051990557908192682527024,38685626227668133590597632,true,115⟩,
  ⟨466347,531441,44,4143945227107450831631,4722366482869645213696,true,102⟩,
  ⟨171102,1594323,45,3959396594218411868,36893488147419103232,false,107⟩,
  ⟨702543,1594323,4,1091003967087053438286046111,2475880078570760549798248448,true,126⟩,
  ⟨1233984,4782969,4,19961430485527503002278559,77371252455336267181195264,true,121⟩,
  ⟨2828307,4782969,1,91503695941279184125355130,154742504910672534362390528,false,114⟩,
  ⟨4422630,4782969,46,143084530911503362246151972,154742504910672534362390528,false,119⟩,
  ⟨348249,4782969,1,2816710385788171206584158,38685626227668133590597632,false,112⟩,
  ⟨1942572,4782969,1,4022251296856119228616542356,9903520314283042199192993792,false,120⟩,
  ⟨3536895,4782969,11,114428511483601041067931504,154742504910672534362390528,false,122⟩,
  ⟨879690,4782969,1,113841812799576310133080219,618970019642690137449562112,false,116⟩,
  ⟨2474013,4782969,47,320165152680473022616266603,618970019642690137449562112,true,114⟩,
  ⟨4068336,4782969,11,1028297837033925263866123,1208925819614629174706176,false,115⟩,
  ⟨1411131,1594323,48,16719017891834278652417,18889465931478580854784,false,108⟩,
  ⟨525396,1594323,49,778108769015494494414,2361183241434822606848,false,105⟩,
  ⟨1056837,1594323,50,100170870367601196588615,151115727451828646838272,false,103⟩,
  ⟨1588278,1594323,0,150542779518210745534702,151115727451828646838272,true,102⟩,
  ⟨2703,177147,51,2251927399207471752,147573952589676412928,false,104⟩,
  ⟨61752,531441,2,35118588538265333347219,302231454903657293676544,false,110⟩,
  ⟨238899,1594323,52,44226043893061338294,295147905179352825856,false,96⟩,
  ⟨770340,1594323,53,73015643623856954152657,151115727451828646838272,false,111⟩,
  ⟨1301781,4782969,26,1347721109771239457846593008,4951760157141521099596496896,true,122⟩,
  ⟨2896104,4782969,47,1499153914409206578856027363,2475880078570760549798248448,true,116⟩,
  ⟨4490427,4782969,54,9079872163799974331206232,9671406556917033397649408,false,112⟩,
  ⟨416046,531441,55,473212450281407058263164,604462909807314587353088,true,112⟩,
  ⟨120801,177147,21,6440611997375471810431,9444732965739290427392,false,99⟩,
  ⟨22386,1594323,50,132615347502256717986,9444732965739290427392,false,99⟩,
  ⟨553827,4782969,56,143342946196536405835442432,1237940039285380274899124224,false,121⟩,
  ⟨2148150,4782969,1,2171834476399725901569615,4835703278458516698824704,false,109⟩,
  ⟨3742473,4782969,57,30269884553753851742755994,38685626227668133590597632,false,120⟩,
  ⟨1085268,1594323,58,25716415965313801344992,37778931862957161709568,false,118⟩,
  ⟨199533,4782969,59,403466281462882641133924,9671406556917033397649408,false,118⟩,
  ⟨1793856,4782969,60,14509073868407575094734737,38685626227668133590597632,false,119⟩,
  ⟨3388179,4782969,3,428191915796306556639595,604462909807314587353088,false,106⟩,
  ⟨730974,1594323,4,18162487418993291493177648679,39614081257132168796771975168,true,130⟩,
  ⟨1262415,1594323,3,61264025725333361508010939,77371252455336267181195264,false,113⟩,
  ⟨376680,531441,61,109679979500879278444081445,154742504910672534362390528,false,115⟩,
  ⟨81435,531441,62,11578086531822419389365,75557863725914323419136,true,109⟩,
  ⟨258582,531441,63,294112328857017550899286,604462909807314587353088,false,113⟩,
  ⟨435729,4782969,64,215104151675111001164,2361183241434822606848,true,98⟩,
  ⟨2030052,4782969,65,1002165232153385203447,2361183241434822606848,true,98⟩,
  ⟨3624375,43046721,41,208459974443783877002539630,2475880078570760549798248448,false,120⟩,
  ⟨17973282,43046721,5,1033753333967370726935289112,2475880078570760549798248448,false,120⟩,
  ⟨32322189,43046721,27,1859046693490957576868038595,2475880078570760549798248448,false,120⟩,
  ⟨8407344,14348907,16,725336641427469240470181217,1237940039285380274899124224,false,123⟩,
  ⟨13190313,14348907,66,277827959274722330428847,302231454903657293676544,false,100⟩,
  ⟨967170,1594323,62,716186767751803602888,1180591620717411303424,false,103⟩,
  ⟨1498611,1594323,67,142043815422840410115818,151115727451828646838272,false,115⟩,
  ⟨140484,531441,68,4993351180897669386761,18889465931478580854784,false,107⟩,
  ⟨317631,531441,3,1445099497564654464642867,2417851639229258349412352,false,108⟩,
  ⟨494778,1594323,1,6002800117265085994081100,19342813113834066795298816,false,111⟩,
  ⟨1026219,1594323,69,194537570133486066549698,302231454903657293676544,false,112⟩,
  ⟨1557660,4782969,4,25197345146428174032373503,77371252455336267181195264,true,121⟩,
  ⟨3151983,14348907,70,265561263705938870274853,1208925819614629174706176,false,114⟩,
  ⟨7934952,129140163,71,38945075984877501333494112274,633825300114114700748351602688,false,133⟩,
  ⟨50981673,129140163,17,500440352045831469832555979488,1267650600228229401496703205376,false,126⟩,
  ⟨94028394,129140163,2,461495276060953968499061847399,633825300114114700748351602688,false,131⟩,
  ⟨22283859,43046721,5,2503283142033925915399674,4835703278458516698824704,false,111⟩,
  ⟨36632766,43046721,72,526743582061239229654345792,618970019642690137449562112,false,123⟩,
  ⟨12717921,14348907,73,137153511694808531636775092,154742504910672534362390528,true,109⟩,
  ⟨4746306,4782969,4,2456901763732875268901458983,2475880078570760549798248448,true,126⟩,
  ⟨42069,177147,0,9187135084508539828599190,38685626227668133590597632,true,110⟩,
  ⟨101118,4782969,0,104686667032009881404674262,4951760157141521099596496896,true,117⟩,
  ⟨1695441,4782969,4,13713073328743621728672954,38685626227668133590597632,true,120⟩,
  ⟨3289764,4782969,74,212866256570397330070979511,309485009821345068724781056,false,123⟩,
  ⟨632559,1594323,75,959300156319923507851305,2417851639229258349412352,false,113⟩,
  ⟨1164000,4782969,5,588416900909892096996242,2417851639229258349412352,false,110⟩,
  ⟨2758323,4782969,27,1394367447319644880133693,2417851639229258349412352,false,110⟩,
  ⟨4352646,4782969,41,2200317993729397663271144,2417851639229258349412352,false,110⟩,
  ⟨278265,531441,76,2472655031523954994684,4722366482869645213696,false,98⟩,
  ⟨455412,531441,77,8093554384961006798501,9444732965739290427392,false,104⟩,
  ⟨160167,177147,47,279820420556965031111981411,309485009821345068724781056,true,113⟩,
  ⟨9264,177147,78,15435258693946529648,295147905179352825856,false,99⟩,
  ⟨68313,177147,79,113817893753730804933,295147905179352825856,false,99⟩,
  ⟨127362,177147,34,869173366020157768576330,1208925819614629174706176,false,104⟩,
  ⟨28947,4782969,5,239749997671094336882808348,39614081257132168796771975168,false,124⟩,
  ⟨1623270,4782969,27,13444443750048483935806800071,39614081257132168796771975168,false,124⟩,
  ⟨3217593,4782969,41,26649137502425873534730791794,39614081257132168796771975168,false,124⟩,
  ⟨560388,4782969,4,18565258327187563479429882972,158456325028528675187087900672,true,132⟩,
  ⟨2154711,4782969,25,68077119194695588946462,151115727451828646838272,false,109⟩,
  ⟨3749034,4782969,80,473796113381220551570210,604462909807314587353088,false,113⟩,
  ⟨1091829,1594323,81,847769921805251944015512674,1237940039285380274899124224,false,133⟩,
  ⟨206094,531441,82,30004772912924294200916610,77371252455336267181195264,false,115⟩,
  ⟨383241,531441,83,871799849969318488458046,1208925819614629174706176,false,104⟩,
  ⟨87996,4782969,1,2915250916962509139963908722,158456325028528675187087900672,false,124⟩,
  ⟨1682319,4782969,84,27213879846910189226396669,77371252455336267181195264,false,112⟩,
  ⟨3276642,4782969,85,212017189328089113147180271,309485009821345068724781056,false,119⟩,
  ⟨619437,1594323,86,3669531807923143256639,9444732965739290427392,false,103⟩,
  ⟨1150878,1594323,87,218168836154759682104654,302231454903657293676544,false,101⟩,
  ⟨265143,531441,88,37696854239545889213264,75557863725914323419136,false,100⟩,
  ⟨442290,1594323,0,2747391838993368730230659341,9903520314283042199192993792,true,118⟩,
  ⟨973731,1594323,54,369175126775373298947847,604462909807314587353088,false,108⟩,
  ⟨1505172,4782969,1,24348277904119957108574622,77371252455336267181195264,false,113⟩,
  ⟨3099495,4782969,1,783417115456750721390194,1208925819614629174706176,false,107⟩,
  ⟨4693818,4782969,11,593196194330813556479460,604462909807314587353088,false,114⟩,
  ⟨147045,1594323,4,55749914282691661061055,604462909807314587353088,true,114⟩,
  ⟨678486,1594323,89,7850267055820613306,18446744073709551616,false,86⟩,
  ⟨1209927,4782969,2,152908395829189350876595,604462909807314587353088,false,111⟩,
  ⟨2804250,4782969,2,354396032431627546660956,604462909807314587353088,false,111⟩,
  ⟨4398573,4782969,46,291443137070532259975173683465,316912650057057350374175801344,false,130⟩,
  ⟨324192,531441,0,2949899035604105431740549,4835703278458516698824704,false,107⟩,
  ⟨501339,531441,90,142556254013237843687982,151115727451828646838272,false,101⟩,
  ⟨48630,59049,91,30383880775176017439,36893488147419103232,false,96⟩,
  ⟨15825,177147,92,13183331294739057895,147573952589676412928,false,105⟩,
  ⟨74874,177147,93,62374648824631195538,147573952589676412928,false,105⟩,
  ⟨133923,177147,94,111565966354523333180,147573952589676412928,false,105⟩,
  ⟨35508,177147,95,1893147976834331975020,9444732965739290427392,false,105⟩,
  ⟨94557,177147,82,322649107119835442185740,604462909807314587353088,false,108⟩,
  ⟨153606,531441,47,1397697983259396367920274,4835703278458516698824704,false,107⟩,
  ⟨330753,531441,96,23512492781866421360899,37778931862957161709568,false,102⟩,
  ⟨507900,1594323,0,6309888230602625707308461526,19807040628566084398385987584,true,119⟩,
  ⟨1039341,1594323,16,197025071819935920818641,302231454903657293676544,false,111⟩,
  ⟨1570782,4782969,11,101638447828020913053293988,309485009821345068724781056,false,123⟩,
  ⟨3165105,4782969,97,800000460033083083183155,1208925819614629174706176,false,103⟩,
  ⟨4759428,4782969,30,153980893854458812768239575,154742504910672534362390528,false,119⟩,
  ⟨55191,531441,1,7846834002147637985951,75557863725914323419136,false,103⟩,
  ⟨232338,1594323,98,88087436206539766557324,604462909807314587353088,false,112⟩,
  ⟨763779,1594323,99,9488795985804589870012385563,19807040628566084398385987584,false,139⟩,
  ⟨1295220,1594323,4,251424107218645072960537599,309485009821345068724781056,true,123⟩,
  ⟨409485,531441,100,3638671447047324183252,4722366482869645213696,false,112⟩,
  ⟨114240,177147,9,12181614145436922107724,18889465931478580854784,false,92⟩,
  ⟨173289,531441,4,807320629598098368145486079,2475880078570760549798248448,true,126⟩,
  ⟨350436,531441,1,1594349598751645720779362,2417851639229258349412352,false,108⟩,
  ⟨527583,531441,101,150018759072587406494811,151115727451828646838272,true,102⟩,
  ⟨4890,59049,102,48885936581552833317,590295810358705651712,false,101⟩,
  ⟨24573,59049,56,3930419307217942142214,9444732965739290427392,false,104⟩,
  ⟨44256,177147,54,2359554543043679650448,9444732965739290427392,false,102⟩,
  ⟨103305,177147,103,2753899432478388229789,4722366482869645213696,false,99⟩,
  ⟨162354,177147,74,8656043186869873268709,9444732965739290427392,false,108⟩,
  ⟨11451,177147,9,1221059839517251735195,18889465931478580854784,false,92⟩,
  ⟨70500,177147,10,7517548483343445353456,18889465931478580854784,false,92⟩,
  ⟨129549,177147,104,13814037127169638971718,18889465931478580854784,false,108⟩,
  ⟨31134,531441,60,553314897909886045769,9444732965739290427392,false,107⟩,
  ⟨208281,531441,105,236899790068670902713601,604462909807314587353088,false,113⟩,
  ⟨385428,531441,106,6849803541736079664030,9444732965739290427392,false,108⟩,
  ⟨90183,177147,82,4808189015642754946438,9444732965739290427392,false,102⟩,
  ⟨149232,177147,107,3978216668777925877784,4722366482869645213696,false,100⟩,
  ⟨50817,177147,108,42333741682823287608,147573952589676412928,false,87⟩,
  ⟨109866,1594323,54,166616285571236614148239,2417851639229258349412352,false,110⟩,
  ⟨641307,4782969,41,2532726124950493222098,18889465931478580854784,false,103⟩,
  ⟨2235630,4782969,1,148129643286156530885068482966,316912650057057350374175801344,false,125⟩,
  ⟨3829953,4782969,56,15488720294505349589627682,19342813113834066795298816,false,115⟩,
  ⟨1172748,1594323,82,3642403590944239985506592136,4951760157141521099596496896,false,121⟩,
  ⟨287013,531441,109,79699670600797279392,147573952589676412928,false,87⟩,
  ⟨464160,531441,110,263968743691651926089951,302231454903657293676544,false,103⟩,
  ⟨168915,177147,111,4502924055763442012639,4722366482869645213696,false,104⟩,
  ⟨18012,177147,25,960334844415636624168,9444732965739290427392,false,105⟩,
  ⟨77061,531441,41,684763194388122238883,4722366482869645213696,false,101⟩,
  ⟨254208,531441,112,137871420614298745,288230376151711744,true,112⟩,
  ⟨431355,531441,24,7666015032602438096027,9444732965739290427392,true,106⟩,
  ⟨136110,177147,113,14513646976483660484858,18889465931478580854784,false,105⟩,
  ⟨37695,59049,46,96467981682560106906100,151115727451828646838272,false,109⟩,
  ⟨57378,59049,1,307945570740563410109827886767,316912650057057350374175801344,false,125⟩,
  ⟨6519,177147,114,347576423582985408612,9444732965739290427392,false,98⟩,
  ⟨65568,177147,17,14318881773551952763875841,38685626227668133590597632,false,111⟩,
  ⟨124617,177147,115,6644065067409179026873,9444732965739290427392,false,98⟩,
  ⟨26202,59049,20,68664911342175076924918157,154742504910672534362390528,false,119⟩,
  ⟨45885,177147,116,2446405971525049948032,9444732965739290427392,false,98⟩,
  ⟨104934,531441,117,954820316746777046555916,4835703278458516698824704,false,112⟩,
  ⟨282081,531441,118,2566721409566282612830817,4835703278458516698824704,false,112⟩,
  ⟨459228,531441,119,4178622502385788179105718,4835703278458516698824704,false,112⟩,
  ⟨163983,177147,120,8742894615351243566294,9444732965739290427392,false,98⟩,
  ⟨13080,177147,121,21793167132499880161,295147905179352825856,false,96⟩,
  ⟨72129,177147,122,60087901096142077723,147573952589676412928,false,101⟩,
  ⟨131178,177147,123,218558437252068430732,295147905179352825856,false,96⟩,
  ⟨32763,177147,124,54587378819094638590,295147905179352825856,false,96⟩,
  ⟨91812,177147,1,20050085659132416999516574,38685626227668133590597632,false,112⟩,
  ⟨150861,177147,125,251352648938663189161,295147905179352825856,false,96⟩,
  ⟨52446,59049,107,137439357969140647752641968,154742504910672534362390528,false,115⟩,
  ⟨19641,1594323,4,29786631762403752440960,2417851639229258349412352,true,116⟩,
  ⟨551082,1594323,1,1671474356344313071156716,4835703278458516698824704,false,109⟩,
  ⟨1082523,4782969,96,273614620763651553119305,1208925819614629174706176,true,107⟩,
  ⟨2676846,4782969,2,1353179787937055889376071,2417851639229258349412352,false,113⟩,
  ⟨4271169,4782969,4,17687595698969056645230778771,19807040628566084398385987584,true,129⟩,
  ⟨196788,1594323,82,298436813898988013486777,2417851639229258349412352,false,110⟩,
  ⟨728229,4782969,17,5752017501608024982417,37778931862957161709568,false,101⟩,
  ⟨2322552,4782969,71,150282197313621296897559861,309485009821345068724781056,false,122⟩,
  ⟨3916875,4782969,1,253443867254069653139154546,309485009821345068724781056,false,115⟩,
  ⟨1259670,1594323,4,477584476679623394940418,604462909807314587353088,true,114⟩,
  ⟨373935,1594323,71,1134173992071144549065194,4835703278458516698824704,true,116⟩,
  ⟨905376,1594323,30,175748805433001607381766071,309485009821345068724781056,false,120⟩,
  ⟨1436817,1594323,126,69727618843362490905839942,77371252455336267181195264,false,108⟩,
  ⟨78690,177147,110,67126889516961659694119,151115727451828646838272,false,102⟩,
  ⟨137739,177147,127,117498798667571208640210,151115727451828646838272,false,102⟩,
  ⟨39324,177147,108,8189847839328278090,36893488147419103232,false,85⟩,
  ⟨98373,177147,1,171863093044220264467445234,309485009821345068724781056,false,115⟩,
  ⟨157422,177147,128,134289435051107724955573,151115727451828646838272,false,102⟩,
  ⟨59007,177147,129,51544323208627346819859930,154742504910672534362390528,false,119⟩,
  ⟨118056,1594323,130,2797448952334297009023,37778931862957161709568,true,108⟩,
  ⟨649497,1594323,131,61561704959946736982185,151115727451828646838272,false,106⟩,
  ⟨1180938,1594323,132,27983403527639071482068,37778931862957161709568,true,108⟩,
  ⟨295203,531441,1,167882593157242226108754,302231454903657293676544,false,105⟩,
  ⟨472350,1594323,133,45845574222244065962826349,154742504910672534362390528,false,127⟩,
  ⟨1003791,1594323,0,47571488863509884806454,75557863725914323419136,true,101⟩,
  ⟨1535232,4782969,134,97009924585086212372669,302231454903657293676544,false,109⟩,
  ⟨3129555,4782969,135,12656239544723539856950432,19342813113834066795298816,false,107⟩,
  ⟨4723878,4782969,47,2387980489500195265256251,2417851639229258349412352,true,106⟩,
  ⟨177105,177147,1,38676498287268925765355358,38685626227668133590597632,false,112⟩,
  ⟨1516,6561,136,272826582854394264807,1180591620717411303424,false,104⟩,
  ⟨3703,6561,137,666357123093531365948,1180591620717411303424,false,104⟩,
  ⟨5890,6561,138,1059887663332668467090,1180591620717411303424,false,104⟩,
  ⟨64,729,1,51986403858710259828,590295810358705651712,false,96⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover516_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.split (.split (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.leaf 4) (.split (.leaf 5) (.leaf 6) (.leaf 7))) (.leaf 8) (.leaf 9)) (.leaf 10)) (.split (.leaf 11) (.leaf 12) (.split (.leaf 13) (.leaf 14) (.leaf 15))) (.split (.leaf 16) (.leaf 17) (.leaf 18))) (.split (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.leaf 22) (.split (.leaf 23) (.leaf 24) (.leaf 25))) (.split (.split (.split (.split (.split (.leaf 26) (.split (.leaf 27) (.leaf 28) (.leaf 29)) (.leaf 30)) (.split (.leaf 31) (.leaf 32) (.leaf 33)) (.leaf 34)) (.leaf 35) (.leaf 36)) (.split (.leaf 37) (.leaf 38) (.leaf 39)) (.split (.leaf 40) (.leaf 41) (.leaf 42))) (.split (.leaf 43) (.split (.leaf 44) (.leaf 45) (.leaf 46)) (.split (.leaf 47) (.leaf 48) (.split (.leaf 49) (.leaf 50) (.leaf 51)))) (.split (.leaf 52) (.split (.leaf 53) (.leaf 54) (.leaf 55)) (.split (.split (.leaf 56) (.leaf 57) (.split (.leaf 58) (.leaf 59) (.leaf 60))) (.split (.split (.leaf 61) (.leaf 62) (.leaf 63)) (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.leaf 67)) (.split (.leaf 68) (.leaf 69) (.leaf 70)))))) (.split (.split (.split (.leaf 71) (.split (.leaf 72) (.split (.leaf 73) (.leaf 74) (.split (.leaf 75) (.leaf 76) (.leaf 77))) (.leaf 78)) (.leaf 79)) (.split (.split (.split (.leaf 80) (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.leaf 84)) (.split (.split (.leaf 85) (.leaf 86) (.leaf 87)) (.leaf 88) (.leaf 89)) (.leaf 90)) (.split (.leaf 91) (.leaf 92) (.split (.split (.leaf 93) (.leaf 94) (.split (.split (.leaf 95) (.leaf 96) (.leaf 97)) (.leaf 98) (.leaf 99))) (.leaf 100) (.leaf 101))) (.split (.leaf 102) (.leaf 103) (.split (.leaf 104) (.leaf 105) (.split (.leaf 106) (.split (.leaf 107) (.split (.split (.leaf 108) (.leaf 109) (.leaf 110)) (.leaf 111) (.leaf 112)) (.leaf 113)) (.leaf 114))))) (.split (.leaf 115) (.split (.split (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.leaf 119) (.split (.leaf 120) (.leaf 121) (.leaf 122))) (.leaf 123) (.leaf 124)) (.leaf 125))) (.split (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.split (.split (.split (.split (.leaf 129) (.leaf 130) (.leaf 131)) (.split (.leaf 132) (.leaf 133) (.leaf 134)) (.leaf 135)) (.leaf 136) (.leaf 137)) (.split (.split (.split (.leaf 138) (.leaf 139) (.leaf 140)) (.leaf 141) (.leaf 142)) (.leaf 143) (.split (.leaf 144) (.leaf 145) (.split (.leaf 146) (.leaf 147) (.leaf 148)))) (.split (.split (.leaf 149) (.leaf 150) (.split (.leaf 151) (.leaf 152) (.leaf 153))) (.leaf 154) (.leaf 155))) (.leaf 156)) (.split (.split (.leaf 157) (.leaf 158) (.leaf 159)) (.split (.leaf 160) (.leaf 161) (.split (.leaf 162) (.leaf 163) (.split (.leaf 164) (.leaf 165) (.split (.leaf 166) (.leaf 167) (.leaf 168))))) (.split (.split (.leaf 169) (.split (.leaf 170) (.leaf 171) (.leaf 172)) (.leaf 173)) (.leaf 174) (.split (.leaf 175) (.leaf 176) (.leaf 177))))) (.split (.split (.leaf 178) (.leaf 179) (.split (.leaf 180) (.leaf 181) (.leaf 182))) (.split (.split (.leaf 183) (.leaf 184) (.leaf 185)) (.split (.split (.leaf 186) (.leaf 187) (.leaf 188)) (.leaf 189) (.leaf 190)) (.split (.leaf 191) (.split (.split (.leaf 192) (.split (.leaf 193) (.leaf 194) (.leaf 195)) (.leaf 196)) (.leaf 197) (.leaf 198)) (.leaf 199))) (.split (.split (.leaf 200) (.split (.leaf 201) (.leaf 202) (.leaf 203)) (.leaf 204)) (.leaf 205) (.leaf 206))))
theorem sector516_2187 : Span 516 2187 := section_paid cover516_2187 paths (by decide +kernel)
private def cover6519_6561 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.leaf 210) (.split (.leaf 211) (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.leaf 215))) (.split (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.split (.leaf 219) (.leaf 220) (.leaf 221)) (.leaf 222)) (.split (.split (.split (.split (.leaf 223) (.leaf 224) (.split (.leaf 225) (.leaf 226) (.leaf 227))) (.split (.leaf 228) (.split (.leaf 229) (.leaf 230) (.leaf 231)) (.leaf 232)) (.split (.leaf 233) (.leaf 234) (.leaf 235))) (.leaf 236) (.leaf 237)) (.split (.leaf 238) (.leaf 239) (.leaf 240)) (.split (.leaf 241) (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.split (.leaf 246) (.leaf 247) (.split (.leaf 248) (.leaf 249) (.leaf 250)))) (.leaf 251))))
theorem sector6519_6561 : Span 6519 6561 := section_paid cover6519_6561 paths (by decide +kernel)
private def cover1516_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 252) (.leaf 253) (.leaf 254))
theorem sector1516_2187 : Span 1516 2187 := section_paid cover1516_2187 paths (by decide +kernel)
private def cover64_729 : Row314OriginalTernaryCover.Cover := (.leaf 255)
theorem sector64_729 : Span 64 729 := section_paid cover64_729 paths (by decide +kernel)
#print axioms sector516_2187
end CollatzConjecture.Row314Shared32DirectPage0254
