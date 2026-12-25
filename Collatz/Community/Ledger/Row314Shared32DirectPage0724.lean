import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C35
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C43
import Collatz.Community.Ledger.Row314Common34C47
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C53
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C60
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C79
import Collatz.Community.Ledger.Row314Common34C80
import Collatz.Community.Ledger.Row314Common34C95
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F21
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F31
import Collatz.Community.Ledger.Row314Common34F48
import Collatz.Community.Ledger.Row314Exact30ComplementWallet012
import Collatz.Community.Ledger.Row314Exact30ComplementWallet018
import Collatz.Community.Ledger.Row314Exact30ComplementWallet019
import Collatz.Community.Ledger.Row314Exact30ComplementWallet025
import Collatz.Community.Ledger.Row314Exact30ComplementWallet048
import Collatz.Community.Ledger.Row314Exact30ComplementWallet172
import Collatz.Community.Ledger.Row314Exact30ComplementWallet177
import Collatz.Community.Ledger.Row314Exact30ComplementWallet189
import Collatz.Community.Ledger.Row314Exact30PositiveWallet010
import Collatz.Community.Ledger.Row314Exact30PositiveWallet011
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry022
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
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0724
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(59942683666,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry325 k⟩
private def p1 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p2 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p3 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p4 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p5 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p6 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p7 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p8 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p9 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p10 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p11 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p12 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p13 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p14 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p15 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p16 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p17 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p18 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p19 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p20 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p21 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p22 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p23 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p24 : Price := ⟨(2399629330,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry411 k⟩
private def p25 : Price := ⟨(3836440594,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry833 k⟩
private def p26 : Price := ⟨(64611458866,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet101 k⟩
private def p27 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p28 : Price := ⟨(638808477490,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray603 k⟩
private def p29 : Price := ⟨(64156647826,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry445 k⟩
private def p30 : Price := ⟨(35165618578,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry403 k⟩
private def p31 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p32 : Price := ⟨(214237057330,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet190 k⟩
private def p33 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p34 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p35 : Price := ⟨(604486554418,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet523 k⟩
private def p36 : Price := ⟨(913724199730,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet522 k⟩
private def p37 : Price := ⟨(295248909106,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet524 k⟩
private def p38 : Price := ⟨(288908807986,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1007 k⟩
private def p39 : Price := ⟨(598146453298,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1006 k⟩
private def p40 : Price := ⟨(907384098610,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1005 k⟩
private def p41 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p42 : Price := ⟨(1011609298,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k⟩
private def p43 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p44 : Price := ⟨(268571787058,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet117 k⟩
private def p45 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p46 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p47 : Price := ⟨(125729468434,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray456 k⟩
private def p48 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p49 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p50 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p51 : Price := ⟨(64769224402,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry132 k⟩
private def p52 : Price := ⟨(16668916786,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1543 k⟩
private def p53 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p54 : Price := ⟨(215515944082,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry320 k⟩
private def p55 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p56 : Price := ⟨(41871356434,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1744 k⟩
private def p57 : Price := ⟨(15317075602,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2438 k⟩
private def p58 : Price := ⟨(821560978,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2437 k⟩
private def p59 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p60 : Price := ⟨(20148913810,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry635 k⟩
private def p61 : Price := ⟨(5653399186,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry634 k⟩
private def p62 : Price := ⟨(9831235474,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1529 k⟩
private def p63 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p64 : Price := ⟨(58109568274,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1724 k⟩
private def p65 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p66 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p67 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p68 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p69 : Price := ⟨(26627542930,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry865 k⟩
private def p70 : Price := ⟨(27193738546,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet327 k⟩
private def p71 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p72 : Price := ⟨(10350711677746,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet830 k⟩
private def p73 : Price := ⟨(3610496818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet261 k⟩
private def p74 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p75 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p76 : Price := ⟨(343846881586,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet432 k⟩
private def p77 : Price := ⟨(5895160210,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry48 k⟩
private def p78 : Price := ⟨(4647920914,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry376 k⟩
private def p79 : Price := ⟨(8970571666,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry54 k⟩
private def p80 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p81 : Price := ⟨(5067187858,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1725 k⟩
private def p82 : Price := ⟨(11475401538610,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1004 k⟩
private def p83 : Price := ⟨(140358657682,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1727 k⟩
private def p84 : Price := ⟨(82376599186,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1726 k⟩
private def p85 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p86 : Price := ⟨(73465207570,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1728 k⟩
private def p87 : Price := ⟨(4049962642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1715 k⟩
private def p88 : Price := ⟨(2238023314,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry885 k⟩
private def p89 : Price := ⟨(71303171986,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2536 k⟩
private def p90 : Price := ⟨(67715090578,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry162 k⟩
private def p91 : Price := ⟨(1430746619698,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet76 k⟩
private def p92 : Price := ⟨(1002926098,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2579 k⟩
private def p93 : Price := ⟨(264029842,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1131 k⟩
private def p94 : Price := ⟨(3887908498,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2410 k⟩
private def p95 : Price := ⟨(45973872976690,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4547 k⟩
private def p96 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p97 : Price := ⟨(108491056786,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1920 k⟩
private def p98 : Price := ⟨(117941104018,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1814 k⟩
private def p99 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p100 : Price := ⟨(11433045394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry96 k⟩
private def p101 : Price := ⟨(28711388818,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray449 k⟩
private def p102 : Price := ⟨(57702418066,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray308 k⟩
private def p103 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p104 : Price := ⟨(5208299997490,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1175 k⟩
private def p105 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p106 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p107 : Price := ⟨(15107432914,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1383 k⟩
private def p108 : Price := ⟨(421141906,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry341 k⟩
private def p109 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p110 : Price := ⟨(4871711314,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry232 k⟩
private def p111 : Price := ⟨(7340074642,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry935 k⟩
private def p112 : Price := ⟨(36331103890,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry701 k⟩
private def p113 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p114 : Price := ⟨(9028542610,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry47 k⟩
private def p115 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p116 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p117 : Price := ⟨(85767058,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry404 k⟩
private def p118 : Price := ⟨(873691208930098,1266637395197952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4135 k⟩
private def p119 : Price := ⟨(67756061458,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1680 k⟩
private def p120 : Price := ⟨(4229227316530,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4260 k⟩
private def p121 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p122 : Price := ⟨(16775592850,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry321 k⟩
private def p123 : Price := ⟨(29552633238322,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray261 k⟩
private def p124 : Price := ⟨(662871330837298,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray280 k⟩
private def p125 : Price := ⟨(346211982037810,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray268 k⟩
private def p126 : Price := ⟨(126490708882,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1155 k⟩
private def p127 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p128 : Price := ⟨(59776109074,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry3061 k⟩
private def p129 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p130 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p131 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p132 : Price := ⟨(1089155335474,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet683 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132]
private def entries : Array Entry := #[
  ⟨851,59049,0,68073754497492066224,4722366482869645213696,false,105⟩,
  ⟨20534,59049,1,1721967224243135940699094164,4951760157141521099596496896,false,119⟩,
  ⟨40217,531441,1,23420513495071594726142687,309485009821345068724781056,false,115⟩,
  ⟨217364,4782969,1,879042940524444103942622,19342813113834066795298816,false,111⟩,
  ⟨1811687,4782969,2,7502486847285725561899240790,19807040628566084398385987584,true,119⟩,
  ⟨3406010,4782969,1,112838669787795362890889841775,158456325028528675187087900672,false,124⟩,
  ⟨748805,1594323,3,18169466385702709153854939,38685626227668133590597632,true,117⟩,
  ⟨1280246,4782969,4,80897591479840504385557,302231454903657293676544,true,106⟩,
  ⟨2874569,4782969,5,372001607231610065464806820,618970019642690137449562112,false,121⟩,
  ⟨4468892,4782969,6,1129540912329114800679681,1208925819614629174706176,true,113⟩,
  ⟨394511,1594323,2,9572660557332012800388797,38685626227668133590597632,true,110⟩,
  ⟨925952,1594323,7,2875887270385671338315237176,4951760157141521099596496896,false,121⟩,
  ⟨1457393,1594323,8,1131618497358211259545190991,1237940039285380274899124224,false,124⟩,
  ⟨99266,531441,1,462461894468435041120069962,2475880078570760549798248448,false,118⟩,
  ⟨276413,531441,9,4912396446197593273364,9444732965739290427392,false,108⟩,
  ⟨453560,1594323,1,1375682691090891107412478,4835703278458516698824704,false,109⟩,
  ⟨985001,4782969,1,254940482893687182821323210,1237940039285380274899124224,false,117⟩,
  ⟨2579324,4782969,1,162985147132685695260668,302231454903657293676544,false,105⟩,
  ⟨4173647,4782969,10,138269931829411076192521301267,158456325028528675187087900672,true,132⟩,
  ⟨1516442,4782969,10,200954560587580582132112008724,633825300114114700748351602688,true,134⟩,
  ⟨3110765,4782969,9,402568027954705874721578002,618970019642690137449562112,false,124⟩,
  ⟨4705088,4782969,11,608891367835602587204765372,618970019642690137449562112,false,122⟩,
  ⟨158315,531441,2,90034140744176919486198,302231454903657293676544,true,103⟩,
  ⟨335462,531441,7,3052447344726336278054152,4835703278458516698824704,false,111⟩,
  ⟨512609,531441,1,1166087109386460461082262,1208925819614629174706176,false,107⟩,
  ⟨7412,59049,12,289443916739750098,2305843009213693952,false,86⟩,
  ⟨27095,177147,2,3029550396345147343094569558,19807040628566084398385987584,true,119⟩,
  ⟨86144,177147,13,2351537420052207554335138,4835703278458516698824704,false,114⟩,
  ⟨145193,177147,10,1014640259295158558876169119,1237940039285380274899124224,true,125⟩,
  ⟨46778,59049,14,1826672589548879399,2305843009213693952,false,86⟩,
  ⟨13973,59049,15,2234977056937048671869,9444732965739290427392,false,107⟩,
  ⟨33656,59049,10,344526168246409310784041,604462909807314587353088,true,114⟩,
  ⟨53339,59049,16,2082877368350400949,2305843009213693952,false,86⟩,
  ⟨3038,177147,13,40496036137666240751,2361183241434822606848,false,103⟩,
  ⟨62087,1594323,17,48208696172926464777504741,1237940039285380274899124224,false,117⟩,
  ⟨593528,1594323,18,28803460995919993108992576,77371252455336267181195264,false,119⟩,
  ⟨1124969,1594323,19,13648469620258020542347749,19342813113834066795298816,false,117⟩,
  ⟨239234,531441,1,278636384140286409649447062,618970019642690137449562112,false,116⟩,
  ⟨416381,1594323,20,161653241340394374044212032,618970019642690137449562112,false,118⟩,
  ⟨947822,1594323,21,22998536326330692907962463,38685626227668133590597632,false,114⟩,
  ⟨1479263,1594323,22,71787490137773474876323250,77371252455336267181195264,false,120⟩,
  ⟨121136,531441,23,282174981772710535987972497,1237940039285380274899124224,false,122⟩,
  ⟨298283,531441,24,21204274338821532011546,37778931862957161709568,false,104⟩,
  ⟨475430,531441,1,67594503252947838496138,75557863725914323419136,false,103⟩,
  ⟨22721,59049,25,28392162152852278891,73786976294838206464,false,95⟩,
  ⟨42404,1594323,26,1004806085552324223300,37778931862957161709568,false,108⟩,
  ⟨573845,1594323,27,27195566746409422919646,75557863725914323419136,false,110⟩,
  ⟨1105286,1594323,28,1676208682294854316566154,2417851639229258349412352,false,119⟩,
  ⟨219551,1594323,29,5202465181436453302141,37778931862957161709568,false,105⟩,
  ⟨750992,1594323,30,17795442469088840538664,37778931862957161709568,false,105⟩,
  ⟨1282433,1594323,31,3983070954355586206949319841,4951760157141521099596496896,false,118⟩,
  ⟨396698,1594323,27,154011636159620421730019911,618970019642690137449562112,false,123⟩,
  ⟨928139,1594323,23,360334976040517134213206510,618970019642690137449562112,false,121⟩,
  ⟨1459580,1594323,32,8854036186272091354630963,9671406556917033397649408,false,118⟩,
  ⟨101453,531441,33,450754834533818859296,2361183241434822606848,false,100⟩,
  ⟨278600,531441,34,1237815915012093061579,2361183241434822606848,false,100⟩,
  ⟨455747,531441,20,2024876995490367263861,2361183241434822606848,false,100⟩,
  ⟨160502,531441,35,22819472896850461655168,75557863725914323419136,true,111⟩,
  ⟨337649,531441,36,48005427472155236128213,75557863725914323419136,true,111⟩,
  ⟨514796,531441,37,73191382047460010601259,75557863725914323419136,true,111⟩,
  ⟨9599,177147,38,255894534603837859788,4722366482869645213696,false,107⟩,
  ⟨68648,177147,39,1830016695560386264353,4722366482869645213696,false,107⟩,
  ⟨127697,177147,40,3404138856516934668918,4722366482869645213696,false,107⟩,
  ⟨29282,59049,41,37468892236288991742882,75557863725914323419136,true,108⟩,
  ⟨48965,177147,42,637358060827573305,2305843009213693952,false,89⟩,
  ⟨108014,531441,1,125804280524807363365601999,618970019642690137449562112,false,116⟩,
  ⟨285161,531441,23,332127620405704075848789369,618970019642690137449562112,false,121⟩,
  ⟨462308,531441,2,4206648127239068658843602,4835703278458516698824704,true,107⟩,
  ⟨167063,4782969,23,1351241160776200931898164,38685626227668133590597632,false,117⟩,
  ⟨1761386,4782969,43,1780806237916530682762171,4835703278458516698824704,true,110⟩,
  ⟨3355709,4782969,44,444688935254233743233787043238,633825300114114700748351602688,false,134⟩,
  ⟨698504,1594323,45,8275845812931956702096,18889465931478580854784,true,99⟩,
  ⟨1229945,1594323,46,932629405232521620502903,1208925819614629174706176,true,113⟩,
  ⟨344210,1594323,47,2039093358523913811627,9444732965739290427392,false,107⟩,
  ⟨875651,4782969,48,1729112560145670206919,9444732965739290427392,false,104⟩,
  ⟨2469974,4782969,10,639284921245206710327725983,1237940039285380274899124224,true,125⟩,
  ⟨4064297,4782969,1,8218215632867188556985164,9671406556917033397649408,false,110⟩,
  ⟨1407092,1594323,1,136570175526504160131303914,154742504910672534362390528,false,114⟩,
  ⟨521357,1594323,1,51816568056624329314961944986,158456325028528675187087900672,false,124⟩,
  ⟨1052798,4782969,49,17030492035503562452906568,77371252455336267181195264,false,121⟩,
  ⟨2647121,4782969,50,10705227380153912878326237,19342813113834066795298816,true,114⟩,
  ⟨4241444,4782969,1,17564499713466301586868070634,19807040628566084398385987584,false,121⟩,
  ⟨1584239,1594323,51,2346249194080284924899,2361183241434822606848,false,104⟩,
  ⟨16160,531441,52,17949874872180968253,590295810358705651712,false,104⟩,
  ⟨193307,531441,53,439736616943103014550984,1208925819614629174706176,false,106⟩,
  ⟨370454,531441,54,26334746567124356441240,37778931862957161709568,false,108⟩,
  ⟨75209,177147,55,4009838315777783285277,9444732965739290427392,false,105⟩,
  ⟨134258,177147,56,7158082637690880094407,9444732965739290427392,false,106⟩,
  ⟨35843,531441,1,637002922611906248618,9444732965739290427392,false,100⟩,
  ⟨212990,531441,57,473155905565625382218,1180591620717411303424,false,98⟩,
  ⟨390137,1594323,23,151464434432695770958616628,618970019642690137449562112,false,121⟩,
  ⟨921578,1594323,58,682426022174057928928,1180591620717411303424,false,98⟩,
  ⟨1453019,1594323,7,137722439988888963848874,151115727451828646838272,false,106⟩,
  ⟨94892,177147,59,1264813272437203888746,2361183241434822606848,false,110⟩,
  ⟨153941,531441,60,341979058819246348504,1180591620717411303424,false,98⟩,
  ⟨331088,531441,61,735509599058383449646,1180591620717411303424,false,98⟩,
  ⟨508235,531441,1,18064642228760328812600,18889465931478580854784,false,101⟩,
  ⟨55526,59049,7,1164085903415083407337249741,1237940039285380274899124224,false,119⟩,
  ⟨5225,177147,62,2176451453929702202,73786976294838206464,false,97⟩,
  ⟨64274,177147,23,3426830108016098690991,9444732965739290427392,false,105⟩,
  ⟨123323,531441,49,280536509010312341338644,1208925819614629174706176,false,115⟩,
  ⟨300470,531441,63,651847631659687741,1152921504606846976,false,85⟩,
  ⟨477617,531441,15,2172974110840130248952045,2417851639229258349412352,false,115⟩,
  ⟨24908,59049,64,15562506563367587713,36893488147419103232,false,98⟩,
  ⟨44591,59049,65,1825854976546611011545869,2417851639229258349412352,false,118⟩,
  ⟨11786,177147,23,41182213620368188272358292,618970019642690137449562112,false,121⟩,
  ⟨70835,4782969,66,18333744703797400055966959,1237940039285380274899124224,false,121⟩,
  ⟨1665158,4782969,67,52609915095897317507610,151115727451828646838272,true,109⟩,
  ⟨3259481,4782969,68,205963648493013732907401,302231454903657293676544,true,110⟩,
  ⟨602276,1594323,15,114171853972945709261297,302231454903657293676544,false,112⟩,
  ⟨1133717,1594323,45,107457836137082403576739,151115727451828646838272,true,102⟩,
  ⟨247982,531441,69,17628490664549866499941,37778931862957161709568,true,108⟩,
  ⟨425129,531441,10,120885871808809014945855,151115727451828646838272,true,112⟩,
  ⟨129884,1594323,17,393948692172015289269728,4835703278458516698824704,false,109⟩,
  ⟨661325,1594323,70,1958837680655782085492,4722366482869645213696,false,104⟩,
  ⟨1192766,4782969,7,1234858966292830351981068949,4951760157141521099596496896,false,121⟩,
  ⟨2787089,4782969,10,23083565482720032414772556111,39614081257132168796771975168,true,130⟩,
  ⟨4381412,4782969,68,8651795204901080611633,9444732965739290427392,false,105⟩,
  ⟨307031,531441,7,87304599041735982315128,151115727451828646838272,false,106⟩,
  ⟨484178,531441,71,2202824131077528500179441,2417851639229258349412352,false,108⟩,
  ⟨31469,531441,72,286345469394098330989811,4835703278458516698824704,false,123⟩,
  ⟨208616,531441,45,14830051267293780447380,37778931862957161709568,true,100⟩,
  ⟨385763,531441,73,1797195599376952045332292188,2475880078570760549798248448,false,123⟩,
  ⟨90518,4782969,2,5857037039411675399690422,309485009821345068724781056,true,113⟩,
  ⟨1684841,4782969,20,3406834593120625988790108,9671406556917033397649408,false,112⟩,
  ⟨3279164,4782969,1,108636352983197894596033420126,158456325028528675187087900672,false,124⟩,
  ⟨621959,1594323,10,58951553251310245332353,151115727451828646838272,true,112⟩,
  ⟨1153400,4782969,7,149262967332754492454839048,618970019642690137449562112,false,118⟩,
  ⟨2747723,4782969,3,22224144200853200308626380,38685626227668133590597632,false,117⟩,
  ⟨4342046,4782969,4,548739889740769450606654,604462909807314587353088,true,107⟩,
  ⟨267665,531441,10,152221682905423276209771,302231454903657293676544,true,113⟩,
  ⟨444812,1594323,74,2635057304235858063561,9444732965739290427392,false,100⟩,
  ⟨976253,1594323,5,5922100865176529789637317,9671406556917033397649408,false,115⟩,
  ⟨1507694,1594323,75,9145903050815540922187120,9671406556917033397649408,false,117⟩,
  ⟨149567,531441,76,1360946197940435375173075,4835703278458516698824704,false,120⟩,
  ⟨326714,531441,2,371605911344992617680999,604462909807314587353088,true,104⟩,
  ⟨503861,531441,6,573093547947430813465362,604462909807314587353088,true,112⟩,
  ⟨51152,59049,71,1997475775416560432,2305843009213693952,false,88⟩,
  ⟨18347,177147,77,1956391270834046790006,18889465931478580854784,false,104⟩,
  ⟨77396,177147,78,1007431630207548877,2305843009213693952,false,90⟩,
  ⟨136445,177147,2,3814029671395867761450531286,4951760157141521099596496896,true,117⟩,
  ⟨38030,177147,79,64883533100417781270831,302231454903657293676544,false,108⟩,
  ⟨97079,1594323,80,4711177995424337896190851,77371252455336267181195264,false,113⟩,
  ⟨628520,1594323,81,232708705753604331639,590295810358705651712,false,100⟩,
  ⟨1159961,1594323,82,27486334455883064461420,37778931862957161709568,false,116⟩,
  ⟨274226,531441,1,19961975735692551374485490,38685626227668133590597632,false,112⟩,
  ⟨451373,1594323,1,21904789652165730603124762,77371252455336267181195264,false,113⟩,
  ⟨982814,1594323,83,363885552499983365352,590295810358705651712,false,100⟩,
  ⟨1514255,1594323,84,560650822619551915923,590295810358705651712,false,100⟩,
  ⟨156128,531441,78,22197597475237998087932,75557863725914323419136,false,105⟩,
  ⟨333275,531441,85,2961472003158923285060,4722366482869645213696,false,90⟩,
  ⟨510422,531441,86,2214645587947007660,2305843009213693952,false,94⟩,
  ⟨57713,177147,87,96157036979971497950,295147905179352825856,false,94⟩,
  ⟨116762,177147,23,815958524595035798707164553,1237940039285380274899124224,false,122⟩,
  ⟨175811,177147,88,292922307099540048521,295147905179352825856,false,94⟩,
  ⟨1764,59049,1,144475888053290869972074,4835703278458516698824704,false,109⟩,
  ⟨21447,177147,89,17866790576912398643,147573952589676412928,false,101⟩,
  ⟨80496,177147,34,67058108106804536286,147573952589676412928,false,96⟩,
  ⟨139545,177147,20,116249425636696673928,147573952589676412928,false,96⟩,
  ⟨41130,531441,13,730963123631141927630,9444732965739290427392,false,105⟩,
  ⟨218277,1594323,90,20689106376235939929393,151115727451828646838272,true,111⟩,
  ⟨749718,4782969,91,48510986599659853738997153,309485009821345068724781056,false,128⟩,
  ⟨2344041,4782969,31,592471314609797695236682,1208925819614629174706176,false,106⟩,
  ⟨3938364,4782969,1,2038674611844452529777476106,2475880078570760549798248448,false,118⟩,
  ⟨1281159,1594323,92,948694724042617482981,1180591620717411303424,false,101⟩,
  ⟨395424,1594323,34,2342483922485778515297,9444732965739290427392,false,102⟩,
  ⟨926865,1594323,20,5490728244398875324427,9444732965739290427392,false,102⟩,
  ⟨1458306,1594323,33,8638972566311972133558,9444732965739290427392,false,102⟩,
  ⟨100179,177147,17,5341133692806522592022,9444732965739290427392,false,100⟩,
  ⟨159228,531441,93,2829792671573206467051,9444732965739290427392,false,99⟩,
  ⟨336375,531441,94,5978036993486303276181,9444732965739290427392,false,99⟩,
  ⟨513522,531441,9,1168164008371123210919986,1208925819614629174706176,false,115⟩,
  ⟨8325,177147,95,433461667586300781,9223372036854775808,true,107⟩,
  ⟨67374,1594323,10,209255519982363537669247391,4951760157141521099596496896,true,127⟩,
  ⟨598815,1594323,49,7094735103719853353632,18889465931478580854784,false,109⟩,
  ⟨1130256,4782969,80,18283484156649536132292943,77371252455336267181195264,false,113⟩,
  ⟨2724579,4782969,96,11018475410440406298172841,19342813113834066795298816,false,122⟩,
  ⟨4318902,4782969,10,69864319126873714253089798,77371252455336267181195264,true,121⟩,
  ⟨244521,1594323,97,45266812622433191793,295147905179352825856,false,99⟩,
  ⟨775962,1594323,68,9193564651661917893053,18889465931478580854784,true,106⟩,
  ⟨1307403,1594323,98,123920426363904892090516,151115727451828646838272,false,110⟩,
  ⟨421668,531441,99,1918427733418670904657588,2417851639229258349412352,false,106⟩,
  ⟨126423,531441,100,2246784463811521872767,9444732965739290427392,false,104⟩,
  ⟨303570,531441,101,42148662388473583452,73786976294838206464,false,96⟩,
  ⟨480717,531441,102,66744321153419652273,73786976294838206464,false,96⟩,
  ⟨28008,59049,103,35838708517905702474040,75557863725914323419136,false,102⟩,
  ⟨47691,531441,1,111092008902128939366779514,1237940039285380274899124224,false,117⟩,
  ⟨224838,531441,7,2045854252593446735676061,4835703278458516698824704,false,111⟩,
  ⟨401985,4782969,20,101604315150359786165312,1208925819614629174706176,false,109⟩,
  ⟨1996308,4782969,34,504579588355236177734038,1208925819614629174706176,false,109⟩,
  ⟨3590631,4782969,33,907554861560112569302763,1208925819614629174706176,false,109⟩,
  ⟨933426,1594323,104,172799858070301696793,295147905179352825856,false,110⟩,
  ⟨1464867,1594323,8,71088863479093257064537129,77371252455336267181195264,false,120⟩,
  ⟨106740,4782969,105,884056540999324732523523904,39614081257132168796771975168,true,117⟩,
  ⟨1701063,4782969,1,6879272604187848794651958,19342813113834066795298816,false,111⟩,
  ⟨3295386,4782969,80,106615015803726968478013711,154742504910672534362390528,false,114⟩,
  ⟨638181,1594323,106,1935652267501875463439278,4835703278458516698824704,false,106⟩,
  ⟨1169622,1594323,107,216525473652428041364,295147905179352825856,false,100⟩,
  ⟨283887,531441,108,10090447722135215850656,18889465931478580854784,true,93⟩,
  ⟨461034,531441,21,1048763927421530206010734,1208925819614629174706176,false,109⟩,
  ⟨165789,1594323,109,125712824026689851132064,1208925819614629174706176,false,105⟩,
  ⟨697230,1594323,110,528688097231566242700788,1208925819614629174706176,false,109⟩,
  ⟨1228671,1594323,17,15264372661230676119871721355,19807040628566084398385987584,false,121⟩,
  ⟨342936,531441,23,798836475171784647644068548,1237940039285380274899124224,false,122⟩,
  ⟨520083,531441,1,1211483154933578072610443290,1237940039285380274899124224,false,117⟩,
  ⟨14886,177147,65,3250870977599007771080459,38685626227668133590597632,false,122⟩,
  ⟨73935,1594323,111,1751961775190435362552,37778931862957161709568,false,105⟩,
  ⟨605376,4782969,5,78342493868538935154413639,618970019642690137449562112,false,121⟩,
  ⟨2199699,4782969,1,555987956541866499292189,1208925819614629174706176,false,107⟩,
  ⟨3794022,4782969,1,122747293407583090030197098,154742504910672534362390528,false,114⟩,
  ⟨1136817,1594323,112,26937916350495209835597,37778931862957161709568,false,105⟩,
  ⟨251082,531441,113,2284654414492632745494818,4835703278458516698824704,false,113⟩,
  ⟨428229,4782969,10,6927209790777134776479067,77371252455336267181195264,true,121⟩,
  ⟨2022552,4782969,23,127803231546442280612804,302231454903657293676544,false,110⟩,
  ⟨3616875,4782969,1,228547049847661378504986,302231454903657293676544,false,105⟩,
  ⟨959670,1594323,67,46572046857443493389837396,77371252455336267181195264,true,118⟩,
  ⟨1491111,1594323,114,70666469084526935986558,75557863725914323419136,false,104⟩,
  ⟨132984,531441,115,302513421486573925327909,1208925819614629174706176,false,107⟩,
  ⟨310131,531441,31,11558726773824721992034391978,19807040628566084398385987584,false,120⟩,
  ⟨487278,1594323,1,2955903914390204555907406,9671406556917033397649408,false,110⟩,
  ⟨1018719,1594323,116,3089853050014607844228685,4835703278458516698824704,false,116⟩,
  ⟨1550160,1594323,53,2407298121131066066177827024,2475880078570760549798248448,false,117⟩,
  ⟨34569,1594323,34,1638297285543480023397,75557863725914323419136,false,105⟩,
  ⟨566010,1594323,33,26824251860848254496442,75557863725914323419136,false,105⟩,
  ⟨1097451,1594323,20,52010206436153028969487,75557863725914323419136,false,105⟩,
  ⟨211716,531441,9,963227085821926865383563,2417851639229258349412352,false,116⟩,
  ⟨388863,531441,117,55286801007239989016282,75557863725914323419136,true,105⟩,
  ⟨93618,1594323,118,4436736682799566075957,75557863725914323419136,false,123⟩,
  ⟨625059,1594323,20,7405672814526085137250,18889465931478580854784,false,103⟩,
  ⟨1156500,1594323,119,214096272786754355554,295147905179352825856,false,101⟩,
  ⟨270765,4782969,7,4277351624855941411212,75557863725914323419136,false,105⟩,
  ⟨1865088,4782969,53,942825798405142908296264,2417851639229258349412352,false,107⟩,
  ⟨3459411,4782969,1,218597043101861961429215,302231454903657293676544,false,105⟩,
  ⟨802206,4782969,103,50690679266496798275579,302231454903657293676544,false,104⟩,
  ⟨2396529,4782969,10,37858624391928974041939,75557863725914323419136,true,111⟩,
  ⟨3990852,4782969,80,2017426526951479952479531,2417851639229258349412352,false,108⟩,
  ⟨1333647,1594323,120,3950247751573585823733,4722366482869645213696,false,114⟩,
  ⟨447912,531441,121,32605245029892222553069443,38685626227668133590597632,false,120⟩,
  ⟨152667,177147,122,508723318128913040286,590295810358705651712,false,101⟩,
  ⟨54252,177147,123,2824706269733835250,9223372036854775808,true,108⟩,
  ⟨113301,177147,124,5899163615352093852,9223372036854775808,true,108⟩,
  ⟨172350,177147,125,8973620960970352455,9223372036854775808,true,108⟩,
  ⟨3951,531441,27,1123527810686390199082,151115727451828646838272,false,111⟩,
  ⟨181098,531441,126,25144256328757782785,73786976294838206464,false,97⟩,
  ⟨358245,531441,127,25466836527976372022814,37778931862957161709568,false,102⟩,
  ⟨63000,177147,1,27516156202326384406174228,77371252455336267181195264,false,113⟩,
  ⟨122049,531441,1,69409601155518845659599,302231454903657293676544,false,105⟩,
  ⟨299196,531441,128,5317294358023060735993,9444732965739290427392,false,106⟩,
  ⟨476343,531441,23,270897237757957041443961,302231454903657293676544,false,110⟩,
  ⟨23634,59049,1,7741908409188743774443414,19342813113834066795298816,false,111⟩,
  ⟨43317,177147,129,591229699186115251647493,2417851639229258349412352,false,104⟩,
  ⟨102366,177147,68,44709767859067777113122167,77371252455336267181195264,true,118⟩,
  ⟨161415,177147,10,4302989828135978160003,4722366482869645213696,true,107⟩,
  ⟨10512,19683,130,40353580019571042160666,75557863725914323419136,false,101⟩,
  ⟨17073,19683,131,65539534594875816633711,75557863725914323419136,false,101⟩,
  ⟨6138,6561,132,269656489975370702,288230376151711744,true,95⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover851_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.leaf 1) (.split (.split (.leaf 2) (.split (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.leaf 6) (.split (.leaf 7) (.leaf 8) (.leaf 9))) (.split (.leaf 10) (.leaf 11) (.leaf 12))) (.split (.leaf 13) (.leaf 14) (.split (.leaf 15) (.split (.leaf 16) (.leaf 17) (.leaf 18)) (.split (.leaf 19) (.leaf 20) (.leaf 21)))) (.split (.leaf 22) (.leaf 23) (.leaf 24)))) (.split (.leaf 25) (.split (.leaf 26) (.leaf 27) (.leaf 28)) (.leaf 29)) (.split (.leaf 30) (.leaf 31) (.leaf 32))) (.split (.split (.split (.leaf 33) (.split (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.leaf 37) (.split (.leaf 38) (.leaf 39) (.leaf 40))) (.split (.leaf 41) (.leaf 42) (.leaf 43))) (.leaf 44) (.split (.split (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.split (.leaf 48) (.leaf 49) (.leaf 50)) (.split (.leaf 51) (.leaf 52) (.leaf 53))) (.split (.leaf 54) (.leaf 55) (.leaf 56)) (.split (.leaf 57) (.leaf 58) (.leaf 59)))) (.split (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.leaf 63) (.split (.leaf 64) (.split (.leaf 65) (.leaf 66) (.leaf 67)) (.split (.split (.split (.leaf 68) (.leaf 69) (.leaf 70)) (.leaf 71) (.leaf 72)) (.split (.leaf 73) (.split (.leaf 74) (.leaf 75) (.leaf 76)) (.leaf 77)) (.split (.leaf 78) (.split (.leaf 79) (.leaf 80) (.leaf 81)) (.leaf 82))))) (.split (.split (.split (.leaf 83) (.leaf 84) (.leaf 85)) (.leaf 86) (.leaf 87)) (.split (.split (.leaf 88) (.leaf 89) (.split (.leaf 90) (.leaf 91) (.leaf 92))) (.leaf 93) (.split (.leaf 94) (.leaf 95) (.leaf 96))) (.leaf 97))) (.split (.split (.split (.leaf 98) (.leaf 99) (.split (.leaf 100) (.leaf 101) (.leaf 102))) (.leaf 103) (.leaf 104)) (.split (.split (.leaf 105) (.split (.split (.split (.leaf 106) (.leaf 107) (.leaf 108)) (.leaf 109) (.leaf 110)) (.leaf 111) (.leaf 112)) (.split (.split (.leaf 113) (.leaf 114) (.split (.leaf 115) (.leaf 116) (.leaf 117))) (.leaf 118) (.leaf 119))) (.split (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.split (.split (.split (.leaf 123) (.leaf 124) (.leaf 125)) (.leaf 126) (.split (.leaf 127) (.leaf 128) (.leaf 129))) (.leaf 130) (.split (.leaf 131) (.leaf 132) (.leaf 133))) (.split (.leaf 134) (.leaf 135) (.leaf 136))) (.leaf 137)) (.split (.split (.leaf 138) (.leaf 139) (.leaf 140)) (.split (.leaf 141) (.split (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.leaf 145) (.split (.leaf 146) (.leaf 147) (.leaf 148))) (.split (.leaf 149) (.leaf 150) (.leaf 151))) (.split (.leaf 152) (.leaf 153) (.leaf 154)))))
theorem sector851_2187 : Span 851 2187 := section_paid cover851_2187 paths (by decide +kernel)
private def cover1764_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 155) (.split (.leaf 156) (.leaf 157) (.leaf 158)) (.split (.split (.leaf 159) (.split (.leaf 160) (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.leaf 164)) (.split (.leaf 165) (.leaf 166) (.leaf 167))) (.leaf 168) (.split (.leaf 169) (.leaf 170) (.leaf 171)))) (.split (.split (.leaf 172) (.split (.split (.leaf 173) (.leaf 174) (.split (.leaf 175) (.leaf 176) (.leaf 177))) (.split (.leaf 178) (.leaf 179) (.leaf 180)) (.leaf 181)) (.split (.leaf 182) (.leaf 183) (.leaf 184))) (.leaf 185) (.split (.split (.leaf 186) (.leaf 187) (.split (.split (.leaf 188) (.leaf 189) (.leaf 190)) (.leaf 191) (.leaf 192))) (.split (.split (.split (.leaf 193) (.leaf 194) (.leaf 195)) (.leaf 196) (.leaf 197)) (.leaf 198) (.leaf 199)) (.split (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203) (.leaf 204)))) (.split (.split (.leaf 205) (.split (.split (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.leaf 210)) (.leaf 211) (.split (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.leaf 215) (.leaf 216))) (.split (.leaf 217) (.leaf 218) (.split (.leaf 219) (.leaf 220) (.leaf 221)))) (.split (.split (.split (.leaf 222) (.leaf 223) (.leaf 224)) (.leaf 225) (.leaf 226)) (.split (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.split (.split (.leaf 230) (.leaf 231) (.leaf 232)) (.split (.leaf 233) (.leaf 234) (.leaf 235)) (.leaf 236)) (.leaf 237)) (.leaf 238)) (.split (.leaf 239) (.leaf 240) (.leaf 241)))) (.split (.split (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.split (.leaf 246) (.leaf 247) (.leaf 248))) (.leaf 249) (.split (.leaf 250) (.leaf 251) (.leaf 252))) (.leaf 253) (.leaf 254)) (.leaf 255))
theorem sector1764_2187 : Span 1764 2187 := section_paid cover1764_2187 paths (by decide +kernel)
#print axioms sector851_2187
end CollatzConjecture.Row314Shared32DirectPage0724
