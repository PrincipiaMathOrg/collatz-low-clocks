import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C11
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C43
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Common34C68
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F24
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F43
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet042
import Collatz.Community.Ledger.Row314Exact30ComplementWallet102
import Collatz.Community.Ledger.Row314Exact30ComplementWallet183
import Collatz.Community.Ledger.Row314Exact30PositiveWallet015
import Collatz.Community.Ledger.Row314Exact30PositiveWallet017
import Collatz.Community.Ledger.Row314Exact30PositiveWallet022
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry022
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
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314Shared32DirectPage0263
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p1 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p2 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p3 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p4 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p5 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p6 : Price := ⟨(26846026850098,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet717 k⟩
private def p7 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p8 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p9 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p10 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p11 : Price := ⟨(9398276683775794,40532396646334464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray415 k⟩
private def p12 : Price := ⟨(1781573266,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry520 k⟩
private def p13 : Price := ⟨(16277087890,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry301 k⟩
private def p14 : Price := ⟨(11445249682,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2204 k⟩
private def p15 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p16 : Price := ⟨(127409366674,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry521 k⟩
private def p17 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p18 : Price := ⟨(25940764306,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry298 k⟩
private def p19 : Price := ⟨(524448658,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1693 k⟩
private def p20 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p21 : Price := ⟨(196116274,1358954496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet124 k⟩
private def p22 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p23 : Price := ⟨(485582482,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry99 k⟩
private def p24 : Price := ⟨(938567314,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry201 k⟩
private def p25 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p26 : Price := ⟨(39477003922,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry10 k⟩
private def p27 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p28 : Price := ⟨(48711914290,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet162 k⟩
private def p29 : Price := ⟨(126021325618,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet161 k⟩
private def p30 : Price := ⟨(203330736946,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet160 k⟩
private def p31 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p32 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p33 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p34 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p35 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p36 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p37 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p38 : Price := ⟨(5255340850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet493 k⟩
private def p39 : Price := ⟨(9324701074,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry203 k⟩
private def p40 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p41 : Price := ⟨(1430746619698,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet76 k⟩
private def p42 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p43 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p44 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p45 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p46 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p47 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p48 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p49 : Price := ⟨(12143404306,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry956 k⟩
private def p50 : Price := ⟨(301291573042,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet105 k⟩
private def p51 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p52 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p53 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p54 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p55 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p56 : Price := ⟨(27444333970,220150628352),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1894 k⟩
private def p57 : Price := ⟨(100827876754,220150628352),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry29 k⟩
private def p58 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p59 : Price := ⟨(9113725522,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry373 k⟩
private def p60 : Price := ⟨(93216514473010,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet840 k⟩
private def p61 : Price := ⟨(38137804498,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry510 k⟩
private def p62 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p63 : Price := ⟨(105254471314,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry574 k⟩
private def p64 : Price := ⟨(67756061458,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1680 k⟩
private def p65 : Price := ⟨(47272412818,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2411 k⟩
private def p66 : Price := ⟨(4647920914,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry376 k⟩
private def p67 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p68 : Price := ⟨(4704077458,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry30 k⟩
private def p69 : Price := ⟨(1080198802,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry29 k⟩
private def p70 : Price := ⟨(8395933330,195689447424),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray543 k⟩
private def p71 : Price := ⟨(5308057234,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry237 k⟩
private def p72 : Price := ⟨(3523825720442674,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet841 k⟩
private def p73 : Price := ⟨(485159042098,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet248 k⟩
private def p74 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p75 : Price := ⟨(3952834642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry423 k⟩
private def p76 : Price := ⟨(17750509714,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry198 k⟩
private def p77 : Price := ⟨(1926653842,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry28 k⟩
private def p78 : Price := ⟨(3564095122,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1394 k⟩
private def p79 : Price := ⟨(10811852434,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1393 k⟩
private def p80 : Price := ⟨(20475528850,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry382 k⟩
private def p81 : Price := ⟨(7059611026,82556485632),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2463 k⟩
private def p82 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p83 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p84 : Price := ⟨(27723286162,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1395 k⟩
private def p85 : Price := ⟨(9231228946,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1396 k⟩
private def p86 : Price := ⟨(787572370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry98 k⟩
private def p87 : Price := ⟨(334587538,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry321 k⟩
private def p88 : Price := ⟨(38222258194,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1692 k⟩
private def p89 : Price := ⟨(13227771538,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry381 k⟩
private def p90 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p91 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p92 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p93 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p94 : Price := ⟨(27644361778,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1399 k⟩
private def p95 : Price := ⟨(15766558354,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry614 k⟩
private def p96 : Price := ⟨(2864618283826,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet838 k⟩
private def p97 : Price := ⟨(177774932579122,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet835 k⟩
private def p98 : Price := ⟨(98610095379250,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet837 k⟩
private def p99 : Price := ⟨(19445258179378,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet836 k⟩
private def p100 : Price := ⟨(33455322514,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry399 k⟩
private def p101 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p102 : Price := ⟨(4057777810,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry218 k⟩
private def p103 : Price := ⟨(58232040850,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1869 k⟩
private def p104 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p105 : Price := ⟨(4845318706,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet221 k⟩
private def p106 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p107 : Price := ⟨(1146843154,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry323 k⟩
private def p108 : Price := ⟨(418242331954,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet624 k⟩
private def p109 : Price := ⟨(536207413042,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet776 k⟩
private def p110 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p111 : Price := ⟨(136046012050,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1388 k⟩
private def p112 : Price := ⟨(87836003218,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1389 k⟩
private def p113 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p114 : Price := ⟨(126490708882,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1155 k⟩
private def p115 : Price := ⟨(278866070578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet191 k⟩
private def p116 : Price := ⟨(25917932818,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1022 k⟩
private def p117 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p118 : Price := ⟨(101322818866,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet205 k⟩
private def p119 : Price := ⟨(5843611090,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry453 k⟩
private def p120 : Price := ⟨(4110099160914226,5066549580791808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray361 k⟩
private def p121 : Price := ⟨(91069353874,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry484 k⟩
private def p122 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p123 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p124 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def p125 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p126 : Price := ⟨(109586517778,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1082 k⟩
private def p127 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p128 : Price := ⟨(5327435390770,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet371 k⟩
private def p129 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p130 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p131 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p132 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p133 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p134 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p135 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p136 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p137 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p138 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p139 : Price := ⟨(9028709595442,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet429 k⟩
private def p140 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p141 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p142 : Price := ⟨(41780242,150994944),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry158 k⟩
private def p143 : Price := ⟨(46925994490930,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4401 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141, p142, p143]
private def entries : Array Entry := #[
  ⟨1652,59049,0,8456491585877215014976,302231454903657293676544,false,105⟩,
  ⟨21335,177147,1,72800206591397541938096,604462909807314587353088,false,97⟩,
  ⟨80384,177147,2,274287843193835737722459,604462909807314587353088,false,97⟩,
  ⟨139433,4782969,3,72176902416501408579406656,2475880078570760549798248448,false,125⟩,
  ⟨1733756,4782969,4,56091891371255516157009266,154742504910672534362390528,false,116⟩,
  ⟨3328079,4782969,5,26918181585369923569451481,38685626227668133590597632,false,119⟩,
  ⟨670874,1594323,6,2034812630416193507169857,4835703278458516698824704,false,123⟩,
  ⟨1202315,4782969,7,607785620539283178907452,2417851639229258349412352,false,116⟩,
  ⟨2796638,4782969,8,44179255217157373813902,75557863725914323419136,true,101⟩,
  ⟨4390961,4782969,9,71029974827481239845835578,77371252455336267181195264,false,113⟩,
  ⟨316580,531441,10,11522542822438277555839079,19342813113834066795298816,false,111⟩,
  ⟨493727,531441,11,17137667840687084027,18446744073709551616,false,116⟩,
  ⟨41018,531441,12,728972667320539620831,9444732965739290427392,true,102⟩,
  ⟨218165,531441,4,1985135098487621852140380,4835703278458516698824704,false,111⟩,
  ⟨395312,531441,13,7025461311146733239092,9444732965739290427392,true,102⟩,
  ⟨100067,531441,14,1778387441291571890541,9444732965739290427392,true,102⟩,
  ⟨277214,1594323,15,1642210587734889566557,9444732965739290427392,false,100⟩,
  ⟨808655,1594323,16,4790454909647986375687,9444732965739290427392,true,102⟩,
  ⟨1340096,1594323,17,2032307003279637295313549,2417851639229258349412352,false,115⟩,
  ⟨454361,531441,18,8074876085117765508802,9444732965739290427392,true,102⟩,
  ⟨159116,177147,19,1035572100315895078,1152921504606846976,false,88⟩,
  ⟨8213,177147,20,896805639529605283108342,19342813113834066795298816,false,123⟩,
  ⟨67262,531441,21,4781516934119549185030,37778931862957161709568,false,99⟩,
  ⟨244409,1594323,22,741311753462269287319625,4835703278458516698824704,false,109⟩,
  ⟨775850,1594323,23,147075802892610928349658,302231454903657293676544,false,102⟩,
  ⟨1307291,1594323,24,247819621193830026241839,302231454903657293676544,false,102⟩,
  ⟨421556,1594323,25,2618597617122176633674274908,9903520314283042199192993792,false,125⟩,
  ⟨952997,1594323,26,44105731362227529536,73786976294838206464,false,97⟩,
  ⟨1484438,1594323,27,1125603575843612235490239,1208925819614629174706176,true,108⟩,
  ⟨126311,531441,28,17958352060007356527744,75557863725914323419136,false,109⟩,
  ⟨303458,531441,29,43144306635312131000789,75557863725914323419136,false,109⟩,
  ⟨480605,531441,30,68330261210616905473834,75557863725914323419136,false,109⟩,
  ⟨27896,531441,31,1015335698874093123824986,19342813113834066795298816,false,116⟩,
  ⟨205043,531441,32,116608438596126802951946,302231454903657293676544,false,104⟩,
  ⟨382190,1594323,33,4636848147143379218008065,19342813113834066795298816,true,117⟩,
  ⟨913631,1594323,34,22168905036842802966214954,38685626227668133590597632,false,112⟩,
  ⟨1445072,4782969,35,5844018963233141249402273,19342813113834066795298816,false,110⟩,
  ⟨3039395,4782969,36,1573327786817428929856259559,2475880078570760549798248448,false,125⟩,
  ⟨4633718,4782969,17,585600865805912055612548,604462909807314587353088,false,113⟩,
  ⟨86945,177147,35,296675358371884426142952,604462909807314587353088,false,105⟩,
  ⟨145994,531441,37,10627477226118882601116051,38685626227668133590597632,true,120⟩,
  ⟨323141,531441,38,45942746032568217053350,75557863725914323419136,false,108⟩,
  ⟨500288,1594323,39,740923964665343661732,2361183241434822606848,false,99⟩,
  ⟨1031729,1594323,40,400552111674128561344597018,618970019642690137449562112,true,114⟩,
  ⟨1563170,1594323,37,18520369004975136530388,18889465931478580854784,true,109⟩,
  ⟨47579,59049,25,63838722708049348114531313912,79228162514264337593543950336,false,128⟩,
  ⟨14774,1594323,41,1433961000201922944501242,154742504910672534362390528,false,127⟩,
  ⟨546215,1594323,42,53014795970426101065296570,154742504910672534362390528,true,117⟩,
  ⟨1077656,1594323,43,3268613466895321224565440,4835703278458516698824704,true,115⟩,
  ⟨191921,531441,44,109145933536777240145117,302231454903657293676544,true,100⟩,
  ⟨369068,531441,8,13432944117631765634387110,19342813113834066795298816,true,109⟩,
  ⟨73823,177147,45,7871885250493345290686,18889465931478580854784,false,106⟩,
  ⟨132872,1594323,46,1574263766035504323216,18889465931478580854784,false,105⟩,
  ⟨664313,1594323,47,125932038557787167063644,302231454903657293676544,false,111⟩,
  ⟨1195754,1594323,48,226675856859006264955826,302231454903657293676544,false,113⟩,
  ⟨310019,531441,49,1345126946036707347,2305843009213693952,false,94⟩,
  ⟨487166,1594323,15,2955224505302852301853150,9671406556917033397649408,false,110⟩,
  ⟨1018607,4782969,50,514918890911821952866926,2417851639229258349412352,false,117⟩,
  ⟨2612930,4782969,15,1352570303817292529668487218,2475880078570760549798248448,false,118⟩,
  ⟨4207253,4782969,51,68058239479402480612538603,77371252455336267181195264,false,120⟩,
  ⟨1550048,4782969,0,100296841350195995380831666,309485009821345068724781056,false,115⟩,
  ⟨3144371,4782969,40,50864627822661087905606371,77371252455336267181195264,true,111⟩,
  ⟨4738694,4782969,8,299433770733488972523453,302231454903657293676544,true,103⟩,
  ⟨34457,177147,52,3674226154609216211845,18889465931478580854784,false,103⟩,
  ⟨93506,531441,52,850834329466488305502424,4835703278458516698824704,false,111⟩,
  ⟨270653,531441,53,19701883378287950974219254,38685626227668133590597632,false,114⟩,
  ⟨447800,531441,4,32597092120843995504418465,38685626227668133590597632,false,114⟩,
  ⟨152555,531441,15,21689604589682137931158,75557863725914323419136,false,103⟩,
  ⟨329702,531441,34,5859444895623364050524,9444732965739290427392,false,100⟩,
  ⟨506849,531441,54,9007689217536460859655,9444732965739290427392,false,105⟩,
  ⟨54140,1594323,55,641450633616808972362,18889465931478580854784,false,111⟩,
  ⟨585581,1594323,56,27751757109772010362497,75557863725914323419136,false,101⟩,
  ⟨1117022,1594323,57,52937711685076784835542,75557863725914323419136,false,101⟩,
  ⟨231287,4782969,37,14965583498220194539018355,309485009821345068724781056,true,123⟩,
  ⟨1825610,4782969,45,29531813359667137695153305,77371252455336267181195264,false,118⟩,
  ⟨3419933,4782969,15,55322230844779226755551727,77371252455336267181195264,false,113⟩,
  ⟨762728,4782969,58,197411227246811919811537039,1237940039285380274899124224,false,121⟩,
  ⟨2357051,4782969,37,305028953504302672388955343,618970019642690137449562112,true,124⟩,
  ⟨3951374,4782969,8,2045409173540797539488569814,2475880078570760549798248448,true,116⟩,
  ⟨1294169,1594323,59,61333029876845042993224,75557863725914323419136,true,108⟩,
  ⟨408434,1594323,33,4955248363008960564432728,19342813113834066795298816,true,117⟩,
  ⟨939875,1594323,15,5838260599954935208720554974,9903520314283042199192993792,false,120⟩,
  ⟨1471316,1594323,40,35700914211130010189263843,38685626227668133590597632,true,110⟩,
  ⟨113189,177147,4,12359213410690533754396530,19342813113834066795298816,false,113⟩,
  ⟨172238,177147,53,18806817781968556019496135,19342813113834066795298816,false,113⟩,
  ⟨3839,59049,60,18739937949086722,288230376151711744,false,102⟩,
  ⟨23522,177147,34,321050846602988418979732,2417851639229258349412352,false,108⟩,
  ⟨82571,1594323,61,7826398562588480570257,151115727451828646838272,false,109⟩,
  ⟨614012,4782969,62,4966255591526231852061777,38685626227668133590597632,false,119⟩,
  ⟨2208335,4782969,37,142891714672658211058087695,309485009821345068724781056,true,123⟩,
  ⟨3802658,14348907,63,20023875700936406844049,75557863725914323419136,false,107⟩,
  ⟨8585627,14348907,64,90419660552482362634189,151115727451828646838272,false,110⟩,
  ⟨13368596,14348907,65,70395784851545955790140,75557863725914323419136,false,107⟩,
  ⟨1145453,1594323,66,868561734910460627699500,1208925819614629174706176,false,109⟩,
  ⟨259718,531441,67,1181617677413999850509838,2417851639229258349412352,false,108⟩,
  ⟨436865,531441,46,496892055955938158411824,604462909807314587353088,false,110⟩,
  ⟨141620,177147,27,3865903878844987970509231,4835703278458516698824704,true,110⟩,
  ⟨43205,531441,68,95979985146414824222,1180591620717411303424,false,96⟩,
  ⟨220352,531441,69,489510525385551925364,1180591620717411303424,false,96⟩,
  ⟨397499,531441,35,28935489638389810020534737,38685626227668133590597632,false,111⟩,
  ⟨102254,531441,70,14197301993299616121,73786976294838206464,false,94⟩,
  ⟨279401,531441,71,620687372131930959077,1180591620717411303424,false,96⟩,
  ⟨456548,531441,72,15847154880797938440,18446744073709551616,false,111⟩,
  ⟨161303,177147,73,2150002071835037349902,2361183241434822606848,false,107⟩,
  ⟨10400,177147,74,8871920323662431975988,151115727451828646838272,false,103⟩,
  ⟨69449,177147,15,30332840690827254232099222,77371252455336267181195264,false,113⟩,
  ⟨128498,531441,75,36538579541627176622719,151115727451828646838272,false,103⟩,
  ⟨305645,531441,76,10863811086529590696101,18889465931478580854784,false,104⟩,
  ⟨482792,531441,77,2145037466294473039295,2361183241434822606848,false,100⟩,
  ⟨30083,59049,78,37591635801560959411,73786976294838206464,false,94⟩,
  ⟨49766,59049,79,62187294566507028232,73786976294838206464,false,94⟩,
  ⟨16961,59049,80,21194529958263580196,73786976294838206464,false,94⟩,
  ⟨36644,1594323,9,3473270611301235599607,151115727451828646838272,false,104⟩,
  ⟨568085,1594323,81,1682661867559712017053,4722366482869645213696,false,94⟩,
  ⟨1099526,1594323,15,54639769111767460605743393258,79228162514264337593543950336,false,123⟩,
  ⟨213791,531441,82,15197930246128313936228,37778931862957161709568,false,102⟩,
  ⟨390938,531441,83,14228944657295719000448841,19342813113834066795298816,false,119⟩,
  ⟨95693,177147,84,39859055006015951827,73786976294838206464,false,94⟩,
  ⟨154742,531441,85,335701634223760524,1152921504606846976,false,89⟩,
  ⟨331889,1594323,15,1006645266683587076006859,4835703278458516698824704,false,109⟩,
  ⟨863330,1594323,86,1309273179751546321140874,2417851639229258349412352,false,105⟩,
  ⟨1394771,1594323,87,2115223726161299104278325,2417851639229258349412352,false,105⟩,
  ⟨509036,531441,88,1104315970628325174,1152921504606846976,false,89⟩,
  ⟨56327,59049,89,70385847488155717839,73786976294838206464,false,94⟩,
  ⟨6026,531441,90,13708447450633734860200,1208925819614629174706176,false,104⟩,
  ⟨183173,531441,91,416683720655510126428925,1208925819614629174706176,false,104⟩,
  ⟨360320,531441,92,204914748465096629499405,302231454903657293676544,false,109⟩,
  ⟨65075,1594323,93,12336128209910488781926,302231454903657293676544,false,102⟩,
  ⟨596516,1594323,94,7067496656945599167131,18889465931478580854784,true,106⟩,
  ⟨1127957,1594323,95,427647529624697369132577,604462909807314587353088,false,110⟩,
  ⟨242222,531441,96,8407727229672275649,18446744073709551616,false,104⟩,
  ⟨419369,1594323,97,9704427947272528569,36893488147419103232,false,108⟩,
  ⟨950810,1594323,98,22002257329745562980,36893488147419103232,false,108⟩,
  ⟨1482251,1594323,99,34300086712218597391,36893488147419103232,false,108⟩,
  ⟨124124,531441,100,1102963396825070296507,4722366482869645213696,false,104⟩,
  ⟨301271,531441,101,171333475698023596868685,302231454903657293676544,false,98⟩,
  ⟨478418,1594323,36,362769725332323593014489,1208925819614629174706176,false,114⟩,
  ⟨1009859,1594323,102,382872499268599992291605,604462909807314587353088,false,104⟩,
  ⟨1541300,4782969,67,3116587391312203669738510,9671406556917033397649408,false,110⟩,
  ⟨3135623,4782969,15,50723116615609718418305922,77371252455336267181195264,false,113⟩,
  ⟨4729946,4782969,15,612108272805774459829634674,618970019642690137449562112,false,116⟩,
  ⟨25709,1594323,8,77977970408974815601565,4835703278458516698824704,true,107⟩,
  ⟨557150,1594323,55,3379758126456960763752922,9671406556917033397649408,false,120⟩,
  ⟨1088591,1594323,39,1650890078023992974075684,2417851639229258349412352,false,109⟩,
  ⟨202856,1594323,103,150214437178257650803,1180591620717411303424,false,101⟩,
  ⟨734297,1594323,39,2174979909669579007780,4722366482869645213696,false,100⟩,
  ⟨1265738,4782969,37,2559387013547436313495329,9671406556917033397649408,true,118⟩,
  ⟨2860061,4782969,40,2891594599593223723022531,4835703278458516698824704,true,107⟩,
  ⟨4454384,4782969,37,9223159178061269584481187329,9903520314283042199192993792,true,128⟩,
  ⟨380003,1594323,37,1152578698955311859784833,4835703278458516698824704,true,117⟩,
  ⟨911444,1594323,104,353853413347176630535640153,618970019642690137449562112,false,115⟩,
  ⟨1442885,4782969,54,46681396102339445251569463,154742504910672534362390528,false,119⟩,
  ⟨3037208,4782969,15,49131115536281811686183146,77371252455336267181195264,false,113⟩,
  ⟨4631531,4782969,34,149843066042787801493163148,154742504910672534362390528,false,114⟩,
  ⟨84758,177147,77,72303213328133715834029,151115727451828646838272,false,106⟩,
  ⟨143807,531441,8,10222926873228605398342,37778931862957161709568,true,100⟩,
  ⟨320954,1594323,105,121684822191365294052619,604462909807314587353088,true,104⟩,
  ⟨852395,1594323,41,20683037362803423349566856,38685626227668133590597632,false,125⟩,
  ⟨1383836,4782969,45,11192748701786489293255289,38685626227668133590597632,false,117⟩,
  ⟨2978159,4782969,20,192703659554740270587636286,309485009821345068724781056,false,127⟩,
  ⟨4572482,4782969,15,36983166186898578353653711,38685626227668133590597632,false,112⟩,
  ⟨498101,531441,106,1133084206353068155884437,1208925819614629174706176,false,115⟩,
  ⟨45392,59049,0,59476900701789209400274917,77371252455336267181195264,false,113⟩,
  ⟨12587,177147,107,167774165445309729338,2361183241434822606848,false,98⟩,
  ⟨71636,531441,108,5092454644925780968647,37778931862957161709568,true,111⟩,
  ⟨248783,531441,109,1105339495786135512823,2361183241434822606848,false,109⟩,
  ⟨425930,531441,110,3875636380189511096536883,4835703278458516698824704,false,114⟩,
  ⟨130685,531441,15,297283639705917121519602,1208925819614629174706176,false,107⟩,
  ⟨307832,531441,111,1367693189278893580250,2361183241434822606848,false,102⟩,
  ⟨484979,531441,75,1077377134878583891266,1180591620717411303424,false,96⟩,
  ⟨32270,177147,112,430127858938067796766,2361183241434822606848,false,102⟩,
  ⟨91319,531441,37,26589898111196463083230067,154742504910672534362390528,true,122⟩,
  ⟨268466,531441,52,2442835408794395037625672,4835703278458516698824704,false,111⟩,
  ⟨445613,1594323,15,675789416935650100650120,2417851639229258349412352,false,108⟩,
  ⟨977054,4782969,25,3951306568921074356766867,19342813113834066795298816,false,116⟩,
  ⟨2571377,4782969,34,10398910940199096621866441,19342813113834066795298816,false,111⟩,
  ⟨4165700,4782969,113,539088489967267804382914670,618970019642690137449562112,false,115⟩,
  ⟨1508495,4782969,40,6100508026013748445133402,19342813113834066795298816,true,109⟩,
  ⟨3102818,4782969,15,205588273517228371316457701039,316912650057057350374175801344,false,125⟩,
  ⟨4697141,4782969,37,4748929192142448243833120,4835703278458516698824704,true,117⟩,
  ⟨150368,177147,45,262701058607627134740973428,309485009821345068724781056,false,120⟩,
  ⟨51953,177147,15,1418202219378331369869551,4835703278458516698824704,false,109⟩,
  ⟨111002,177147,114,1479542632909100066476,2361183241434822606848,false,102⟩,
  ⟨170051,177147,115,1160501101254335625604835,1208925819614629174706176,false,115⟩,
  ⟨19148,59049,8,802869676425805567565048022,2475880078570760549798248448,true,116⟩,
  ⟨38831,177147,15,135680252995782701458158980,618970019642690137449562112,false,116⟩,
  ⟨97880,531441,116,27832323639052686681424,151115727451828646838272,true,109⟩,
  ⟨275027,1594323,37,6673427864717844106881293,38685626227668133590597632,true,120⟩,
  ⟨806468,4782969,52,208732123810921478795523034,1237940039285380274899124224,false,119⟩,
  ⟨2400791,4782969,117,19418087611647340742559366,38685626227668133590597632,false,119⟩,
  ⟨3995114,4782969,118,8272203866676066629826195927,9903520314283042199192993792,false,128⟩,
  ⟨1337909,1594323,15,8310744409556462890823591562,9903520314283042199192993792,false,120⟩,
  ⟨452174,1594323,37,702197169849804306151319455,2475880078570760549798248448,true,126⟩,
  ⟨983615,1594323,52,23867039521459236813813574,38685626227668133590597632,false,114⟩,
  ⟨1515056,1594323,34,73524496528030562688025130,77371252455336267181195264,false,113⟩,
  ⟨156929,531441,3,713967360361427247948608,2417851639229258349412352,false,115⟩,
  ⟨334076,1594323,119,31664956391066250647626,151115727451828646838272,false,108⟩,
  ⟨865517,1594323,52,168011500629352037567932216,309485009821345068724781056,false,117⟩,
  ⟨1396958,1594323,120,258610888070869821366,295147905179352825856,true,117⟩,
  ⟨511223,1594323,121,94639829637896029224,295147905179352825856,true,102⟩,
  ⟨1042664,4782969,15,2108320041071196072727050,9671406556917033397649408,false,110⟩,
  ⟨2636987,4782969,122,1333030556677551801319213,2417851639229258349412352,true,109⟩,
  ⟨4231310,4782969,123,2138981103087304584456663,2417851639229258349412352,true,109⟩,
  ⟨1574105,1594323,37,305560393883283179223390463,309485009821345068724781056,true,123⟩,
  ⟨58514,177147,15,6389209363210883508932946,19342813113834066795298816,false,111⟩,
  ⟨117563,177147,118,1566993864073352755619,2361183241434822606848,false,106⟩,
  ⟨176612,177147,124,4708109889103253915803,4722366482869645213696,false,99⟩,
  ⟨750,177147,122,5119693798514562268017,1208925819614629174706176,true,108⟩,
  ⟨59799,177147,125,408094967003390953836742,1208925819614629174706176,true,108⟩,
  ⟨118848,177147,123,811070240208267345405467,1208925819614629174706176,true,108⟩,
  ⟨20433,59049,126,1634118572657890931143,4722366482869645213696,true,106⟩,
  ⟨40116,59049,127,51331851737831029371344,75557863725914323419136,true,108⟩,
  ⟨7311,59049,128,73087974835857332679,590295810358705651712,false,109⟩,
  ⟨26994,59049,15,282961636182380650954590620,618970019642690137449562112,false,116⟩,
  ⟨46677,177147,129,155539505024998144606,590295810358705651712,false,94⟩,
  ⟨105726,177147,130,352304775144566695177,590295810358705651712,false,94⟩,
  ⟨164775,177147,131,8995963621607591866338039,9671406556917033397649408,false,117⟩,
  ⟨13872,177147,17,94669754510709315949816,1208925819614629174706176,false,114⟩,
  ⟨72921,1594323,17,56620945375639973833235517,1237940039285380274899124224,false,124⟩,
  ⟨604362,4782969,15,2502760667399644793597927338,19807040628566084398385987584,false,121⟩,
  ⟨2198685,4782969,20,35566826342141951535390324,77371252455336267181195264,false,125⟩,
  ⟨3793008,4782969,132,981715901236064649532619568,1237940039285380274899124224,false,125⟩,
  ⟨1135803,1594323,15,110239288112403352970744692,154742504910672534362390528,false,114⟩,
  ⟨250068,531441,133,71107118638758953426034,151115727451828646838272,true,103⟩,
  ⟨427215,1594323,15,80986018526245668248084,302231454903657293676544,false,105⟩,
  ⟨958656,1594323,37,2977461646581182728442107027,4951760157141521099596496896,true,127⟩,
  ⟨1490097,1594323,106,144626511425886138384612825,154742504910672534362390528,false,122⟩,
  ⟨131970,1594323,134,12508615290561973598435,151115727451828646838272,true,109⟩,
  ⟨663411,1594323,52,64389657027759639085595514,154742504910672534362390528,false,116⟩,
  ⟨1194852,4782969,3,38656830665994605735464139,154742504910672534362390528,false,121⟩,
  ⟨2789175,4782969,58,2887605300359001083400342273,4951760157141521099596496896,false,123⟩,
  ⟨4383498,4782969,92,1107957035987835640445764,1208925819614629174706176,false,111⟩,
  ⟨309117,531441,15,5625456321426910063449474,9671406556917033397649408,false,110⟩,
  ⟨486264,531441,135,553078656691620074749936,604462909807314587353088,true,109⟩,
  ⟨33555,177147,136,28624355697375180809104,151115727451828646838272,false,111⟩,
  ⟨92604,177147,137,20223043801084090817330357,38685626227668133590597632,false,120⟩,
  ⟨151653,1594323,0,1796780194424920537517,18889465931478580854784,false,101⟩,
  ⟨683094,1594323,138,16575014580738281791035838,38685626227668133590597632,false,128⟩,
  ⟨1214535,1594323,139,920944478852947697538596,1208925819614629174706176,false,120⟩,
  ⟨328800,531441,34,2991828282137844539088636,4835703278458516698824704,false,109⟩,
  ⟨505947,531441,140,18414917499829400421454224,19342813113834066795298816,false,110⟩,
  ⟨53238,59049,131,68122488121367545686707,75557863725914323419136,false,110⟩,
  ⟨2937,6561,15,528522466567157785942,1180591620717411303424,true,97⟩,
  ⟨5124,19683,8,314727426323215321457970,1208925819614629174706176,true,105⟩,
  ⟨11685,177147,34,79744744392010190336298,1208925819614629174706176,false,107⟩,
  ⟨70734,4782969,15,149975888939754946520764043602,10141204801825835211973625643008,false,130⟩,
  ⟨1665057,4782969,34,841707584750262900315598,2417851639229258349412352,false,108⟩,
  ⟨3259380,4782969,54,1647658131160015683453049,2417851639229258349412352,false,113⟩,
  ⟨602175,1594323,35,913221661431283134671900,2417851639229258349412352,false,107⟩,
  ⟨1133616,1594323,35,3438344415682071835618702,4835703278458516698824704,false,108⟩,
  ⟨247881,531441,15,9022111131794750701926404,19342813113834066795298816,false,111⟩,
  ⟨425028,531441,113,483428609471024155219562,604462909807314587353088,false,105⟩,
  ⟨129783,177147,141,7085562326414103787790008,9671406556917033397649408,true,118⟩,
  ⟨31368,59049,142,78394715134388056955,147573952589676412928,false,91⟩,
  ⟨51051,59049,143,1993531760379378040,2305843009213693952,false,104⟩,
  ⟨18246,19683,25,70042373295810506537214,75557863725914323419136,false,108⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1652_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.split (.leaf 1) (.leaf 2) (.split (.split (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.leaf 6) (.split (.leaf 7) (.leaf 8) (.leaf 9))) (.leaf 10) (.leaf 11))) (.split (.split (.leaf 12) (.leaf 13) (.leaf 14)) (.split (.leaf 15) (.split (.leaf 16) (.leaf 17) (.leaf 18)) (.leaf 19)) (.leaf 20))) (.split (.split (.leaf 21) (.split (.leaf 22) (.split (.leaf 23) (.leaf 24) (.leaf 25)) (.split (.leaf 26) (.leaf 27) (.leaf 28))) (.split (.leaf 29) (.leaf 30) (.leaf 31))) (.split (.split (.leaf 32) (.leaf 33) (.split (.leaf 34) (.leaf 35) (.split (.leaf 36) (.leaf 37) (.leaf 38)))) (.leaf 39) (.split (.leaf 40) (.leaf 41) (.split (.leaf 42) (.leaf 43) (.leaf 44)))) (.leaf 45)) (.split (.split (.split (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.leaf 49) (.leaf 50)) (.leaf 51) (.split (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55) (.split (.leaf 56) (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.split (.leaf 60) (.leaf 61) (.leaf 62))))) (.split (.leaf 63) (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.split (.leaf 67) (.leaf 68) (.leaf 69))) (.split (.split (.split (.leaf 70) (.leaf 71) (.leaf 72)) (.split (.split (.leaf 73) (.leaf 74) (.leaf 75)) (.split (.leaf 76) (.leaf 77) (.leaf 78)) (.leaf 79)) (.split (.leaf 80) (.leaf 81) (.leaf 82))) (.leaf 83) (.leaf 84)))) (.split (.split (.leaf 85) (.split (.leaf 86) (.split (.split (.leaf 87) (.split (.leaf 88) (.leaf 89) (.split (.leaf 90) (.leaf 91) (.leaf 92))) (.leaf 93)) (.leaf 94) (.leaf 95)) (.leaf 96)) (.split (.split (.leaf 97) (.leaf 98) (.leaf 99)) (.split (.leaf 100) (.leaf 101) (.leaf 102)) (.leaf 103))) (.split (.split (.leaf 104) (.leaf 105) (.split (.leaf 106) (.leaf 107) (.leaf 108))) (.leaf 109) (.leaf 110)) (.split (.leaf 111) (.split (.split (.split (.leaf 112) (.leaf 113) (.leaf 114)) (.leaf 115) (.leaf 116)) (.leaf 117) (.split (.leaf 118) (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.leaf 122))) (.leaf 123))) (.split (.split (.split (.split (.leaf 124) (.leaf 125) (.leaf 126)) (.split (.split (.leaf 127) (.leaf 128) (.leaf 129)) (.leaf 130) (.split (.leaf 131) (.leaf 132) (.leaf 133))) (.split (.leaf 134) (.leaf 135) (.split (.leaf 136) (.leaf 137) (.split (.leaf 138) (.leaf 139) (.leaf 140))))) (.split (.split (.split (.leaf 141) (.leaf 142) (.leaf 143)) (.split (.leaf 144) (.leaf 145) (.split (.leaf 146) (.leaf 147) (.leaf 148))) (.split (.leaf 149) (.leaf 150) (.split (.leaf 151) (.leaf 152) (.leaf 153)))) (.leaf 154) (.split (.leaf 155) (.split (.leaf 156) (.leaf 157) (.split (.leaf 158) (.leaf 159) (.leaf 160))) (.leaf 161))) (.leaf 162)) (.split (.split (.leaf 163) (.split (.leaf 164) (.leaf 165) (.leaf 166)) (.split (.leaf 167) (.leaf 168) (.leaf 169))) (.split (.leaf 170) (.split (.leaf 171) (.leaf 172) (.split (.leaf 173) (.split (.leaf 174) (.leaf 175) (.leaf 176)) (.split (.leaf 177) (.leaf 178) (.leaf 179)))) (.leaf 180)) (.split (.leaf 181) (.leaf 182) (.leaf 183))) (.split (.leaf 184) (.split (.leaf 185) (.split (.leaf 186) (.split (.leaf 187) (.split (.leaf 188) (.leaf 189) (.leaf 190)) (.leaf 191)) (.split (.leaf 192) (.leaf 193) (.leaf 194))) (.split (.leaf 195) (.split (.leaf 196) (.leaf 197) (.leaf 198)) (.split (.leaf 199) (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203)))) (.split (.leaf 204) (.leaf 205) (.leaf 206)))))
theorem sector1652_2187 : Span 1652 2187 := section_paid cover1652_2187 paths (by decide +kernel)
private def cover750_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.leaf 210) (.leaf 211)) (.split (.leaf 212) (.leaf 213) (.split (.leaf 214) (.leaf 215) (.leaf 216))) (.split (.split (.leaf 217) (.split (.split (.leaf 218) (.split (.leaf 219) (.leaf 220) (.leaf 221)) (.leaf 222)) (.leaf 223) (.split (.leaf 224) (.leaf 225) (.leaf 226))) (.split (.split (.leaf 227) (.leaf 228) (.split (.leaf 229) (.leaf 230) (.leaf 231))) (.leaf 232) (.leaf 233))) (.split (.leaf 234) (.leaf 235) (.split (.split (.leaf 236) (.leaf 237) (.leaf 238)) (.leaf 239) (.leaf 240))) (.leaf 241))) (.leaf 242) (.split (.leaf 243) (.split (.split (.leaf 244) (.split (.split (.split (.leaf 245) (.leaf 246) (.leaf 247)) (.leaf 248) (.leaf 249)) (.leaf 250) (.leaf 251)) (.leaf 252)) (.leaf 253) (.leaf 254)) (.leaf 255)))
theorem sector750_2187 : Span 750 2187 := section_paid cover750_2187 paths (by decide +kernel)
#print axioms sector1652_2187
end CollatzConjecture.Row314Shared32DirectPage0263
