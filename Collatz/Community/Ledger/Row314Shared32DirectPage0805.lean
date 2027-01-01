import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C25
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C71
import Collatz.Community.Ledger.Row314Common34C80
import Collatz.Community.Ledger.Row314Common34C91
import Collatz.Community.Ledger.Row314Common34F12
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F32
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Common34F43
import Collatz.Community.Ledger.Row314Common34F49
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet044
import Collatz.Community.Ledger.Row314Exact30ComplementWallet180
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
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
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor020
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0805
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p1 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p2 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p3 : Price := ⟨(4827498130,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry120 k⟩
private def p4 : Price := ⟨(1203619474,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry184 k⟩
private def p5 : Price := ⟨(3775355631341362,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet396 k⟩
private def p6 : Price := ⟨(2508718236143410,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet397 k⟩
private def p7 : Price := ⟨(1242080840945458,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet398 k⟩
private def p8 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p9 : Price := ⟨(66895971634,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet527 k⟩
private def p10 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p11 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p12 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p13 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p14 : Price := ⟨(72963098002,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry275 k⟩
private def p15 : Price := ⟨(3337231762,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1500 k⟩
private def p16 : Price := ⟨(2106616402,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry530 k⟩
private def p17 : Price := ⟨(25316244370,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1333 k⟩
private def p18 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p19 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p20 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p21 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p22 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p23 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p24 : Price := ⟨(279428430898,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet100 k⟩
private def p25 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p26 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p27 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p28 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p29 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p30 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p31 : Price := ⟨(8920282834,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry58 k⟩
private def p32 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p33 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p34 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p35 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p36 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p37 : Price := ⟨(307695158578,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet492 k⟩
private def p38 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p39 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p40 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p41 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p42 : Price := ⟨(53090767666,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet149 k⟩
private def p43 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p44 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p45 : Price := ⟨(301291573042,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet105 k⟩
private def p46 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p47 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p48 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p49 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p50 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p51 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p52 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p53 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p54 : Price := ⟨(268571787058,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet117 k⟩
private def p55 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p56 : Price := ⟨(8733435922,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry352 k⟩
private def p57 : Price := ⟨(3952834642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry423 k⟩
private def p58 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p59 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p60 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p61 : Price := ⟨(3029483314,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 k⟩
private def p62 : Price := ⟨(7836089093938,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1357 k⟩
private def p63 : Price := ⟨(27627298393906,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1358 k⟩
private def p64 : Price := ⟨(47418507693874,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1359 k⟩
private def p65 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p66 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p67 : Price := ⟨(28970190226,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry41 k⟩
private def p68 : Price := ⟨(656303122,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry344 k⟩
private def p69 : Price := ⟨(98239694482,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry801 k⟩
private def p70 : Price := ⟨(1146843154,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry323 k⟩
private def p71 : Price := ⟨(34830791218,73383542784),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1398 k⟩
private def p72 : Price := ⟨(64599355090,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2933 k⟩
private def p73 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p74 : Price := ⟨(14408894098,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry673 k⟩
private def p75 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p76 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p77 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p78 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p79 : Price := ⟨(136406247058,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2293 k⟩
private def p80 : Price := ⟨(10979576722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry332 k⟩
private def p81 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p82 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p83 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p84 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p85 : Price := ⟨(24606009874738,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1063 k⟩
private def p86 : Price := ⟨(55880009362,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry15 k⟩
private def p87 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p88 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p89 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p90 : Price := ⟨(21077784658,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1159 k⟩
private def p91 : Price := ⟨(316830610,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry238 k⟩
private def p92 : Price := ⟨(192063093396274,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet859 k⟩
private def p93 : Price := ⟨(112898256196402,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet858 k⟩
private def p94 : Price := ⟨(33733418996530,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet857 k⟩
private def p95 : Price := ⟨(6883845778,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry217 k⟩
private def p96 : Price := ⟨(3259967122,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry123 k⟩
private def p97 : Price := ⟨(105254471314,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry574 k⟩
private def p98 : Price := ⟨(582511186,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry791 k⟩
private def p99 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p100 : Price := ⟨(104135802418,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1038 k⟩
private def p101 : Price := ⟨(541241106554674,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet191 k⟩
private def p102 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p103 : Price := ⟨(294156082,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet216 k⟩
private def p104 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def p105 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p106 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p107 : Price := ⟨(624612754,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry102 k⟩
private def p108 : Price := ⟨(107497219474,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2570 k⟩
private def p109 : Price := ⟨(35735345938,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1681 k⟩
private def p110 : Price := ⟨(5110906258,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry545 k⟩
private def p111 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p112 : Price := ⟨(1919960722,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry609 k⟩
private def p113 : Price := ⟨(108021394,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry541 k⟩
private def p114 : Price := ⟨(3671170606227250,7599824371187712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet235 k⟩
private def p115 : Price := ⟨(376794514,2579890176),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1807 k⟩
private def p116 : Price := ⟨(8054210962,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry479 k⟩
private def p117 : Price := ⟨(1972761230386,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet723 k⟩
private def p118 : Price := ⟨(78478727062834,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4342 k⟩
private def p119 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p120 : Price := ⟨(787572370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry98 k⟩
private def p121 : Price := ⟨(101322818866,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet205 k⟩
private def p122 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p123 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p124 : Price := ⟨(125933356044082,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet100 k⟩
private def p125 : Price := ⟨(4180647050290,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1579 k⟩
private def p126 : Price := ⟨(932935762,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry59 k⟩
private def p127 : Price := ⟨(938567314,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry201 k⟩
private def p128 : Price := ⟨(485582482,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry99 k⟩
private def p129 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129]
private def entries : Array Entry := #[
  ⟨4305,4782969,0,69642696807683640893838,77371252455336267181195264,true,111⟩,
  ⟨1598628,4782969,1,827521925821432726441357018,2475880078570760549798248448,true,123⟩,
  ⟨3192951,4782969,2,50439919596710802501651,75557863725914323419136,false,101⟩,
  ⟨535746,1594323,3,793437059800266723116,2361183241434822606848,false,98⟩,
  ⟨1067187,1594323,4,1580498140278540925399,2361183241434822606848,false,98⟩,
  ⟨181452,1594323,5,275179184962304602379624,2417851639229258349412352,false,128⟩,
  ⟨712893,1594323,6,1081129731372057385517075,2417851639229258349412352,false,128⟩,
  ⟨1244334,1594323,7,1887080277781810168654526,2417851639229258349412352,false,128⟩,
  ⟨358599,531441,8,1670643815727786588442966783,2475880078570760549798248448,true,126⟩,
  ⟨63354,177147,9,844444894376206889786,2361183241434822606848,false,104⟩,
  ⟨122403,177147,10,13052047798835848736556,18889465931478580854784,true,96⟩,
  ⟨23988,59049,11,982233622704201999150350,2417851639229258349412352,false,113⟩,
  ⟨43671,177147,12,9536982235274425505534976,38685626227668133590597632,false,120⟩,
  ⟨102720,531441,8,3651072750297928065711,18889465931478580854784,true,109⟩,
  ⟨279867,531441,13,1303846767050636877361744791,2475880078570760549798248448,false,126⟩,
  ⟨457014,1594323,14,169208854561982451064,590295810358705651712,false,102⟩,
  ⟨988455,1594323,15,23422343979619264104678,37778931862957161709568,true,94⟩,
  ⟨1519896,1594323,16,2250957579204478208825,2361183241434822606848,false,102⟩,
  ⟨161769,177147,17,68998827578879911261588,75557863725914323419136,false,108⟩,
  ⟨10866,4782969,18,703104408384843025474970,309485009821345068724781056,false,115⟩,
  ⟨1605189,4782969,19,811443549600259369273959,2417851639229258349412352,true,106⟩,
  ⟨3199512,4782969,20,828105777157126222034649156,1237940039285380274899124224,false,122⟩,
  ⟨542307,1594323,18,26317745791400721329504980,77371252455336267181195264,false,113⟩,
  ⟨1073748,4782969,21,1085586734927350216456320,4835703278458516698824704,false,116⟩,
  ⟨2668071,4782969,0,674371956936713945682805,1208925819614629174706176,true,105⟩,
  ⟨4262394,4782969,8,551601781832494252672783987,618970019642690137449562112,true,124⟩,
  ⟨188013,1594323,8,72993073077274628980581583,618970019642690137449562112,true,124⟩,
  ⟨719454,4782969,22,46552735493028556910628124,309485009821345068724781056,false,120⟩,
  ⟨2313777,4782969,23,18714300679184614144027452,38685626227668133590597632,false,118⟩,
  ⟨3908100,4782969,8,63219018843481317348453906,77371252455336267181195264,true,121⟩,
  ⟨1250895,1594323,20,3885118022712544431575648916,4951760157141521099596496896,false,124⟩,
  ⟨365160,1594323,18,2215117495378753122004644,9671406556917033397649408,false,110⟩,
  ⟨896601,4782969,24,58015143264189485381914120,309485009821345068724781056,false,126⟩,
  ⟨2490924,4782969,18,5036775412644932550734686,9671406556917033397649408,false,110⟩,
  ⟨4085247,14348907,25,21511920828864436675219,75557863725914323419136,false,110⟩,
  ⟨8868216,14348907,8,11954656103467318053955913,19342813113834066795298816,true,119⟩,
  ⟨13651185,43046721,26,392581556794567260139851480,1237940039285380274899124224,true,125⟩,
  ⟨28000092,129140163,19,33551176523181695212759427,154742504910672534362390528,true,112⟩,
  ⟨71046813,129140163,22,681056091947246986668450148,1237940039285380274899124224,false,122⟩,
  ⟨114093534,129140163,27,4374811086836161646539299609,4951760157141521099596496896,false,118⟩,
  ⟨42348999,43046721,28,9742999330545232880580807586,9903520314283042199192993792,false,119⟩,
  ⟨1428042,4782969,29,369609466310689083183124006,1237940039285380274899124224,false,122⟩,
  ⟨3022365,4782969,20,763922017648908699364740,1208925819614629174706176,false,112⟩,
  ⟨4616688,4782969,30,72931080678361568183341,75557863725914323419136,true,109⟩,
  ⟨69915,531441,31,2426812826928280153,18446744073709551616,false,95⟩,
  ⟨247062,1594323,32,5854363319067168330270,37778931862957161709568,false,102⟩,
  ⟨778503,1594323,18,151120614250246599203173012,309485009821345068724781056,false,115⟩,
  ⟨1309944,1594323,0,31785285523836869430594958,38685626227668133590597632,true,110⟩,
  ⟨424209,1594323,0,164692335246562056750886870,618970019642690137449562112,true,114⟩,
  ⟨955650,1594323,8,45289999405207369291267,75557863725914323419136,true,111⟩,
  ⟨1487091,1594323,12,281903815922048575057256,302231454903657293676544,true,113⟩,
  ⟨128964,4782969,18,16689419178317590679335306,618970019642690137449562112,false,116⟩,
  ⟨1723287,43046721,18,49558390902047622925005046,1237940039285380274899124224,false,117⟩,
  ⟨16072194,43046721,33,946595984719546466081543801448,2535301200456458802993406410752,false,136⟩,
  ⟨30421101,43046721,19,28667142157947190406602896372314,40564819207303340847894502572032,true,130⟩,
  ⟨6506256,14348907,8,8981149639486980699862231385,19807040628566084398385987584,true,129⟩,
  ⟨11289225,14348907,34,14861580386806178569149,18889465931478580854784,false,99⟩,
  ⟨3317610,4782969,35,26204595882575135232282,37778931862957161709568,false,100⟩,
  ⟨660405,1594323,36,500764838702831024455452,1208925819614629174706176,true,110⟩,
  ⟨1191846,1594323,22,28241878497115856750755,37778931862957161709568,false,107⟩,
  ⟨306111,4782969,12,39614234720639447621911444,618970019642690137449562112,false,124⟩,
  ⟨1900434,4782969,37,122968787300768080052547181,309485009821345068724781056,false,125⟩,
  ⟨3494757,4782969,8,14472349263437851922825164583,19807040628566084398385987584,true,129⟩,
  ⟨837552,1594323,29,40645755505351881918613662,77371252455336267181195264,false,118⟩,
  ⟨1368993,4782969,27,173010867162666591091181,604462909807314587353088,true,105⟩,
  ⟨2963316,4782969,27,23967904240966706360034816,38685626227668133590597632,false,111⟩,
  ⟨4557639,4782969,18,73726225967045501780468074,77371252455336267181195264,false,113⟩,
  ⟨483258,1594323,20,715702632098708777211,2361183241434822606848,false,103⟩,
  ⟨1014699,4782969,38,131313496889926875392217119,618970019642690137449562112,true,116⟩,
  ⟨2609022,4782969,39,329723473409007410034570,604462909807314587353088,true,106⟩,
  ⟨4203345,4782969,27,67995022081465037544823960,77371252455336267181195264,false,112⟩,
  ⟨1546140,1594323,18,300131915275338669329912178,309485009821345068724781056,false,115⟩,
  ⟨30549,531441,40,17373386178344253613815,302231454903657293676544,false,105⟩,
  ⟨207696,4782969,18,839944565188006055153898,19342813113834066795298816,false,111⟩,
  ⟨1802019,4782969,8,58300391491728226562028031,154742504910672534362390528,true,122⟩,
  ⟨3396342,4782969,18,879049811695619237462593624,1237940039285380274899124224,false,117⟩,
  ⟨739137,1594323,18,1147832072555781175111843567,2475880078570760549798248448,false,118⟩,
  ⟨1270578,1594323,20,1973125432079368025044593049,2475880078570760549798248448,false,123⟩,
  ⟨384843,1594323,41,72953674260260816466065,302231454903657293676544,true,112⟩,
  ⟨916284,4782969,19,59288744127651810767612755,309485009821345068724781056,true,113⟩,
  ⟨2510607,4782969,8,5076575439628130219037775,9671406556917033397649408,true,118⟩,
  ⟨4104930,4782969,39,265612084008548523250802224,309485009821345068724781056,false,115⟩,
  ⟨1447725,4782969,42,11709495930141824522684839,38685626227668133590597632,false,121⟩,
  ⟨3042048,4782969,43,192224255255452101975657,302231454903657293676544,false,110⟩,
  ⟨4636371,4782969,8,19199955668610003754538694415,19807040628566084398385987584,true,129⟩,
  ⟨89598,14348907,38,966251310372357428045020,154742504910672534362390528,false,114⟩,
  ⟨4872567,129140163,11,2919282571144251974935654,77371252455336267181195264,true,118⟩,
  ⟨47919288,129140163,44,3588712507032042629416759,9671406556917033397649408,false,110⟩,
  ⟨90966009,129140163,19,111616240724722544836060166043,158456325028528675187087900672,true,122⟩,
  ⟨19221474,129140163,45,5758044199757474164200898,38685626227668133590597632,false,121⟩,
  ⟨62268195,129140163,20,37306505884627037388800201,77371252455336267181195264,false,118⟩,
  ⟨105314916,129140163,19,16152812382653216370994850371,19807040628566084398385987584,true,119⟩,
  ⟨33570381,129140163,27,5148900922338725038558192288,19807040628566084398385987584,true,120⟩,
  ⟨76617102,129140163,39,6016638872846038957066336670387,10141204801825835211973625643008,false,130⟩,
  ⟨119663823,129140163,46,4480858074881863925166548,4835703278458516698824704,false,117⟩,
  ⟨9655536,14348907,39,833023370006565709357109698,1237940039285380274899124224,false,117⟩,
  ⟨1683921,4782969,18,228503957647251211938407778921519,649037107316853453566312041152512,false,136⟩,
  ⟨3278244,4782969,47,26515105967891357131432183,38685626227668133590597632,false,112⟩,
  ⟨621039,1594323,41,241108387054301579892808888,618970019642690137449562112,false,123⟩,
  ⟨1152480,4782969,48,1165186788893745553062485,4835703278458516698824704,false,115⟩,
  ⟨2746803,4782969,8,44433406107412017909398275,77371252455336267181195264,true,121⟩,
  ⟨4341126,4782969,49,140447647185048213939593384,154742504910672534362390528,false,116⟩,
  ⟨266745,531441,50,9941711404835562070785661841,19807040628566084398385987584,false,128⟩,
  ⟨443892,531441,18,258500910641004013597619826,309485009821345068724781056,false,115⟩,
  ⟨148647,177147,47,1981310899511491848639,2361183241434822606848,false,98⟩,
  ⟨50232,177147,19,342805725208423173888911,1208925819614629174706176,true,105⟩,
  ⟨109281,531441,49,485534504175325237928,2361183241434822606848,false,100⟩,
  ⟨286428,531441,51,1272595584653599440210,2361183241434822606848,false,100⟩,
  ⟨463575,531441,52,2059656665131873642493,2361183241434822606848,false,100⟩,
  ⟨168330,1594323,49,2042233371765646145824440,19342813113834066795298816,false,113⟩,
  ⟨699771,1594323,22,16581714341882164865086,37778931862957161709568,false,107⟩,
  ⟨1231212,1594323,51,14937442114321690676023650,19342813113834066795298816,false,113⟩,
  ⟨345477,531441,53,24559188450341720122213,37778931862957161709568,false,109⟩,
  ⟨522624,1594323,0,6340636285950994322557538,19342813113834066795298816,false,109⟩,
  ⟨1054065,4782969,1,8325677511216807674256,37778931862957161709568,true,107⟩,
  ⟨2648388,4782969,19,1370924960898691557672795107,2475880078570760549798248448,true,116⟩,
  ⟨4242711,4782969,18,8784873281689113630422178206,9903520314283042199192993792,false,120⟩,
  ⟨1585506,1594323,54,37570009821302810259290,37778931862957161709568,false,110⟩,
  ⟨17427,177147,55,30446226797551690159126905,309485009821345068724781056,false,131⟩,
  ⟨76476,531441,56,43492153886067723437723,302231454903657293676544,false,109⟩,
  ⟨253623,1594323,57,6009832174470284222079,37778931862957161709568,false,101⟩,
  ⟨785064,1594323,49,152394215113708924588871248,309485009821345068724781056,false,117⟩,
  ⟨1316505,1594323,10,3993060703971207512976016,4835703278458516698824704,true,104⟩,
  ⟨430770,4782969,30,217759813767560817086308,2417851639229258349412352,true,114⟩,
  ⟨2025093,4782969,58,8189682881418508801790074,19342813113834066795298816,false,115⟩,
  ⟨3619416,4782969,59,457415226646766595840302,604462909807314587353088,false,110⟩,
  ⟨962211,1594323,60,1459229987712435234396372,2417851639229258349412352,false,116⟩,
  ⟨1493652,4782969,61,386590811156853421659106506,1237940039285380274899124224,false,122⟩,
  ⟨3087975,4782969,41,799237490918646846625481247,1237940039285380274899124224,false,124⟩,
  ⟨4682298,4782969,18,75742760667527516974490996,77371252455336267181195264,false,113⟩,
  ⟨135525,177147,47,924881119837689072821540,1208925819614629174706176,false,107⟩,
  ⟨37110,531441,62,82439994953199355536,1180591620717411303424,false,111⟩,
  ⟨214257,531441,63,475970535192336456677,1180591620717411303424,false,111⟩,
  ⟨391404,531441,64,869501075431473557818,1180591620717411303424,false,111⟩,
  ⟨96159,177147,65,172027002932718419778135070797,316912650057057350374175801344,false,129⟩,
  ⟨155208,1594323,66,60257064442651375123595514,618970019642690137449562112,false,115⟩,
  ⟨686649,1594323,18,133290202161774043803391351,309485009821345068724781056,false,115⟩,
  ⟨1218090,1594323,19,923640125399306250175722,1208925819614629174706176,true,105⟩,
  ⟨332355,531441,67,23626375317923024771360,37778931862957161709568,false,106⟩,
  ⟨509502,531441,68,36219352605575412007883,37778931862957161709568,false,106⟩,
  ⟨56793,531441,69,504662442141302800429,4722366482869645213696,false,103⟩,
  ⟨233940,531441,70,2128675433572199633914762,4835703278458516698824704,false,109⟩,
  ⟨411087,531441,71,7305813528108799219120,9444732965739290427392,false,98⟩,
  ⟨115842,531441,72,16469917266029102964554,75557863725914323419136,false,109⟩,
  ⟨292989,1594323,73,55541162455111836583459,302231454903657293676544,false,107⟩,
  ⟨824430,1594323,74,156284980756330934475641,302231454903657293676544,false,107⟩,
  ⟨1355871,1594323,53,8224921569841601035770544,9671406556917033397649408,false,117⟩,
  ⟨470136,531441,75,66841826416638651910640,75557863725914323419136,false,102⟩,
  ⟨174891,177147,76,4662231648337005210419,4722366482869645213696,true,104⟩,
  ⟨276,59049,77,361904245033785427865678,77371252455336267181195264,false,118⟩,
  ⟨19959,59049,78,798105521549861892340,2361183241434822606848,false,103⟩,
  ⟨39642,177147,79,264194433671356015770,1180591620717411303424,false,101⟩,
  ⟨98691,531441,80,54810414492541093075,295147905179352825856,false,95⟩,
  ⟨275838,531441,81,2451088792837205893780,4722366482869645213696,false,90⟩,
  ⟨452985,531441,82,1030454004171201100376786,1208925819614629174706176,false,98⟩,
  ⟨157740,177147,83,131406939268703777256,147573952589676412928,false,95⟩,
  ⟨6837,59049,0,34994961224236256958221,302231454903657293676544,true,103⟩,
  ⟨26520,177147,38,11583042519505523613909386,77371252455336267181195264,false,113⟩,
  ⟨85569,177147,84,1167920625144300396072137,2417851639229258349412352,false,108⟩,
  ⟨144618,1594323,0,1754552152492491714852950,19342813113834066795298816,true,109⟩,
  ⟨676059,1594323,66,512634782735657123747034,1208925819614629174706176,false,106⟩,
  ⟨1207500,1594323,0,3662440223762134061262934,4835703278458516698824704,true,107⟩,
  ⟨321765,531441,85,11168728665118691835,18446744073709551616,true,109⟩,
  ⟨498912,531441,18,18158865200033519674758111,19342813113834066795298816,true,111⟩,
  ⟨46203,177147,83,40359696695752439934752440,154742504910672534362390528,false,115⟩,
  ⟨105252,177147,83,10960165460822179085,18446744073709551616,true,92⟩,
  ⟨164301,177147,83,560630338422659360063846,604462909807314587353088,false,107⟩,
  ⟨13398,177147,19,182869957310158105570818,2417851639229258349412352,true,106⟩,
  ⟨72447,177147,86,3862580092655901909016,9444732965739290427392,false,103⟩,
  ⟨131496,177147,87,56086595316551989745171,75557863725914323419136,false,110⟩,
  ⟨33081,531441,88,301013426297828244411083,4835703278458516698824704,false,106⟩,
  ⟨210228,531441,89,1912914519117333810685984,4835703278458516698824704,false,106⟩,
  ⟨387375,1594323,90,36716829291008743510009,151115727451828646838272,false,107⟩,
  ⟨918816,1594323,47,11147358520527141434380759,19342813113834066795298816,false,111⟩,
  ⟨1450257,1594323,81,2199370361475645462435049,2417851639229258349412352,false,99⟩,
  ⟨92130,177147,91,19647979466507736714907,37778931862957161709568,false,101⟩,
  ⟨151179,531441,92,2686746396180010329285,9444732965739290427392,false,116⟩,
  ⟨328326,531441,93,5834990718093107138416,9444732965739290427392,false,116⟩,
  ⟨505473,531441,94,8983235040006203947547,9444732965739290427392,false,116⟩,
  ⟨52764,59049,18,34568175435999678127797302,38685626227668133590597632,false,112⟩,
  ⟨2463,59049,52,98495672235840379200,2361183241434822606848,false,100⟩,
  ⟨22146,59049,49,885556752714114581483,2361183241434822606848,false,100⟩,
  ⟨41829,59049,51,1672617833192388783765,2361183241434822606848,false,100⟩,
  ⟨9024,1594323,95,13685546315040178124020,2417851639229258349412352,false,108⟩,
  ⟨540465,1594323,96,819636092724792961261471,2417851639229258349412352,false,108⟩,
  ⟨1071906,1594323,97,101599164945909109024932,151115727451828646838272,false,108⟩,
  ⟨186171,531441,98,6617243635584947793043,18889465931478580854784,false,104⟩,
  ⟨363318,531441,99,1652957731764626100646956,2417851639229258349412352,true,114⟩,
  ⟨68073,177147,100,226836050596951754456,590295810358705651712,true,102⟩,
  ⟨127122,177147,0,1735071009654867169391093,2417851639229258349412352,true,106⟩,
  ⟨28707,59049,22,1175460296915837592486002,2417851639229258349412352,false,113⟩,
  ⟨48390,59049,38,253620587945675568079789627,309485009821345068724781056,false,115⟩,
  ⟨15585,531441,47,2269013093840601139179767,77371252455336267181195264,false,113⟩,
  ⟨192732,531441,101,13379779138065667247,36893488147419103232,false,110⟩,
  ⟨369879,531441,18,215399392256259117039907503,309485009821345068724781056,false,115⟩,
  ⟨74634,1594323,18,1810969820368549582107686,38685626227668133590597632,false,112⟩,
  ⟨606075,4782969,52,156865904671195670531273195,1237940039285380274899124224,false,119⟩,
  ⟨2200398,4782969,51,569512584432989095497647936,1237940039285380274899124224,false,119⟩,
  ⟨3794721,4782969,49,982159264194782520464022678,1237940039285380274899124224,false,119⟩,
  ⟨1137516,1594323,102,883244393775380436560193607,1237940039285380274899124224,false,124⟩,
  ⟨251781,531441,18,18328118203661693276522316,38685626227668133590597632,false,112⟩,
  ⟨428928,1594323,103,81310747255775358871670,302231454903657293676544,false,104⟩,
  ⟨960369,4782969,52,31070645855060387287697387,154742504910672534362390528,false,116⟩,
  ⟨2554692,4782969,49,82651480825284565408494230,154742504910672534362390528,false,116⟩,
  ⟨4149015,4782969,51,134232315795508743529291072,154742504910672534362390528,false,116⟩,
  ⟨1491810,4782969,8,772228120188828479914055423,2475880078570760549798248448,true,126⟩,
  ⟨3086133,4782969,104,399380369928103832461705554,618970019642690137449562112,false,122⟩,
  ⟨4680456,4782969,29,591507529110352094672747,604462909807314587353088,false,111⟩,
  ⟨133683,177147,105,456155267591765480768141,604462909807314587353088,false,106⟩,
  ⟨35268,531441,106,320913439789427078562612,4835703278458516698824704,false,108⟩,
  ⟨212415,1594323,40,1288543021739288429891663,9671406556917033397649408,false,110⟩,
  ⟨743856,1594323,107,35252696932642965331574,75557863725914323419136,false,105⟩,
  ⟨1275297,1594323,108,30219325753973869902309,37778931862957161709568,true,109⟩,
  ⟨389562,531441,109,13846545411829836762157,18889465931478580854784,false,106⟩,
  ⟨94317,177147,110,157143640880602221798,295147905179352825856,true,87⟩,
  ⟨153366,531441,81,5582056673343056490983489,19342813113834066795298816,false,102⟩,
  ⟨330513,4782969,111,21386064079326362233036674,309485009821345068724781056,false,117⟩,
  ⟨1924836,4782969,112,950223800810048816487,2361183241434822606848,false,97⟩,
  ⟨3519159,4782969,113,1737284881288323018770,2361183241434822606848,false,97⟩,
  ⟨861954,1594323,114,81699151454310274873390,151115727451828646838272,false,125⟩,
  ⟨1393395,4782969,0,11270063838286491632595735,38685626227668133590597632,true,110⟩,
  ⟨2987718,4782969,23,3020659072605317020349368,4835703278458516698824704,false,115⟩,
  ⟨4582041,4782969,18,148241925293594322771976138,154742504910672534362390528,false,114⟩,
  ⟨507660,531441,10,2309658176987387627647848,2417851639229258349412352,true,103⟩,
  ⟨54951,177147,115,11719067840948826232652,37778931862957161709568,true,92⟩,
  ⟨114000,531441,116,32416060171468284625566,151115727451828646838272,false,108⟩,
  ⟨291147,531441,117,41393984661038916785828,75557863725914323419136,false,114⟩,
  ⟨468294,531441,118,32509735955245942997,36893488147419103232,false,109⟩,
  ⟨173049,177147,119,18895371477121843561317262,19342813113834066795298816,false,110⟩,
  ⟨4650,59049,23,380819258163390603969358,4835703278458516698824704,false,115⟩,
  ⟨24333,59049,120,7784063871026938165016,18889465931478580854784,false,98⟩,
  ⟨44016,177147,66,37548140039608351422074,151115727451828646838272,false,103⟩,
  ⟨103065,1594323,121,4884447177234327798231,75557863725914323419136,false,111⟩,
  ⟨634506,4782969,0,5132015232433340120964438,38685626227668133590597632,true,110⟩,
  ⟨2228829,4782969,41,147679018803113039062333648013,316912650057057350374175801344,false,132⟩,
  ⟨3823152,4782969,8,3958071387845814935214462031,4951760157141521099596496896,true,127⟩,
  ⟨1165947,4782969,27,154507970914200589069478006186,633825300114114700748351602688,false,125⟩,
  ⟨2760270,4782969,122,2790703361146841603487105,4835703278458516698824704,false,114⟩,
  ⟨4354593,4782969,18,17610417815865388679048027,19342813113834066795298816,false,111⟩,
  ⟨280212,4782969,43,141650830602694250196407,2417851639229258349412352,true,113⟩,
  ⟨1874535,4782969,19,1895202754024894066667715,4835703278458516698824704,true,107⟩,
  ⟨3468858,4782969,13,3591274339168665224133240039,4951760157141521099596496896,false,127⟩,
  ⟨811653,1594323,8,2461806076435671067453343,4835703278458516698824704,true,117⟩,
  ⟨1343094,4782969,123,347623011776441739411473076,1237940039285380274899124224,true,120⟩,
  ⟨2937417,4782969,18,6082157532305881315022770802,9903520314283042199192993792,false,120⟩,
  ⟨4531740,4782969,22,4581704575390736677125884,4835703278458516698824704,false,114⟩,
  ⟨457359,531441,0,8323232087336004139620418,9671406556917033397649408,true,108⟩,
  ⟨162114,1594323,124,491704740767386486450688,4835703278458516698824704,false,127⟩,
  ⟨693555,1594323,125,65737682299590376647674,151115727451828646838272,false,117⟩,
  ⟨1224996,1594323,122,7431013852812795238000925,9671406556917033397649408,false,115⟩,
  ⟨339261,531441,60,1580551841342292493120988220,2475880078570760549798248448,false,126⟩,
  ⟨516408,531441,126,587364550992646323987733,604462909807314587353088,false,105⟩,
  ⟨11211,59049,127,3586404775142809086175,18889465931478580854784,false,98⟩,
  ⟨30894,59049,18,10362964849688840979806982514,19807040628566084398385987584,false,121⟩,
  ⟨50577,59049,128,16179382062795196322698,18889465931478580854784,false,98⟩,
  ⟨17772,19683,129,16655959930912715699,18446744073709551616,false,91⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover4305_6561 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.leaf 3) (.leaf 4)) (.split (.leaf 5) (.leaf 6) (.leaf 7)) (.leaf 8)) (.leaf 9) (.leaf 10)) (.leaf 11) (.split (.leaf 12) (.split (.leaf 13) (.leaf 14) (.split (.leaf 15) (.leaf 16) (.leaf 17))) (.leaf 18))) (.split (.split (.split (.split (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.leaf 22) (.split (.leaf 23) (.leaf 24) (.leaf 25))) (.split (.leaf 26) (.split (.leaf 27) (.leaf 28) (.leaf 29)) (.leaf 30)) (.split (.leaf 31) (.split (.leaf 32) (.leaf 33) (.split (.leaf 34) (.leaf 35) (.split (.leaf 36) (.split (.leaf 37) (.leaf 38) (.leaf 39)) (.leaf 40)))) (.split (.leaf 41) (.leaf 42) (.leaf 43)))) (.split (.leaf 44) (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.split (.leaf 48) (.leaf 49) (.leaf 50))) (.split (.split (.split (.leaf 51) (.split (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55) (.leaf 56)) (.leaf 57)) (.leaf 58) (.leaf 59)) (.split (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.leaf 63) (.split (.leaf 64) (.leaf 65) (.leaf 66))) (.split (.leaf 67) (.split (.leaf 68) (.leaf 69) (.leaf 70)) (.leaf 71)))) (.split (.split (.leaf 72) (.split (.split (.leaf 73) (.leaf 74) (.leaf 75)) (.leaf 76) (.leaf 77)) (.split (.leaf 78) (.split (.leaf 79) (.leaf 80) (.leaf 81)) (.split (.leaf 82) (.leaf 83) (.leaf 84)))) (.split (.split (.split (.split (.leaf 85) (.split (.split (.leaf 86) (.leaf 87) (.leaf 88)) (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.split (.leaf 92) (.leaf 93) (.leaf 94))) (.leaf 95)) (.leaf 96) (.leaf 97)) (.leaf 98) (.split (.leaf 99) (.leaf 100) (.leaf 101))) (.leaf 102) (.leaf 103)) (.leaf 104)) (.split (.leaf 105) (.split (.leaf 106) (.leaf 107) (.leaf 108)) (.split (.split (.leaf 109) (.leaf 110) (.leaf 111)) (.leaf 112) (.split (.leaf 113) (.split (.leaf 114) (.leaf 115) (.leaf 116)) (.leaf 117))))) (.split (.split (.leaf 118) (.split (.leaf 119) (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.split (.split (.leaf 123) (.leaf 124) (.leaf 125)) (.leaf 126) (.split (.leaf 127) (.leaf 128) (.leaf 129)))) (.leaf 130)) (.split (.split (.leaf 131) (.leaf 132) (.leaf 133)) (.leaf 134) (.split (.split (.leaf 135) (.leaf 136) (.leaf 137)) (.leaf 138) (.leaf 139))) (.split (.split (.leaf 140) (.leaf 141) (.leaf 142)) (.split (.leaf 143) (.split (.leaf 144) (.leaf 145) (.leaf 146)) (.leaf 147)) (.leaf 148))))
theorem sector4305_6561 : Span 4305 6561 := section_paid cover4305_6561 paths (by decide +kernel)
private def cover276_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 149) (.leaf 150) (.split (.leaf 151) (.split (.leaf 152) (.leaf 153) (.leaf 154)) (.leaf 155))) (.split (.leaf 156) (.split (.leaf 157) (.leaf 158) (.split (.split (.leaf 159) (.leaf 160) (.leaf 161)) (.leaf 162) (.leaf 163))) (.split (.leaf 164) (.leaf 165) (.leaf 166))) (.split (.split (.leaf 167) (.leaf 168) (.leaf 169)) (.split (.split (.leaf 170) (.leaf 171) (.split (.leaf 172) (.leaf 173) (.leaf 174))) (.leaf 175) (.split (.leaf 176) (.leaf 177) (.leaf 178))) (.leaf 179))) (.split (.split (.leaf 180) (.leaf 181) (.leaf 182)) (.split (.split (.split (.split (.leaf 183) (.leaf 184) (.leaf 185)) (.leaf 186) (.leaf 187)) (.leaf 188) (.leaf 189)) (.leaf 190) (.leaf 191)) (.split (.split (.split (.leaf 192) (.leaf 193) (.leaf 194)) (.split (.split (.leaf 195) (.split (.leaf 196) (.leaf 197) (.leaf 198)) (.leaf 199)) (.leaf 200) (.split (.leaf 201) (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.split (.leaf 205) (.leaf 206) (.leaf 207)))) (.leaf 208)) (.split (.split (.leaf 209) (.split (.leaf 210) (.leaf 211) (.leaf 212)) (.leaf 213)) (.leaf 214) (.split (.leaf 215) (.split (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.leaf 219) (.split (.leaf 220) (.leaf 221) (.leaf 222))) (.leaf 223))) (.split (.leaf 224) (.split (.leaf 225) (.leaf 226) (.leaf 227)) (.leaf 228)))) (.split (.split (.leaf 229) (.leaf 230) (.split (.leaf 231) (.split (.split (.leaf 232) (.split (.leaf 233) (.leaf 234) (.leaf 235)) (.split (.leaf 236) (.leaf 237) (.leaf 238))) (.split (.split (.leaf 239) (.leaf 240) (.leaf 241)) (.leaf 242) (.split (.leaf 243) (.leaf 244) (.leaf 245))) (.leaf 246)) (.split (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.leaf 250) (.leaf 251)))) (.split (.leaf 252) (.leaf 253) (.leaf 254)) (.leaf 255)))
theorem sector276_2187 : Span 276 2187 := section_paid cover276_2187 paths (by decide +kernel)
#print axioms sector4305_6561
end CollatzConjecture.Row314Shared32DirectPage0805
