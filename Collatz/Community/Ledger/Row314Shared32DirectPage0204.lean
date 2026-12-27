import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C57
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C64
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34C77
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C91
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F28
import Collatz.Community.Ledger.Row314Common34F35
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Exact30ComplementWallet043
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry020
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
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor019
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314Shared32DirectPage0204
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p1 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p2 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p3 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p4 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p5 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p6 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p7 : Price := ⟨(1297148626,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry114 k⟩
private def p8 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p9 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p10 : Price := ⟨(507774610,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry214 k⟩
private def p11 : Price := ⟨(281282194,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry298 k⟩
private def p12 : Price := ⟨(658769554,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry52 k⟩
private def p13 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p14 : Price := ⟨(437068594,1019215872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet410 k⟩
private def p15 : Price := ⟨(4365893170,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet548 k⟩
private def p16 : Price := ⟨(11669414194,27518828544),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet195 k⟩
private def p17 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p18 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p19 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p20 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p21 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p22 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p23 : Price := ⟨(1715734162,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry304 k⟩
private def p24 : Price := ⟨(1016603460658,2087354105856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet166 k⟩
private def p25 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p26 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p27 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p28 : Price := ⟨(10868401810,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry432 k⟩
private def p29 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p30 : Price := ⟨(3504431047474,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet158 k⟩
private def p31 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p32 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p33 : Price := ⟨(110936277298,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet436 k⟩
private def p34 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p35 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p36 : Price := ⟨(684058575250,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry163 k⟩
private def p37 : Price := ⟨(55671012946,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2913 k⟩
private def p38 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p39 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p40 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p41 : Price := ⟨(11400715666,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1972 k⟩
private def p42 : Price := ⟨(47681708338,48922361856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet222 k⟩
private def p43 : Price := ⟨(241502855159602,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1121 k⟩
private def p44 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p45 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p46 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p47 : Price := ⟨(196875703090,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet258 k⟩
private def p48 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p49 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p50 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p51 : Price := ⟨(31754953522,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet79 k⟩
private def p52 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p53 : Price := ⟨(8733435922,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry352 k⟩
private def p54 : Price := ⟨(1679926546,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry161 k⟩
private def p55 : Price := ⟨(35165618578,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry403 k⟩
private def p56 : Price := ⟨(19398659986,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry903 k⟩
private def p57 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p58 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p59 : Price := ⟨(6222652210,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet434 k⟩
private def p60 : Price := ⟨(103711192786,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry899 k⟩
private def p61 : Price := ⟨(60224648914,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry897 k⟩
private def p62 : Price := ⟨(16738105042,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry898 k⟩
private def p63 : Price := ⟨(40897296082,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry891 k⟩
private def p64 : Price := ⟨(26401781458,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry892 k⟩
private def p65 : Price := ⟨(11906266834,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry893 k⟩
private def p66 : Price := ⟨(59942683666,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry325 k⟩
private def p67 : Price := ⟨(21569943250,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry896 k⟩
private def p68 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p69 : Price := ⟨(5695480018,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry153 k⟩
private def p70 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p71 : Price := ⟨(14986845586,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1160 k⟩
private def p72 : Price := ⟨(12515798209330,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet911 k⟩
private def p73 : Price := ⟨(2620193559346,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet369 k⟩
private def p74 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p75 : Price := ⟨(18044493202,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2063 k⟩
private def p76 : Price := ⟨(27217436050,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2064 k⟩
private def p77 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p78 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p79 : Price := ⟨(7122060946,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry707 k⟩
private def p80 : Price := ⟨(3498182290,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry706 k⟩
private def p81 : Price := ⟨(4939778962,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry406 k⟩
private def p82 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p83 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p84 : Price := ⟨(38665594162,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet227 k⟩
private def p85 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p86 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p87 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p88 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p89 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p90 : Price := ⟨(9278876242,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1229 k⟩
private def p91 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p92 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p93 : Price := ⟨(74608747536178,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet477 k⟩
private def p94 : Price := ⟨(4038420178,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2348 k⟩
private def p95 : Price := ⟨(1622501074,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1545 k⟩
private def p96 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p97 : Price := ⟨(13061660050,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1412 k⟩
private def p98 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p99 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p100 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p101 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p102 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p103 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p104 : Price := ⟨(5895160210,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry48 k⟩
private def p105 : Price := ⟨(4228455826,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1831 k⟩
private def p106 : Price := ⟨(301291573042,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet105 k⟩
private def p107 : Price := ⟨(12650494258,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet224 k⟩
private def p108 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p109 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p110 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p111 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p112 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p113 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p114 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p115 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p116 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p117 : Price := ⟨(101322818866,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet205 k⟩
private def p118 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p119 : Price := ⟨(4515112594,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry467 k⟩
private def p120 : Price := ⟨(2703173266,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry468 k⟩
private def p121 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p122 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p123 : Price := ⟨(9926902162,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry418 k⟩
private def p124 : Price := ⟨(5095063954,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2429 k⟩
private def p125 : Price := ⟨(19590578578,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2430 k⟩
private def p126 : Price := ⟨(14758740370,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry912 k⟩
private def p127 : Price := ⟨(43749769618,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1652 k⟩
private def p128 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p129 : Price := ⟨(26223879826,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2493 k⟩
private def p130 : Price := ⟨(84205938322,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1035 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130]
private def entries : Array Entry := #[
  ⟨964,177147,0,6580120028693626228374,1208925819614629174706176,false,107⟩,
  ⟨60013,4782969,1,4071821805181951193899840936291,324518553658426726783156020576256,true,133⟩,
  ⟨1654336,4782969,2,214089723634066632820671326,618970019642690137449562112,false,115⟩,
  ⟨3248659,4782969,3,52551632939370418162982582,77371252455336267181195264,true,111⟩,
  ⟨591454,1594323,4,229622491140406473495645223,618970019642690137449562112,true,124⟩,
  ⟨1122895,4782969,4,141909450202247130852481,604462909807314587353088,true,114⟩,
  ⟨2717218,4782969,5,175819308443998887238065679,309485009821345068724781056,false,115⟩,
  ⟨4311541,4782969,5,2179538893628494089684839,2417851639229258349412352,false,108⟩,
  ⟨237160,531441,0,4214794825125518730477,9444732965739290427392,false,100⟩,
  ⟨414307,531441,6,115047486672478367806,147573952589676412928,true,100⟩,
  ⟨119062,531441,7,16927722217467633528454,75557863725914323419136,true,104⟩,
  ⟨296209,531441,8,344995240286391566348290003,618970019642690137449562112,false,116⟩,
  ⟨473356,531441,9,17642194565353224922607275979,19807040628566084398385987584,false,120⟩,
  ⟨20647,59049,10,13209863540342414695432,37778931862957161709568,true,98⟩,
  ⟨40330,59049,11,25802840827994801931955,37778931862957161709568,true,98⟩,
  ⟨7525,59049,12,4814545348574156537750,37778931862957161709568,true,98⟩,
  ⟨27208,59049,13,4351880659056635943568,9444732965739290427392,true,95⟩,
  ⟨46891,59049,14,240003999391031448086378,302231454903657293676544,false,100⟩,
  ⟨14086,531441,15,125169506173031744674,4722366482869645213696,false,100⟩,
  ⟨191233,531441,16,3398583334259160298480,9444732965739290427392,true,95⟩,
  ⟨368380,531441,0,13407903039840782556387604,19342813113834066795298816,false,111⟩,
  ⟨73135,177147,3,16354687514894820031825137174,39614081257132168796771975168,true,120⟩,
  ⟨132184,531441,17,2405548605735043101460736,9671406556917033397649408,false,118⟩,
  ⟨309331,531441,18,21989651528804899351602,37778931862957161709568,false,95⟩,
  ⟨486478,1594323,19,11527542938819095529374,37778931862957161709568,false,95⟩,
  ⟨1017919,1594323,20,6174853177976699588069902,9671406556917033397649408,false,112⟩,
  ⟨1549360,1594323,21,601513943271405486119661352,618970019642690137449562112,false,118⟩,
  ⟨33769,177147,22,28806908976147563804153,151115727451828646838272,false,95⟩,
  ⟨92818,177147,23,19794704531689278187560,37778931862957161709568,true,98⟩,
  ⟨151867,531441,24,2763748848583822116188492,9671406556917033397649408,false,116⟩,
  ⟨329014,531441,25,2993775517111416624369122,4835703278458516698824704,false,106⟩,
  ⟨506161,531441,26,4605676609930922190644023,4835703278458516698824704,false,106⟩,
  ⟨53452,59049,27,17099079509881530044818,18889465931478580854784,false,107⟩,
  ⟨3151,1594323,28,4666911924347385382,2361183241434822606848,false,98⟩,
  ⟨534592,4782969,9,65977332700218465638,590295810358705651712,false,95⟩,
  ⟨2128915,4782969,4,2204044699954887922470470657,4951760157141521099596496896,true,127⟩,
  ⟨3723238,4782969,29,493392821632263887659004997376,633825300114114700748351602688,false,131⟩,
  ⟨1066033,1594323,30,1616680010630037288906463,2417851639229258349412352,true,120⟩,
  ⟨180298,531441,31,801061816251316358429,2361183241434822606848,false,98⟩,
  ⟨357445,531441,32,1588122896729590560712,2361183241434822606848,false,98⟩,
  ⟨62200,177147,9,54333491629090450356564730,154742504910672534362390528,false,113⟩,
  ⟨121249,531441,33,2206548470819054759945316,9671406556917033397649408,true,117⟩,
  ⟨298396,531441,34,678793832057258236561885,1208925819614629174706176,false,109⟩,
  ⟨475543,531441,35,2112830283715106695567,2361183241434822606848,false,98⟩,
  ⟨22834,177147,36,4755560950185695870,36893488147419103232,false,98⟩,
  ⟨81883,177147,37,68213561330634921134,147573952589676412928,false,99⟩,
  ⟨140932,4782969,38,2279776634371407799709332,77371252455336267181195264,false,114⟩,
  ⟨1735255,4782969,4,877193566233859276878367,2417851639229258349412352,true,116⟩,
  ⟨3329578,4782969,2,26930305802297792960253118,38685626227668133590597632,false,111⟩,
  ⟨672373,4782969,39,169946600980345377393367,1208925819614629174706176,false,107⟩,
  ⟨2266696,4782969,34,1145843748370443537924184,2417851639229258349412352,false,110⟩,
  ⟨3861019,4782969,40,3903588589560392642123263,4835703278458516698824704,false,116⟩,
  ⟨1203814,1594323,41,114101884518239065468603,151115727451828646838272,false,99⟩,
  ⟨318079,531441,13,2894275449653422453611130,4835703278458516698824704,true,104⟩,
  ⟨495226,531441,42,281636033904558001242876,302231454903657293676544,true,104⟩,
  ⟨42517,177147,43,4427418705505020338,18446744073709551616,false,109⟩,
  ⟨101566,4782969,0,420601907875902747356162474,19807040628566084398385987584,false,121⟩,
  ⟨1695889,4782969,3,1755737196016149386704542102,4951760157141521099596496896,true,117⟩,
  ⟨3290212,129140163,44,63080072501172649751297058,2475880078570760549798248448,false,118⟩,
  ⟨46336933,129140163,45,888373432024759499684046541,2475880078570760549798248448,false,122⟩,
  ⟨89383654,129140163,46,1713666791548346349616796023,2475880078570760549798248448,false,126⟩,
  ⟨17639119,129140163,47,165125907719255338409283,1208925819614629174706176,false,113⟩,
  ⟨60685840,129140163,8,72716951158288861437185187,154742504910672534362390528,false,114⟩,
  ⟨103732561,129140163,48,124297786128513039557982030,154742504910672534362390528,false,119⟩,
  ⟨31988026,129140163,49,156998565252325687391521216559,633825300114114700748351602688,false,128⟩,
  ⟨75034747,129140163,50,92068416322590980243576289700,158456325028528675187087900672,false,134⟩,
  ⟨118081468,129140163,21,579548765328402154557088951684,633825300114114700748351602688,false,128⟩,
  ⟨8073181,14348907,4,1360365246127090525092209,2417851639229258349412352,true,116⟩,
  ⟨12856150,14348907,51,8462171064597044172772,9444732965739290427392,false,108⟩,
  ⟨633007,4782969,21,20479564062021882920652388,154742504910672534362390528,false,116⟩,
  ⟨2227330,4782969,49,72060399032246061041449231,154742504910672534362390528,false,116⟩,
  ⟨3821653,4782969,52,123641234002470239162246074,154742504910672534362390528,false,116⟩,
  ⟨1164448,1594323,53,110370631988564284065189,151115727451828646838272,false,108⟩,
  ⟨278713,531441,54,4953271888290319216569,9444732965739290427392,false,101⟩,
  ⟨455860,531441,55,32406064840813664102801,37778931862957161709568,false,105⟩,
  ⟨160615,531441,56,2854442340348254677149,9444732965739290427392,false,106⟩,
  ⟨337762,4782969,48,1333930369391411441395,18889465931478580854784,false,106⟩,
  ⟨1932085,4782969,3,125016785112557241297417997,309485009821345068724781056,true,113⟩,
  ⟨3526408,4782969,57,456356910106011195078023152,618970019642690137449562112,true,119⟩,
  ⟨869203,1594323,34,2699632247308400182545074136,4951760157141521099596496896,false,121⟩,
  ⟨1400644,4782969,0,5664347612442153492722098,19342813113834066795298816,true,111⟩,
  ⟨2994967,4782969,0,12111951983720175757821554,19342813113834066795298816,false,111⟩,
  ⟨4589290,4782969,58,4639889088749549505730317,4835703278458516698824704,false,116⟩,
  ⟨514909,531441,4,4685276663897317527250127,4835703278458516698824704,true,117⟩,
  ⟨9712,59049,29,1590723852083763088392302,9671406556917033397649408,false,115⟩,
  ⟨29395,59049,48,150453938678836694404431,302231454903657293676544,false,110⟩,
  ⟨49078,177147,21,2679442741120595117830536,9671406556917033397649408,false,112⟩,
  ⟨108127,177147,49,5903244926759606250380339,9671406556917033397649408,false,112⟩,
  ⟨167176,177147,8,2281761778099654345732556,2417851639229258349412352,false,108⟩,
  ⟨16273,177147,59,6940949428724219095247,75557863725914323419136,false,108⟩,
  ⟨75322,177147,45,4112243712515711176741659,9671406556917033397649408,false,114⟩,
  ⟨134371,531441,60,9552143096555628006889,37778931862957161709568,false,104⟩,
  ⟨311518,531441,61,22145120384208015243412,37778931862957161709568,false,104⟩,
  ⟨488665,531441,62,34738097671860402479935,37778931862957161709568,false,104⟩,
  ⟨35956,177147,63,7668133810246238626464,37778931862957161709568,false,104⟩,
  ⟨95005,177147,64,20261111097898625862987,37778931862957161709568,false,104⟩,
  ⟨154054,177147,65,32854088385551013099510,37778931862957161709568,false,104⟩,
  ⟨55639,177147,66,370806028316573990790,1180591620717411303424,false,103⟩,
  ⟨114688,177147,67,24458770193782754941828,37778931862957161709568,false,104⟩,
  ⟨173737,531441,68,12061115716613002011,36893488147419103232,false,90⟩,
  ⟨350884,531441,69,779486243170753165499,1180591620717411303424,false,102⟩,
  ⟨528031,531441,70,36656774481559070832,36893488147419103232,false,90⟩,
  ⟨5338,1594323,71,505974170362387186884,151115727451828646838272,false,99⟩,
  ⟨536779,1594323,72,198741731722546625519,590295810358705651712,false,109⟩,
  ⟨1068220,1594323,73,395507001842115176090,590295810358705651712,false,109⟩,
  ⟨182485,531441,74,12972457915424177626683,37778931862957161709568,false,101⟩,
  ⟨359632,1594323,75,34087246937435419817611,151115727451828646838272,false,99⟩,
  ⟨891073,1594323,20,1351346497408719500219239,2417851639229258349412352,false,110⟩,
  ⟨1422514,1594323,76,134831065238654517709792,151115727451828646838272,false,99⟩,
  ⟨64387,531441,1,36617117789247355752026,302231454903657293676544,true,103⟩,
  ⟨241534,531441,77,549443744361865814576867,1208925819614629174706176,true,113⟩,
  ⟨418681,1594323,78,20318272374757167064439290,77371252455336267181195264,false,121⟩,
  ⟨950122,1594323,79,90056034882557140868823,151115727451828646838272,false,104⟩,
  ⟨1481563,1594323,80,140427944033166689814914,151115727451828646838272,false,104⟩,
  ⟨123436,177147,81,822637389331879551360,1180591620717411303424,false,97⟩,
  ⟨25021,531441,1,58284452295469741390030635,1237940039285380274899124224,true,115⟩,
  ⟨202168,4782969,0,209302725358783629491731348,4951760157141521099596496896,false,119⟩,
  ⟨1796491,4782969,82,232486180550744666169654333,618970019642690137449562112,false,123⟩,
  ⟨3390814,4782969,3,6856398756744396541450646,9671406556917033397649408,true,108⟩,
  ⟨733609,4782969,83,23734321824203381128548756,154742504910672534362390528,false,118⟩,
  ⟨2327932,4782969,0,39486832925436836183721043940212,81129638414606681695789005144064,false,133⟩,
  ⟨3922255,4782969,84,247843733915335424551059,302231454903657293676544,false,110⟩,
  ⟨1265050,1594323,9,479624220479821568384540,604462909807314587353088,false,105⟩,
  ⟨379315,1594323,85,575245971236364968309099,2417851639229258349412352,false,108⟩,
  ⟨910756,1594323,0,345299129411529437861632,604462909807314587353088,false,106⟩,
  ⟨1442197,1594323,24,273393383006983816822997,302231454903657293676544,false,111⟩,
  ⟨84070,531441,21,23905437689135849981138,151115727451828646838272,false,106⟩,
  ⟨261217,531441,49,74277346839745398927229,151115727451828646838272,false,106⟩,
  ⟨438364,531441,86,997194047922839582986562,1208925819614629174706176,false,109⟩,
  ⟨143119,531441,4,20836389925208251543808851,77371252455336267181195264,true,121⟩,
  ⟨320266,531441,87,5828350926290042575525959,9671406556917033397649408,false,117⟩,
  ⟨497413,531441,88,1158675598326918874633696612,1237940039285380274899124224,false,122⟩,
  ⟨44704,59049,89,7321927737664227324036395,9671406556917033397649408,false,118⟩,
  ⟨11899,59049,90,15225969491660485180624,75557863725914323419136,false,106⟩,
  ⟨31582,531441,91,18391915664254411504604148,309485009821345068724781056,false,106⟩,
  ⟨208729,531441,92,121553585604702767746197833,309485009821345068724781056,false,106⟩,
  ⟨385876,1594323,93,146298994495541096346212,604462909807314587353088,false,122⟩,
  ⟨917317,1594323,27,2782293048783834337044535,4835703278458516698824704,false,115⟩,
  ⟨1448758,1594323,88,562456850125227507624902106,618970019642690137449562112,false,121⟩,
  ⟨90631,4782969,48,46914790202433063927527367,2475880078570760549798248448,false,123⟩,
  ⟨1684954,4782969,3,851765771216816322129175,2417851639229258349412352,true,106⟩,
  ⟨3279277,4782969,8,1697501509249606763793026332,2475880078570760549798248448,false,118⟩,
  ⟨622072,1594323,3,29481131900966981253517,75557863725914323419136,true,101⟩,
  ⟨1153513,4782969,52,2332462356320928244333434,9671406556917033397649408,false,112⟩,
  ⟨2747836,4782969,21,5556264541959939376883236,9671406556917033397649408,false,112⟩,
  ⟨4342159,4782969,49,8780066727598950509433039,9671406556917033397649408,false,112⟩,
  ⟨267778,531441,91,2436575139346649268125967,4835703278458516698824704,true,100⟩,
  ⟨444925,531441,92,4048476232166154834400868,4835703278458516698824704,true,100⟩,
  ⟨149680,177147,94,31921275253132317748656,37778931862957161709568,true,101⟩,
  ⟨51265,177147,95,10932979773711672354452,37778931862957161709568,true,101⟩,
  ⟨110314,177147,96,367593079083813431108,590295810358705651712,false,101⟩,
  ⟨169363,177147,0,1183545240748570929643453535,1237940039285380274899124224,false,117⟩,
  ⟨18460,531441,0,86002483867843673523281780,2475880078570760549798248448,false,118⟩,
  ⟨195607,1594323,97,18540361397123830636719,151115727451828646838272,false,99⟩,
  ⟨727048,1594323,45,1102596328763734073324933,2417851639229258349412352,false,112⟩,
  ⟨1258489,1594323,1,954273437586743428231207,1208925819614629174706176,true,105⟩,
  ⟨372754,531441,4,847943946735848326849995,1208925819614629174706176,true,115⟩,
  ⟨77509,531441,96,2754976428037307409928,18889465931478580854784,false,106⟩,
  ⟨254656,4782969,3,263643028866509512614879702,4951760157141521099596496896,true,117⟩,
  ⟨1848979,4782969,98,239278718489210401560047153,618970019642690137449562112,false,115⟩,
  ⟨3443302,4782969,0,29202976497343339825937432720722,40564819207303340847894502572032,false,132⟩,
  ⟨786097,1594323,34,298036597368982206751725,604462909807314587353088,true,108⟩,
  ⟨1317538,1594323,99,15984775487085452881154647,19342813113834066795298816,false,116⟩,
  ⟨431803,4782969,8,873128033603680406553692,9671406556917033397649408,false,110⟩,
  ⟨2026126,4782969,82,262203534031532258502623805,618970019642690137449562112,false,123⟩,
  ⟨3620449,4782969,0,3748214991299431767886489310,4951760157141521099596496896,false,119⟩,
  ⟨963244,1594323,2,182599571451564136006590,302231454903657293676544,false,104⟩,
  ⟨1494685,4782969,85,377791186337044311865028,1208925819614629174706176,false,107⟩,
  ⟨3089008,4782969,100,24984526705341462509880092,38685626227668133590597632,false,120⟩,
  ⟨4683331,4782969,0,36991929148337409218827,37778931862957161709568,false,102⟩,
  ⟨136558,531441,3,77660895615669951189581,302231454903657293676544,true,103⟩,
  ⟨313705,531441,39,11417901690680899141232846,19342813113834066795298816,false,111⟩,
  ⟨490852,531441,101,69787133054527036743482,75557863725914323419136,false,111⟩,
  ⟨38143,531441,78,11106359127320693830850080,154742504910672534362390528,false,122⟩,
  ⟨215290,531441,6,122435925971767328030551,302231454903657293676544,true,111⟩,
  ⟨392437,531441,1,28567007266942262518110890,38685626227668133590597632,true,110⟩,
  ⟨97192,177147,34,10612489044023282451666653,19342813113834066795298816,false,113⟩,
  ⟨156241,531441,0,5686697805100434905588090,19342813113834066795298816,false,111⟩,
  ⟨333388,1594323,78,252797962007884524389352,1208925819614629174706176,false,115⟩,
  ⟨864829,4782969,102,6994914508936116436886132,38685626227668133590597632,false,118⟩,
  ⟨2459152,4782969,9,4972530812873040241771342,9671406556917033397649408,false,109⟩,
  ⟨4053475,4782969,103,32785331994048205497284507,38685626227668133590597632,false,118⟩,
  ⟨1396270,1594323,0,4234994033670549230107102,4835703278458516698824704,false,109⟩,
  ⟨510535,531441,4,37163813095312958871576351,38685626227668133590597632,true,120⟩,
  ⟨57826,1594323,96,179600672137612352709264793,4951760157141521099596496896,false,124⟩,
  ⟨589267,1594323,0,1830187391184786052574763759,4951760157141521099596496896,false,119⟩,
  ⟨1120708,1594323,0,870193527557989938110066762,1237940039285380274899124224,false,117⟩,
  ⟨234973,1594323,96,5701533165260444682274238,38685626227668133590597632,false,117⟩,
  ⟨766414,1594323,104,9080440384676020123277,18889465931478580854784,false,104⟩,
  ⟨1297855,1594323,82,31491950650372533742672429,38685626227668133590597632,false,119⟩,
  ⟨412120,1594323,105,39062250310335128355497,151115727451828646838272,false,99⟩,
  ⟨943561,1594323,106,2861893102750229673650816,4835703278458516698824704,false,118⟩,
  ⟨1475002,1594323,2,286322828516463055355245819,309485009821345068724781056,false,114⟩,
  ⟨116875,177147,107,6085248232419946928,9223372036854775808,false,98⟩,
  ⟨175924,531441,0,102449572652767886960717103,309485009821345068724781056,false,115⟩,
  ⟨353071,4782969,4,1427855851341779466682707,19342813113834066795298816,true,119⟩,
  ⟨1947394,4782969,39,30763516494608600514774,75557863725914323419136,false,103⟩,
  ⟨3541717,4782969,4,57292258375591295987527703,77371252455336267181195264,true,121⟩,
  ⟨884512,4782969,48,3662906683836880440370432455,19807040628566084398385987584,false,126⟩,
  ⟨2478835,4782969,0,5012330839856237910074424,9671406556917033397649408,false,110⟩,
  ⟨4073158,4782969,96,8236133025495249042624226,9671406556917033397649408,false,115⟩,
  ⟨1415953,14348907,0,244320373995824112785739870,2475880078570760549798248448,false,118⟩,
  ⟨6198922,43046721,3,174090776940008294713294,1208925819614629174706176,true,105⟩,
  ⟨20547829,129140163,108,98485939224726986458798272,618970019642690137449562112,false,120⟩,
  ⟨63594550,129140163,1,304809279105623698941985650,618970019642690137449562112,true,114⟩,
  ⟨106641271,129140163,109,8178121903784326582802768217,9903520314283042199192993792,true,130⟩,
  ⟨34896736,43046721,24,980041323349761077850745,1208925819614629174706176,false,113⟩,
  ⟨10981891,129140163,99,13159077035020818143411380,154742504910672534362390528,false,119⟩,
  ⟨54028612,129140163,24,16184978001311249066052053,38685626227668133590597632,false,118⟩,
  ⟨97075333,387420489,110,19386791162578195730834175,77371252455336267181195264,false,112⟩,
  ⟨226215496,387420489,111,11294302161922571197808149,19342813113834066795298816,true,116⟩,
  ⟨355355659,387420489,112,70967626132802373851631018,77371252455336267181195264,false,120⟩,
  ⟨25330798,43046721,96,11655432457636688966531965065,19807040628566084398385987584,false,126⟩,
  ⟨39679705,43046721,0,4564444833456345941498486528,4951760157141521099596496896,false,119⟩,
  ⟨3010276,4782969,85,95108305756290233660276,151115727451828646838272,false,104⟩,
  ⟨4604599,4782969,113,1163841719255198260850937,1208925819614629174706176,false,112⟩,
  ⟨530218,531441,88,19298307033354037465243475,19342813113834066795298816,false,116⟩,
  ⟨1590,1594323,29,2469480214311641509142394,2475880078570760549798248448,false,123⟩,
  ⟨533031,1594323,0,1616724296363082991097463,4835703278458516698824704,false,109⟩,
  ⟨1064472,1594323,114,50447271705977946208942,75557863725914323419136,true,104⟩,
  ⟨178737,531441,4,106585830421314787130904906867,316912650057057350374175801344,true,133⟩,
  ⟨355884,1594323,40,2158847864179828938011567,9671406556917033397649408,false,117⟩,
  ⟨887325,4782969,96,28707466932367147042994468,154742504910672534362390528,false,119⟩,
  ⟨2481648,4782969,8,313626179306997363921059,604462909807314587353088,false,106⟩,
  ⟨4075971,4782969,48,515113815909435559705422,604462909807314587353088,false,111⟩,
  ⟨1418766,1594323,34,34425808941831404812445064,38685626227668133590597632,false,114⟩,
  ⟨60639,531441,96,8828319598462412744949145,77371252455336267181195264,false,118⟩,
  ⟨237786,531441,0,34618737083574501805347567,77371252455336267181195264,false,113⟩,
  ⟨414933,1594323,4,10068192428114431810957663,38685626227668133590597632,true,120⟩,
  ⟨946374,1594323,115,2870425146333809542644563,4835703278458516698824704,false,114⟩,
  ⟨1477815,1594323,116,35858609913226520871356085,38685626227668133590597632,false,107⟩,
  ⟨119688,1594323,0,363023446392356439550320,4835703278458516698824704,false,109⟩,
  ⟨651129,4782969,96,168526894012745557830418140,1237940039285380274899124224,false,122⟩,
  ⟨2245452,4782969,0,581173573774538982796791066,1237940039285380274899124224,false,117⟩,
  ⟨3839775,4782969,117,121315948918009327119527,151115727451828646838272,false,112⟩,
  ⟨1182570,4782969,0,1195608544010455857366670,4835703278458516698824704,false,109⟩,
  ⟨2776893,4782969,118,87734676150936294488800,151115727451828646838272,true,107⟩,
  ⟨4371216,4782969,9,1131369146790263549418625870,1237940039285380274899124224,false,116⟩,
  ⟨296835,531441,115,10803885727986299539703290,19342813113834066795298816,false,116⟩,
  ⟨473982,531441,0,33694316600125628525003,37778931862957161709568,false,102⟩,
  ⟨21273,59049,119,54441487140503001140127,151115727451828646838272,false,103⟩,
  ⟨40956,59049,120,104813396291112550086218,151115727451828646838272,false,103⟩,
  ⟨8151,59049,121,20860214373429968509400,151115727451828646838272,false,103⟩,
  ⟨27834,59049,122,284928494096158069821950,604462909807314587353088,false,118⟩,
  ⟨47517,59049,3,60802016337324533200790,75557863725914323419136,true,101⟩,
  ⟨14712,59049,123,36768408942350082836,147573952589676412928,false,96⟩,
  ⟨34395,177147,124,28653242157414073493,147573952589676412928,false,96⟩,
  ⟨93444,177147,82,159425658239603120406077,302231454903657293676544,false,112⟩,
  ⟨152493,177147,125,127035877217198348778,147573952589676412928,false,96⟩,
  ⟨54078,177147,126,45050348000711452707,147573952589676412928,false,96⟩,
  ⟨113127,177147,127,94241665530603590349,147573952589676412928,false,96⟩,
  ⟨172176,531441,128,3133341325950882676575649,9671406556917033397649408,false,118⟩,
  ⟨349323,531441,9,397321469474368363070347,604462909807314587353088,false,105⟩,
  ⟨526470,531441,96,2395236424307226235418881,2417851639229258349412352,false,113⟩,
  ⟨3777,6561,129,2654971650990314291,4611686018427387904,false,93⟩,
  ⟨5964,6561,130,4192200323799443592,4611686018427387904,false,93⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover964_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.split (.split (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.leaf 4) (.split (.leaf 5) (.leaf 6) (.leaf 7))) (.leaf 8) (.leaf 9)) (.split (.leaf 10) (.leaf 11) (.leaf 12))) (.leaf 13) (.leaf 14)) (.split (.leaf 15) (.leaf 16) (.leaf 17)) (.split (.split (.split (.leaf 18) (.leaf 19) (.leaf 20)) (.leaf 21) (.split (.leaf 22) (.leaf 23) (.split (.leaf 24) (.leaf 25) (.leaf 26)))) (.split (.leaf 27) (.leaf 28) (.split (.leaf 29) (.leaf 30) (.leaf 31))) (.leaf 32))) (.split (.split (.split (.split (.split (.leaf 33) (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.leaf 37)) (.leaf 38) (.leaf 39)) (.leaf 40) (.split (.leaf 41) (.leaf 42) (.leaf 43))) (.split (.leaf 44) (.leaf 45) (.split (.split (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.split (.leaf 49) (.leaf 50) (.leaf 51)) (.leaf 52)) (.leaf 53) (.leaf 54))) (.split (.leaf 55) (.split (.split (.split (.leaf 56) (.leaf 57) (.split (.split (.split (.leaf 58) (.leaf 59) (.leaf 60)) (.split (.leaf 61) (.leaf 62) (.leaf 63)) (.split (.leaf 64) (.leaf 65) (.leaf 66))) (.leaf 67) (.leaf 68))) (.split (.leaf 69) (.leaf 70) (.leaf 71)) (.leaf 72)) (.leaf 73) (.leaf 74)) (.split (.leaf 75) (.split (.split (.leaf 76) (.leaf 77) (.leaf 78)) (.leaf 79) (.split (.leaf 80) (.leaf 81) (.leaf 82))) (.leaf 83)))) (.split (.leaf 84) (.leaf 85) (.split (.leaf 86) (.leaf 87) (.leaf 88))) (.split (.split (.leaf 89) (.leaf 90) (.split (.leaf 91) (.leaf 92) (.leaf 93))) (.split (.leaf 94) (.leaf 95) (.leaf 96)) (.split (.leaf 97) (.leaf 98) (.split (.leaf 99) (.leaf 100) (.leaf 101))))) (.split (.split (.split (.split (.split (.leaf 102) (.leaf 103) (.leaf 104)) (.leaf 105) (.split (.leaf 106) (.leaf 107) (.leaf 108))) (.split (.leaf 109) (.leaf 110) (.split (.leaf 111) (.leaf 112) (.leaf 113))) (.leaf 114)) (.split (.split (.leaf 115) (.split (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.leaf 122)) (.split (.leaf 123) (.leaf 124) (.leaf 125))) (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.split (.leaf 129) (.leaf 130) (.leaf 131))) (.leaf 132)) (.split (.leaf 133) (.split (.split (.leaf 134) (.leaf 135) (.split (.leaf 136) (.leaf 137) (.leaf 138))) (.split (.split (.split (.leaf 139) (.leaf 140) (.leaf 141)) (.leaf 142) (.split (.leaf 143) (.leaf 144) (.leaf 145))) (.leaf 146) (.leaf 147)) (.leaf 148)) (.split (.leaf 149) (.leaf 150) (.leaf 151))) (.split (.split (.split (.leaf 152) (.split (.leaf 153) (.leaf 154) (.leaf 155)) (.leaf 156)) (.split (.leaf 157) (.split (.split (.leaf 158) (.leaf 159) (.leaf 160)) (.leaf 161) (.leaf 162)) (.split (.split (.leaf 163) (.leaf 164) (.leaf 165)) (.leaf 166) (.split (.leaf 167) (.leaf 168) (.leaf 169)))) (.split (.leaf 170) (.leaf 171) (.leaf 172))) (.split (.split (.leaf 173) (.leaf 174) (.leaf 175)) (.leaf 176) (.split (.leaf 177) (.split (.leaf 178) (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.leaf 182)) (.leaf 183))) (.split (.split (.split (.leaf 184) (.leaf 185) (.leaf 186)) (.split (.leaf 187) (.leaf 188) (.leaf 189)) (.split (.leaf 190) (.leaf 191) (.leaf 192))) (.leaf 193) (.split (.leaf 194) (.split (.split (.leaf 195) (.leaf 196) (.leaf 197)) (.split (.leaf 198) (.leaf 199) (.leaf 200)) (.split (.split (.leaf 201) (.split (.leaf 202) (.split (.leaf 203) (.leaf 204) (.leaf 205)) (.leaf 206)) (.split (.split (.leaf 207) (.leaf 208) (.split (.leaf 209) (.leaf 210) (.leaf 211))) (.leaf 212) (.leaf 213))) (.leaf 214) (.leaf 215))) (.leaf 216))))))
theorem sector964_2187 : Span 964 2187 := section_paid cover964_2187 paths (by decide +kernel)
private def cover1590_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.split (.leaf 217) (.leaf 218) (.leaf 219)) (.leaf 220) (.split (.leaf 221) (.split (.leaf 222) (.leaf 223) (.leaf 224)) (.leaf 225))) (.split (.leaf 226) (.leaf 227) (.split (.leaf 228) (.leaf 229) (.leaf 230))) (.split (.split (.leaf 231) (.split (.leaf 232) (.leaf 233) (.leaf 234)) (.split (.leaf 235) (.leaf 236) (.leaf 237))) (.leaf 238) (.leaf 239))) (.leaf 240) (.leaf 241)) (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.split (.leaf 245) (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.split (.leaf 249) (.leaf 250) (.split (.leaf 251) (.leaf 252) (.leaf 253))))) (.leaf 254) (.leaf 255))
theorem sector1590_2187 : Span 1590 2187 := section_paid cover1590_2187 paths (by decide +kernel)
#print axioms sector964_2187
end CollatzConjecture.Row314Shared32DirectPage0204
