import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C67
import Collatz.Community.Ledger.Row314Common34C68
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F12
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F28
import Collatz.Community.Ledger.Row314Common34F31
import Collatz.Community.Ledger.Row314Common34F33
import Collatz.Community.Ledger.Row314Exact30ComplementWallet016
import Collatz.Community.Ledger.Row314Exact30ComplementWallet068
import Collatz.Community.Ledger.Row314Exact30ComplementWallet077
import Collatz.Community.Ledger.Row314Exact30ComplementWallet100
import Collatz.Community.Ledger.Row314Exact30ComplementWallet222
import Collatz.Community.Ledger.Row314Exact30PositiveWallet013
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Carry025
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor018

namespace CollatzConjecture.Row314Shared32DirectPage0544
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(82054629010,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1983 k⟩
private def p1 : Price := ⟨(5685800338,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2081 k⟩
private def p2 : Price := ⟨(485582482,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry99 k⟩
private def p3 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p4 : Price := ⟨(41780242,150994944),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry158 k⟩
private def p5 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p6 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p7 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p8 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p9 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p10 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p11 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p12 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p13 : Price := ⟨(11433045394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry96 k⟩
private def p14 : Price := ⟨(72658357138,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry381 k⟩
private def p15 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p16 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p17 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p18 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p19 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p20 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p21 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p22 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p23 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p24 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p25 : Price := ⟨(565503634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry281 k⟩
private def p26 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p27 : Price := ⟨(1018488466,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry310 k⟩
private def p28 : Price := ⟨(1773463186,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1269 k⟩
private def p29 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p30 : Price := ⟨(4939778962,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry406 k⟩
private def p31 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p32 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p33 : Price := ⟨(113803494706,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet405 k⟩
private def p34 : Price := ⟨(5270234770,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry486 k⟩
private def p35 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p36 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p37 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p38 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p39 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p40 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p41 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p42 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p43 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p44 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p45 : Price := ⟨(90143143570,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1860 k⟩
private def p46 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p47 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p48 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p49 : Price := ⟨(252200615952178,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1077 k⟩
private def p50 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p51 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p52 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p53 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p54 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p55 : Price := ⟨(1827343841771314,2533274790395904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray332 k⟩
private def p56 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p57 : Price := ⟨(42613383826,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1653 k⟩
private def p58 : Price := ⟨(932935762,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry59 k⟩
private def p59 : Price := ⟨(68228790994,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1056 k⟩
private def p60 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p61 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p62 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p63 : Price := ⟨(64611458866,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet101 k⟩
private def p64 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p65 : Price := ⟨(108151590610,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry639 k⟩
private def p66 : Price := ⟨(485159042098,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet248 k⟩
private def p67 : Price := ⟨(2444166802,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry416 k⟩
private def p68 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p69 : Price := ⟨(6068045458,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry443 k⟩
private def p70 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p71 : Price := ⟨(909708562,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry319 k⟩
private def p72 : Price := ⟨(10365650578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1067 k⟩
private def p73 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p74 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p75 : Price := ⟨(11032602418,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet193 k⟩
private def p76 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p77 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p78 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p79 : Price := ⟨(1852272658,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry361 k⟩
private def p80 : Price := ⟨(101322818866,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet205 k⟩
private def p81 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p82 : Price := ⟨(4745217682,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry438 k⟩
private def p83 : Price := ⟨(33736246930,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry272 k⟩
private def p84 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p85 : Price := ⟨(18998451508340530,20266198323167232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray5337 k⟩
private def p86 : Price := ⟨(53861332690,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1041 k⟩
private def p87 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p88 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p89 : Price := ⟨(630907976733490,712483534798848),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet503 k⟩
private def p90 : Price := ⟨(2703173266,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry468 k⟩
private def p91 : Price := ⟨(4515112594,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry467 k⟩
private def p92 : Price := ⟨(115877496466,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2083 k⟩
private def p93 : Price := ⟨(10058197906,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry112 k⟩
private def p94 : Price := ⟨(29385550738,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry260 k⟩
private def p95 : Price := ⟨(14408894098,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry673 k⟩
private def p96 : Price := ⟨(93037927186,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2422 k⟩
private def p97 : Price := ⟨(582511186,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry791 k⟩
private def p98 : Price := ⟨(134972481682,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2175 k⟩
private def p99 : Price := ⟨(19008364690,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2176 k⟩
private def p100 : Price := ⟨(29728319122,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1538 k⟩
private def p101 : Price := ⟨(3411438994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry244 k⟩
private def p102 : Price := ⟨(15232804498,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry82 k⟩
private def p103 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p104 : Price := ⟨(1016751826,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry670 k⟩
private def p105 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p106 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p107 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p108 : Price := ⟨(265869015346,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet897 k⟩
private def p109 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p110 : Price := ⟨(59942683666,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry325 k⟩
private def p111 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p112 : Price := ⟨(9824523058,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet324 k⟩
private def p113 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p114 : Price := ⟨(110936277298,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet436 k⟩
private def p115 : Price := ⟨(3718433267506,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1018 k⟩
private def p116 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p117 : Price := ⟨(2497707661618,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet420 k⟩
private def p118 : Price := ⟨(3952834642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry423 k⟩
private def p119 : Price := ⟨(13450651282,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1868 k⟩
private def p120 : Price := ⟨(895361842,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet254 k⟩
private def p121 : Price := ⟨(117847833490,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1277 k⟩
private def p122 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p123 : Price := ⟨(1691399890,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry500 k⟩
private def p124 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p125 : Price := ⟨(42287183506,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry656 k⟩
private def p126 : Price := ⟨(1488249128242,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray399 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126]
private def entries : Array Entry := #[
  ⟨1901,59049,0,76023065050513442165,2361183241434822606848,false,100⟩,
  ⟨21584,531441,1,3068743628546800513594,75557863725914323419136,false,107⟩,
  ⟨198731,531441,2,113018792815406299946556,302231454903657293676544,false,102⟩,
  ⟨375878,531441,3,53440652779156349459684,75557863725914323419136,true,111⟩,
  ⟨80633,177147,4,2149511591309073500864,4722366482869645213696,false,96⟩,
  ⟨139682,177147,5,30504007698559974649277254,38685626227668133590597632,true,110⟩,
  ⟨41267,59049,6,3379497422862462662105086,4835703278458516698824704,false,114⟩,
  ⟨8462,1594323,7,821328120292290431581532,154742504910672534362390528,false,105⟩,
  ⟨539903,4782969,8,34934775393677645701585697,309485009821345068724781056,false,117⟩,
  ⟨2134226,4782969,9,138096445334126001943179383,309485009821345068724781056,false,117⟩,
  ⟨3728549,4782969,10,241258115274574358184773068,309485009821345068724781056,false,117⟩,
  ⟨1071344,1594323,11,3249468689398145208536725,4835703278458516698824704,false,109⟩,
  ⟨185609,531441,12,1688900604096907794235684,4835703278458516698824704,false,117⟩,
  ⟨362756,531441,3,25787513257159479378988,37778931862957161709568,true,110⟩,
  ⟨67511,177147,13,7198826666608250977176,18889465931478580854784,false,105⟩,
  ⟨126560,531441,9,143950029977967409018006,604462909807314587353088,false,108⟩,
  ⟨303707,531441,8,345437666580405604802368,604462909807314587353088,false,108⟩,
  ⟨480854,531441,14,1068213482778991798020,1180591620717411303424,false,103⟩,
  ⟨28145,531441,15,1953885137190183527,36893488147419103232,true,98⟩,
  ⟨205292,4782969,16,207555636169033033511062,4835703278458516698824704,false,114⟩,
  ⟨1799615,4782969,17,454864182247134649946482,1208925819614629174706176,false,107⟩,
  ⟨3393938,4782969,18,439213801191429653255790711,618970019642690137449562112,false,116⟩,
  ⟨736733,4782969,19,2979424001768806222410778,19342813113834066795298816,false,127⟩,
  ⟨2331056,4782969,20,9427028373046828487510243,19342813113834066795298816,true,109⟩,
  ⟨3925379,4782969,21,1015976495636790448167030179,1237940039285380274899124224,false,124⟩,
  ⟨1268174,1594323,22,7692938188292220466165979,9671406556917033397649408,false,116⟩,
  ⟨382439,1594323,23,579983636390133811312410,2417851639229258349412352,false,112⟩,
  ⟨913880,4782969,5,118266383598923656059716790,618970019642690137449562112,true,114⟩,
  ⟨2508203,4782969,24,162294861739910184271454420,309485009821345068724781056,false,115⟩,
  ⟨4102526,4782969,17,8494609013771473296417530718,9903520314283042199192993792,false,120⟩,
  ⟨1445321,1594323,3,561122490677667680662351775,618970019642690137449562112,true,124⟩,
  ⟨87194,1594323,25,132233332829160042902713,2417851639229258349412352,false,105⟩,
  ⟨618635,1594323,26,30021884135645210433285140,77371252455336267181195264,true,106⟩,
  ⟨1150076,1594323,27,1744134425648665609177614,2417851639229258349412352,false,105⟩,
  ⟨264341,4782969,28,133627838321914767982843,2417851639229258349412352,false,105⟩,
  ⟨1858664,4782969,29,481064132982613786173581441,1237940039285380274899124224,false,122⟩,
  ⟨3452987,4782969,17,893710812744407211139963559,1237940039285380274899124224,false,117⟩,
  ⟨795782,1594323,21,18414826375968888657,36893488147419103232,false,99⟩,
  ⟨1327223,1594323,30,503196151946312467555858,604462909807314587353088,false,106⟩,
  ⟨441488,531441,31,30648820362960597152,36893488147419103232,false,100⟩,
  ⟨146243,177147,16,1996050541872193169261889,2417851639229258349412352,false,113⟩,
  ⟨47828,177147,20,637499639833273304719,2361183241434822606848,true,96⟩,
  ⟨106877,531441,32,30390628699979680149379,151115727451828646838272,false,97⟩,
  ⟨284024,531441,33,315478663478864176154,590295810358705651712,true,105⟩,
  ⟨461171,531441,34,16391805875149847255195,18889465931478580854784,true,104⟩,
  ⟨165926,177147,35,8846487203159286837139,9444732965739290427392,false,100⟩,
  ⟨15023,59049,24,586650832066435133,2305843009213693952,false,88⟩,
  ⟨34706,531441,5,315799673176588237779286,4835703278458516698824704,true,107⟩,
  ⟨211853,4782969,36,52292229980362787652,1180591620717411303424,false,93⟩,
  ⟨1806176,4782969,17,119674638619054672740558067578,316912650057057350374175801344,false,125⟩,
  ⟨3400499,4782969,3,3520502947469902961436718889,4951760157141521099596496896,true,127⟩,
  ⟨743294,1594323,15,8806515682883607425623,18889465931478580854784,true,107⟩,
  ⟨1274735,43046721,6,2237482122475526080575,75557863725914323419136,false,108⟩,
  ⟨15623642,43046721,37,219387493582242404428966,604462909807314587353088,false,113⟩,
  ⟨29972549,43046721,17,55164945063566455631161481903,79228162514264337593543950336,false,123⟩,
  ⟨6057704,14348907,38,2090493604182841931515294561,4951760157141521099596496896,false,124⟩,
  ⟨10840673,43046721,39,319238854248961333877827645110,1267650600228229401496703205376,false,131⟩,
  ⟨25189580,129140163,40,471616779534046046602499,2417851639229258349412352,false,116⟩,
  ⟨68236301,129140163,41,669813218184422400846699553272,1267650600228229401496703205376,false,126⟩,
  ⟨111283022,129140163,39,133345143830627303224153721,154742504910672534362390528,false,118⟩,
  ⟨39538487,43046721,29,142131256640761019068476946,154742504910672534362390528,false,119⟩,
  ⟨2869058,14348907,42,990102458151392798271615939,4951760157141521099596496896,false,119⟩,
  ⟨7652027,43046721,3,110028715716606937422380311,618970019642690137449562112,true,124⟩,
  ⟨22000934,43046721,20,1265408222390014599622268816,2475880078570760549798248448,true,116⟩,
  ⟨36349841,43046721,43,4083401527175002831162148,4835703278458516698824704,true,114⟩,
  ⟨12434996,43046721,42,1430425298748580066000875343,4951760157141521099596496896,false,119⟩,
  ⟨26783903,43046721,44,49296192284732060253861991528,79228162514264337593543950336,false,128⟩,
  ⟨41132810,43046721,45,4620701891448171353253782,4835703278458516698824704,false,111⟩,
  ⟨4463381,4782969,46,4620894093501352094680384866,4951760157141521099596496896,false,121⟩,
  ⟨389000,1594323,17,37755753160699726616842730,154742504910672534362390528,false,114⟩,
  ⟨920441,1594323,16,178673176261847809475280926,309485009821345068724781056,false,120⟩,
  ⟨1451882,4782969,47,48099813751858545615679883860,158456325028528675187087900672,false,136⟩,
  ⟨3046205,4782969,19,769947729197449524012572,1208925819614629174706176,false,123⟩,
  ⟨4640528,4782969,24,600536577229990868777624458,618970019642690137449562112,false,116⟩,
  ⟨93755,531441,48,3332422021288112343245,18889465931478580854784,false,108⟩,
  ⟨270902,1594323,49,401204611046429415062,2361183241434822606848,false,116⟩,
  ⟨802343,1594323,24,2433568136242593008323480,4835703278458516698824704,false,109⟩,
  ⟨1333784,1594323,50,8090938458124197149196820,9671406556917033397649408,false,118⟩,
  ⟨448049,4782969,5,463860875160322035759867350,4951760157141521099596496896,true,117⟩,
  ⟨2042372,4782969,24,258111278589782194290201,604462909807314587353088,false,106⟩,
  ⟨3636695,4782969,44,3765034313254669435490867108,4951760157141521099596496896,false,124⟩,
  ⟨979490,4782969,51,3868318360046564492728,18889465931478580854784,false,99⟩,
  ⟨2573813,4782969,17,2602190592991426076413278,4835703278458516698824704,false,109⟩,
  ⟨4168136,4782969,20,134850933945949812566021887,154742504910672534362390528,true,112⟩,
  ⟨1510931,4782969,3,391063005297942792250883199,1237940039285380274899124224,true,125⟩,
  ⟨3105254,4782969,52,12263636551814822650409,18889465931478580854784,false,99⟩,
  ⟨4699577,4782969,17,1245548917577246353596036344222,1267650600228229401496703205376,false,127⟩,
  ⟨152804,531441,53,347600100430731320490637,1208925819614629174706176,false,100⟩,
  ⟨329951,1594323,8,2001534329694953898824914,9671406556917033397649408,false,112⟩,
  ⟨861392,1594323,54,10205735381511650451903,18889465931478580854784,false,109⟩,
  ⟨1392833,1594323,55,2014431643717998543,2305843009213693952,false,109⟩,
  ⟨507098,1594323,16,3076135058241290943008237,9671406556917033397649408,false,115⟩,
  ⟨1038539,4782969,56,67199330601389888805950259,309485009821345068724781056,false,120⟩,
  ⟨2632862,4782969,17,1362888004334705960380349846,2475880078570760549798248448,false,118⟩,
  ⟨4227185,4782969,5,273522670482286601289138818,309485009821345068724781056,true,113⟩,
  ⟨1569980,1594323,57,581282924164997144049,590295810358705651712,false,102⟩,
  ⟨54389,531441,58,60412572583127166155,590295810358705651712,false,95⟩,
  ⟨231536,1594323,59,2743230322162087645075,18889465931478580854784,false,106⟩,
  ⟨762977,4782969,60,48211834485270833404463,302231454903657293676544,true,106⟩,
  ⟨2357300,4782969,61,38132647113341422411941131,77371252455336267181195264,false,112⟩,
  ⟨3951623,4782969,3,16364304537204098936918925988,19807040628566084398385987584,true,129⟩,
  ⟨1294418,4782969,62,41878070913200059410017634,154742504910672534362390528,false,116⟩,
  ⟨2888741,4782969,3,373835623533696950123253769,618970019642690137449562112,true,124⟩,
  ⟨4483064,4782969,17,2376331114146175642035999871822,2535301200456458802993406410752,false,128⟩,
  ⟨408683,1594323,63,2364287045949293058,9223372036854775808,true,96⟩,
  ⟨940124,1594323,64,11138548513930345802757,18889465931478580854784,false,108⟩,
  ⟨1471565,1594323,65,17435037157756539421018,18889465931478580854784,false,108⟩,
  ⟨113438,177147,66,6048047805903200784578,9444732965739290427392,false,109⟩,
  ⟨172487,531441,17,6278002092589259157305722,19342813113834066795298816,false,111⟩,
  ⟨349634,1594323,67,33139600166321045370847,151115727451828646838272,false,104⟩,
  ⟨881075,1594323,68,5344736596283558036284026,9671406556917033397649408,false,112⟩,
  ⟨1412516,1594323,69,133883418467540143263028,151115727451828646838272,false,104⟩,
  ⟨526781,1594323,70,25564281113527071583339816,77371252455336267181195264,false,120⟩,
  ⟨1058222,1594323,18,12537768212558388829037,18889465931478580854784,false,101⟩,
  ⟨1589663,1594323,71,1177141053524036402956,1180591620717411303424,true,99⟩,
  ⟨4088,59049,72,5231177478872516201862,75557863725914323419136,false,102⟩,
  ⟨23771,4782969,73,384532632388611674704984,77371252455336267181195264,false,118⟩,
  ⟨1618094,4782969,74,104699800470002802940413774,309485009821345068724781056,false,121⟩,
  ⟨3212417,4782969,75,207861470410451159182007463,309485009821345068724781056,false,119⟩,
  ⟨555212,4782969,5,8981338460759308028171094,77371252455336267181195264,true,111⟩,
  ⟨2149535,4782969,21,543308686654240579508899,1208925819614629174706176,false,114⟩,
  ⟨3743858,4782969,17,62015665593327089816543238512,79228162514264337593543950336,false,123⟩,
  ⟨1086653,1594323,35,210937731469560052579646943,309485009821345068724781056,false,115⟩,
  ⟨200918,531441,76,1785352244666112923141,4722366482869645213696,false,106⟩,
  ⟨378065,1594323,17,4586802388476806932761839,19342813113834066795298816,false,111⟩,
  ⟨909506,4782969,16,58850169385359089055260478,309485009821345068724781056,false,120⟩,
  ⟨2503829,4782969,17,162011839325807445296854164,309485009821345068724781056,false,115⟩,
  ⟨4098152,4782969,17,135768836744322970387685586258,158456325028528675187087900672,false,124⟩,
  ⟨1440947,1594323,3,17482011131032851462961049,19342813113834066795298816,true,119⟩,
  ⟨82820,4782969,77,1339733279985355713978445,77371252455336267181195264,false,120⟩,
  ⟨1677143,4782969,42,847817211409295149199291,2417851639229258349412352,false,108⟩,
  ⟨3271466,4782969,78,826883878909523966168369,1208925819614629174706176,false,106⟩,
  ⟨614261,1594323,8,476953877201090499237367502,1237940039285380274899124224,false,119⟩,
  ⟨1145702,1594323,5,444800278481441962101871958,618970019642690137449562112,true,114⟩,
  ⟨259967,531441,73,147843816425704259711754,302231454903657293676544,false,110⟩,
  ⟨437114,4782969,6,7240639657539399628414027207,79228162514264337593543950336,false,128⟩,
  ⟨2031437,4782969,61,8215338662669477252505382,19342813113834066795298816,false,110⟩,
  ⟨3625760,4782969,29,7331471516973749758802497,9671406556917033397649408,false,115⟩,
  ⟨968555,1594323,17,2937701811363096806829234,4835703278458516698824704,false,109⟩,
  ⟨1499996,1594323,6,72793646466921637969664455,77371252455336267181195264,false,118⟩,
  ⟨141869,177147,79,945483643260447591214,1180591620717411303424,false,99⟩,
  ⟨43454,531441,9,790799454285967148770838,9671406556917033397649408,false,112⟩,
  ⟨220601,531441,8,4014601639924978281320640,9671406556917033397649408,false,112⟩,
  ⟨397748,531441,10,7238403825563989413870443,9671406556917033397649408,false,112⟩,
  ⟨102503,177147,80,5465039598141516190295,9444732965739290427392,false,108⟩,
  ⟨161552,531441,60,358886830002275541642,1180591620717411303424,false,98⟩,
  ⟨338699,531441,5,100987749941537216424945131990,158456325028528675187087900672,true,122⟩,
  ⟨515846,1594323,3,200268912696675488047720487,618970019642690137449562112,true,124⟩,
  ⟨1047287,1594323,11,99265686664446338020238,151115727451828646838272,false,104⟩,
  ⟨1578728,1594323,81,299275191630111773932664,302231454903657293676544,true,113⟩,
  ⟨10649,19683,82,1277483969122572596207,2361183241434822606848,false,100⟩,
  ⟨17210,19683,83,2064545049600846798489,2361183241434822606848,false,100⟩,
  ⟨6275,19683,84,752776582137056461351,2361183241434822606848,false,100⟩,
  ⟨12836,177147,41,21899913423862480549467,302231454903657293676544,true,104⟩,
  ⟨71885,1594323,8,872133203378357891140648,19342813113834066795298816,false,113⟩,
  ⟨603326,1594323,85,55845165822268525361,147573952589676412928,false,118⟩,
  ⟨1134767,1594323,86,215114717905225037833432,302231454903657293676544,false,108⟩,
  ⟨249032,531441,16,18128007962826191877043065,38685626227668133590597632,false,117⟩,
  ⟨426179,531441,17,969475522043194887726322,1208925819614629174706176,false,107⟩,
  ⟨130934,1594323,9,1588533689075915920595941,19342813113834066795298816,false,113⟩,
  ⟨662375,1594323,87,2009034515088484546423945,4835703278458516698824704,false,108⟩,
  ⟨1193816,1594323,88,3620935607907990112698847,4835703278458516698824704,false,108⟩,
  ⟨308081,1594323,89,912532994670065920156,4722366482869645213696,false,115⟩,
  ⟨839522,1594323,90,2546334879361653068515579,4835703278458516698824704,false,108⟩,
  ⟨1370963,1594323,91,4158235972181158634790480,4835703278458516698824704,false,108⟩,
  ⟨485228,531441,5,8830404904891896145993869,9671406556917033397649408,true,108⟩,
  ⟨32519,59049,92,1300340301350051090160,2361183241434822606848,false,100⟩,
  ⟨52202,177147,3,93388756964352768932241844559,316912650057057350374175801344,true,133⟩,
  ⟨111251,177147,93,741430770543857983215,1180591620717411303424,false,101⟩,
  ⟨170300,177147,94,1134961310782995084356,1180591620717411303424,false,101⟩,
  ⟨19397,19683,95,2326898743093604865917,2361183241434822606848,false,100⟩,
  ⟨948,19683,17,7279795442826015715874,151115727451828646838272,true,104⟩,
  ⟨7509,19683,5,230606818373742258647854,604462909807314587353088,true,104⟩,
  ⟨14070,19683,11,432094454976180454432222,604462909807314587353088,false,106⟩,
  ⟨3135,1594323,26,9509306400538284259248,4835703278458516698824704,false,102⟩,
  ⟨534576,1594323,96,49481518530885127274,147573952589676412928,false,101⟩,
  ⟨1066017,1594323,97,394691344243109059669,590295810358705651712,true,99⟩,
  ⟨180282,531441,98,400495364262968852307,1180591620717411303424,true,101⟩,
  ⟨357429,531441,99,794025904502105953449,1180591620717411303424,true,101⟩,
  ⟨62184,1594323,100,11511805897517565406,295147905179352825856,false,97⟩,
  ⟨593625,1594323,101,56265953770138542434310,151115727451828646838272,false,107⟩,
  ⟨1125066,1594323,102,208277076017086115977,295147905179352825856,false,97⟩,
  ⟨239331,531441,3,272216172036786117643027,604462909807314587353088,true,114⟩,
  ⟨416478,1594323,17,1293527200124175191865754250,4951760157141521099596496896,false,119⟩,
  ⟨947919,1594323,103,92003559974104652866601637,154742504910672534362390528,false,113⟩,
  ⟨1479360,4782969,17,24505070070498787155182682518,79228162514264337593543950336,false,123⟩,
  ⟨3073683,4782969,47,388446484186199694465870,604462909807314587353088,false,118⟩,
  ⟨4668006,4782969,46,75511567460945649952029917,77371252455336267181195264,false,115⟩,
  ⟨121233,531441,104,275782161936987974240257,1208925819614629174706176,false,105⟩,
  ⟨298380,531441,105,84844679392733045726122,151115727451828646838272,false,103⟩,
  ⟨475527,531441,106,67608294271671297336105,75557863725914323419136,false,94⟩,
  ⟨22818,531441,16,811047033695329531801,18889465931478580854784,false,106⟩,
  ⟨199965,531441,107,113720570840344370401033,302231454903657293676544,false,115⟩,
  ⟨377112,531441,108,1715715113132507746345715,2417851639229258349412352,false,125⟩,
  ⟨81867,177147,109,34918518979648728854683,75557863725914323419136,true,108⟩,
  ⟨140916,531441,73,1344514313863657060381380603818,5070602400912917605986812821504,false,134⟩,
  ⟨318063,531441,81,5788259723983693941199620,9671406556917033397649408,true,118⟩,
  ⟨495210,531441,20,2307087848863412498879842586,2475880078570760549798248448,true,116⟩,
  ⟨42501,59049,17,228101551453211512507566920050,316912650057057350374175801344,false,125⟩,
  ⟨9696,19683,110,1163161577765188765270,2361183241434822606848,false,104⟩,
  ⟨16257,59049,9,166419000170108839897898,604462909807314587353088,false,108⟩,
  ⟨35940,59049,8,367906636772547035682260,604462909807314587353088,false,108⟩,
  ⟨55623,59049,10,569394273374985231466623,604462909807314587353088,false,108⟩,
  ⟨5322,531441,111,12106983173303421732327,1208925819614629174706176,false,115⟩,
  ⟨182469,531441,103,101338441498579055981,295147905179352825856,false,94⟩,
  ⟨359616,1594323,112,66573692186121110422,295147905179352825856,false,98⟩,
  ⟨891057,1594323,77,337830558199614229929325,604462909807314587353088,false,113⟩,
  ⟨1422498,4782969,5,184087277159100561310272206,618970019642690137449562112,true,114⟩,
  ⟨3016821,4782969,113,381260368203122337688925,604462909807314587353088,true,111⟩,
  ⟨4611144,4782969,5,582748004805560533473286,604462909807314587353088,true,104⟩,
  ⟨64371,531441,17,146432074241595552255220,1208925819614629174706176,false,107⟩,
  ⟨241518,1594323,114,357687075160463505093,2361183241434822606848,true,105⟩,
  ⟨772959,1594323,115,9157985245109901659011,18889465931478580854784,false,114⟩,
  ⟨1304400,1594323,41,63301525049082246255707914,77371252455336267181195264,false,112⟩,
  ⟨418665,531441,12,7619060965210786683141480,9671406556917033397649408,false,118⟩,
  ⟨123420,531441,16,2246057322479101462225142,9671406556917033397649408,false,115⟩,
  ⟨300567,1594323,113,116690336173186402021865534,618970019642690137449562112,false,121⟩,
  ⟨832008,1594323,76,10094177376690097328282858,19342813113834066795298816,false,118⟩,
  ⟨1363449,1594323,68,64616334953000467161650,75557863725914323419136,false,105⟩,
  ⟨477714,531441,16,69549293550056989818598036,77371252455336267181195264,false,118⟩,
  ⟨25005,177147,116,666586096047665608280,4722366482869645213696,true,102⟩,
  ⟨84054,177147,17,1174776450648225356367075695,2475880078570760549798248448,false,118⟩,
  ⟨143103,177147,117,7450840660079614096,9223372036854775808,false,102⟩,
  ⟨44688,177147,3,74455842689573858945,295147905179352825856,true,103⟩,
  ⟨103737,531441,60,29497766869223788242146,151115727451828646838272,false,105⟩,
  ⟨280884,1594323,3,13631091374051556213458995,77371252455336267181195264,true,121⟩,
  ⟨812325,1594323,118,4812195905659624667218,9444732965739290427392,false,99⟩,
  ⟨1343766,1594323,119,15920880455145442952699,18889465931478580854784,false,102⟩,
  ⟨458031,1594323,20,5556974300605563141731331,19342813113834066795298816,true,109⟩,
  ⟨989472,1594323,47,24009157343767170813661882,38685626227668133590597632,false,124⟩,
  ⟨1520913,1594323,118,563115937596484609128,590295810358705651712,false,95⟩,
  ⟨162786,177147,120,555460839033123654690122,604462909807314587353088,true,106⟩,
  ⟨11883,59049,121,59396469635747784695,295147905179352825856,false,102⟩,
  ⟨31566,59049,11,5294188239527111210455270707,9903520314283042199192993792,false,120⟩,
  ⟨51249,177147,122,5464783781446748485683,18889465931478580854784,false,101⟩,
  ⟨110298,177147,123,2940318106318235525986,4722366482869645213696,false,102⟩,
  ⟨169347,177147,124,18057761069099135722206,18889465931478580854784,false,101⟩,
  ⟨18444,59049,78,5761917582646408945,18446744073709551616,false,90⟩,
  ⟨38127,177147,37,130098050650198574700913,604462909807314587353088,false,113⟩,
  ⟨97176,1594323,51,17989674872647394232,295147905179352825856,false,93⟩,
  ⟨628617,1594323,17,15253151407463683786983390,38685626227668133590597632,false,112⟩,
  ⟨1160058,4782969,62,300249174933543768716614498,1237940039285380274899124224,false,119⟩,
  ⟨2754381,4782969,46,178223963673834298420747197,309485009821345068724781056,false,117⟩,
  ⟨4348704,4782969,41,4610222221136407013987784947893,5070602400912917605986812821504,false,128⟩,
  ⟨274323,531441,77,4992259184319740575137937,9671406556917033397649408,false,117⟩,
  ⟨451470,531441,18,262913963838680054646005533,309485009821345068724781056,false,115⟩,
  ⟨156225,177147,26,2132293295420299865078548,2417851639229258349412352,false,101⟩,
  ⟨57810,177147,17,1615958803942151290571727346,4951760157141521099596496896,false,119⟩,
  ⟨116859,531441,21,2126657241529508457315893,9671406556917033397649408,false,117⟩,
  ⟨294006,531441,20,1306264508586064352994,2361183241434822606848,true,96⟩,
  ⟨471153,531441,35,137188185804920491558647979,154742504910672534362390528,false,114⟩,
  ⟨175908,531441,125,25009827891217542980461,75557863725914323419136,true,105⟩,
  ⟨353055,531441,103,1606265038928714158512223,2417851639229258349412352,false,107⟩,
  ⟨530202,1594323,17,205842396615549179020767722,618970019642690137449562112,false,116⟩,
  ⟨1061643,1594323,16,412165736496445891503955092,618970019642690137449562112,false,121⟩,
  ⟨1593084,1594323,126,9663891818395978187299184,9671406556917033397649408,false,121⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1901_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.split (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.leaf 4) (.leaf 5)) (.leaf 6)) (.split (.split (.split (.split (.leaf 7) (.split (.leaf 8) (.leaf 9) (.leaf 10)) (.leaf 11)) (.leaf 12) (.leaf 13)) (.leaf 14) (.split (.leaf 15) (.leaf 16) (.leaf 17))) (.split (.split (.leaf 18) (.split (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.leaf 25)) (.split (.leaf 26) (.split (.leaf 27) (.leaf 28) (.leaf 29)) (.leaf 30))) (.split (.split (.leaf 31) (.leaf 32) (.leaf 33)) (.split (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.leaf 37) (.leaf 38)) (.leaf 39)) (.leaf 40)) (.split (.leaf 41) (.split (.leaf 42) (.leaf 43) (.leaf 44)) (.leaf 45))) (.split (.leaf 46) (.split (.split (.leaf 47) (.split (.split (.leaf 48) (.leaf 49) (.leaf 50)) (.leaf 51) (.split (.split (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55) (.split (.leaf 56) (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.leaf 60))) (.split (.leaf 61) (.split (.leaf 62) (.leaf 63) (.leaf 64)) (.split (.leaf 65) (.leaf 66) (.leaf 67))) (.leaf 68))) (.split (.leaf 69) (.leaf 70) (.split (.leaf 71) (.leaf 72) (.leaf 73)))) (.split (.leaf 74) (.split (.leaf 75) (.leaf 76) (.leaf 77)) (.split (.split (.leaf 78) (.leaf 79) (.leaf 80)) (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.split (.leaf 84) (.leaf 85) (.leaf 86)))) (.split (.leaf 87) (.split (.leaf 88) (.leaf 89) (.leaf 90)) (.split (.leaf 91) (.split (.leaf 92) (.leaf 93) (.leaf 94)) (.leaf 95)))) (.split (.split (.leaf 96) (.split (.leaf 97) (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.split (.leaf 101) (.leaf 102) (.leaf 103))) (.split (.leaf 104) (.leaf 105) (.leaf 106))) (.leaf 107) (.split (.leaf 108) (.split (.leaf 109) (.leaf 110) (.leaf 111)) (.split (.leaf 112) (.leaf 113) (.leaf 114)))))) (.split (.split (.leaf 115) (.split (.split (.split (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.leaf 122)) (.leaf 123) (.split (.leaf 124) (.split (.leaf 125) (.leaf 126) (.leaf 127)) (.leaf 128))) (.split (.split (.split (.leaf 129) (.leaf 130) (.leaf 131)) (.leaf 132) (.leaf 133)) (.leaf 134) (.split (.split (.leaf 135) (.leaf 136) (.leaf 137)) (.leaf 138) (.leaf 139))) (.leaf 140)) (.split (.split (.leaf 141) (.leaf 142) (.leaf 143)) (.leaf 144) (.split (.leaf 145) (.leaf 146) (.split (.leaf 147) (.leaf 148) (.leaf 149))))) (.leaf 150) (.leaf 151)) (.split (.leaf 152) (.split (.split (.leaf 153) (.split (.split (.leaf 154) (.leaf 155) (.leaf 156)) (.leaf 157) (.leaf 158)) (.split (.split (.leaf 159) (.leaf 160) (.leaf 161)) (.split (.leaf 162) (.leaf 163) (.leaf 164)) (.leaf 165))) (.leaf 166) (.split (.leaf 167) (.leaf 168) (.leaf 169))) (.leaf 170)))
theorem sector1901_2187 : Span 1901 2187 := section_paid cover1901_2187 paths (by decide +kernel)
private def cover948_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 171) (.leaf 172) (.leaf 173)) (.split (.split (.split (.split (.split (.leaf 174) (.leaf 175) (.leaf 176)) (.leaf 177) (.leaf 178)) (.split (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.leaf 182) (.split (.leaf 183) (.leaf 184) (.split (.leaf 185) (.leaf 186) (.leaf 187)))) (.split (.leaf 188) (.leaf 189) (.leaf 190))) (.split (.split (.leaf 191) (.leaf 192) (.leaf 193)) (.leaf 194) (.split (.leaf 195) (.leaf 196) (.leaf 197))) (.leaf 198)) (.leaf 199) (.split (.leaf 200) (.leaf 201) (.leaf 202))) (.split (.split (.split (.split (.leaf 203) (.leaf 204) (.split (.leaf 205) (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209)))) (.split (.leaf 210) (.split (.leaf 211) (.leaf 212) (.leaf 213)) (.leaf 214)) (.split (.leaf 215) (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.leaf 219))) (.split (.leaf 220) (.leaf 221) (.leaf 222)) (.split (.leaf 223) (.split (.leaf 224) (.split (.leaf 225) (.leaf 226) (.leaf 227)) (.split (.leaf 228) (.leaf 229) (.leaf 230))) (.leaf 231))) (.split (.leaf 232) (.leaf 233) (.split (.leaf 234) (.leaf 235) (.leaf 236))) (.split (.leaf 237) (.split (.leaf 238) (.split (.split (.leaf 239) (.leaf 240) (.split (.leaf 241) (.leaf 242) (.leaf 243))) (.leaf 244) (.leaf 245)) (.leaf 246)) (.split (.leaf 247) (.split (.leaf 248) (.leaf 249) (.leaf 250)) (.split (.leaf 251) (.leaf 252) (.split (.leaf 253) (.leaf 254) (.leaf 255)))))))
theorem sector948_2187 : Span 948 2187 := section_paid cover948_2187 paths (by decide +kernel)
#print axioms sector1901_2187
end CollatzConjecture.Row314Shared32DirectPage0544
