import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13CarryCompact11
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C53
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F31
import Collatz.Community.Ledger.Row314Common34F33
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Common34F49
import Collatz.Community.Ledger.Row314Exact30ComplementWallet010
import Collatz.Community.Ledger.Row314Exact30ComplementWallet083
import Collatz.Community.Ledger.Row314Exact30PositiveWallet016
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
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
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314Shared32DirectPage0358
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(736060823101234,3799912185593856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet330 k⟩
private def p1 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p2 : Price := ⟨(23713220242,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry335 k⟩
private def p3 : Price := ⟨(28970190226,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry41 k⟩
private def p4 : Price := ⟨(14049543826,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry328 k⟩
private def p5 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p6 : Price := ⟨(22937527954,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry691 k⟩
private def p7 : Price := ⟨(8442013330,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry690 k⟩
private def p8 : Price := ⟨(23105794834,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry344 k⟩
private def p9 : Price := ⟨(13442118418,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray260 k⟩
private def p10 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p11 : Price := ⟨(6222652210,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet434 k⟩
private def p12 : Price := ⟨(10181292562,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry103 k⟩
private def p13 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p14 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p15 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p16 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p17 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p18 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p19 : Price := ⟨(230398267186,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet594 k⟩
private def p20 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p21 : Price := ⟨(75779444530,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet593 k⟩
private def p22 : Price := ⟨(14089028626,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry221 k⟩
private def p23 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p24 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p25 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p26 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p27 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p28 : Price := ⟨(2137886281522,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet122 k⟩
private def p29 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p30 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p31 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p32 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p33 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p34 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p35 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p36 : Price := ⟨(124069267090,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry27 k⟩
private def p37 : Price := ⟨(85414561426,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry25 k⟩
private def p38 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p39 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p40 : Price := ⟨(3029483314,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 k⟩
private def p41 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p42 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p43 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p44 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p45 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p46 : Price := ⟨(28044579978802,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1064 k⟩
private def p47 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p48 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p49 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p50 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p51 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p52 : Price := ⟨(70373609362,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry557 k⟩
private def p53 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p54 : Price := ⟨(42243457978162,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1572 k⟩
private def p55 : Price := ⟨(2661039378226,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1571 k⟩
private def p56 : Price := ⟨(81825876578098,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1573 k⟩
private def p57 : Price := ⟨(1169483410,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry386 k⟩
private def p58 : Price := ⟨(46151141842,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry141 k⟩
private def p59 : Price := ⟨(4892731148353330,20266198323167232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray400 k⟩
private def p60 : Price := ⟨(107067702322,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet536 k⟩
private def p61 : Price := ⟨(27335772946,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1251 k⟩
private def p62 : Price := ⟨(41831287570,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1249 k⟩
private def p63 : Price := ⟨(12840258322,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1250 k⟩
private def p64 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p65 : Price := ⟨(32167611154,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry529 k⟩
private def p66 : Price := ⟨(3176581906,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1781 k⟩
private def p67 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p68 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def p69 : Price := ⟨(842352274,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry279 k⟩
private def p70 : Price := ⟨(4466230930,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry95 k⟩
private def p71 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p72 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p73 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p74 : Price := ⟨(55751129468722,89060441849856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def p75 : Price := ⟨(29206162,191102976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry230 k⟩
private def p76 : Price := ⟨(14733366580018,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2010 k⟩
private def p77 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p78 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p79 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p80 : Price := ⟨(1535284882,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry186 k⟩
private def p81 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p82 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p83 : Price := ⟨(6385761874,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1745 k⟩
private def p84 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p85 : Price := ⟨(4053280402,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry611 k⟩
private def p86 : Price := ⟨(654015538,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet242 k⟩
private def p87 : Price := ⟨(41871356434,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1744 k⟩
private def p88 : Price := ⟨(381513106,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry411 k⟩
private def p89 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p90 : Price := ⟨(14408894098,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry673 k⟩
private def p91 : Price := ⟨(115877496466,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2083 k⟩
private def p92 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p93 : Price := ⟨(33736246930,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry272 k⟩
private def p94 : Price := ⟨(4745217682,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry438 k⟩
private def p95 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p96 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p97 : Price := ⟨(63008146,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry220 k⟩
private def p98 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p99 : Price := ⟨(892342162,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry493 k⟩
private def p100 : Price := ⟨(134493938896690,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet805 k⟩
private def p101 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p102 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p103 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p104 : Price := ⟨(11513961874,9172942848),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry402 k⟩
private def p105 : Price := ⟨(8456314258,9172942848),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry362 k⟩
private def p106 : Price := ⟨(18914053906,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry185 k⟩
private def p107 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p108 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p109 : Price := ⟨(51726464722,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry166 k⟩
private def p110 : Price := ⟨(167690581714,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry442 k⟩
private def p111 : Price := ⟨(294156082,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet216 k⟩
private def p112 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p113 : Price := ⟨(29817089505586,633318697598976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet154 k⟩
private def p114 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p115 : Price := ⟨(38665594162,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet227 k⟩
private def p116 : Price := ⟨(206332646194,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet120 k⟩
private def p117 : Price := ⟨(1011609298,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k⟩
private def p118 : Price := ⟨(140358657682,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1727 k⟩
private def p119 : Price := ⟨(53425751698,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry398 k⟩
private def p120 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p121 : Price := ⟨(82376599186,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1726 k⟩
private def p122 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p123 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p124 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p125 : Price := ⟨(16276299922,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry72 k⟩
private def p126 : Price := ⟨(9028542610,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry47 k⟩
private def p127 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p128 : Price := ⟨(9878928274,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry404 k⟩
private def p129 : Price := ⟨(5488485778,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry409 k⟩
private def p130 : Price := ⟨(8733435922,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry352 k⟩
private def p131 : Price := ⟨(9375378130,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry311 k⟩
private def p132 : Price := ⟨(27479205586,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1881 k⟩
private def p133 : Price := ⟨(288908807986,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1007 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133]
private def entries : Array Entry := #[
  ⟨1543,531441,0,219405419919598330016,75557863725914323419136,false,123⟩,
  ⟨178690,531441,1,396958749925380825047,1180591620717411303424,false,104⟩,
  ⟨355837,531441,2,3161957160658071704756,4722366482869645213696,false,101⟩,
  ⟨60592,531441,3,2153680902921964121924,18889465931478580854784,false,105⟩,
  ⟨237739,531441,4,2112542386687039435046,4722366482869645213696,false,101⟩,
  ⟨414886,1594323,5,153611022818482826650,590295810358705651712,false,96⟩,
  ⟨946327,1594323,6,5606020687008822035538,9444732965739290427392,false,102⟩,
  ⟨1477768,1594323,7,8754265008921918844669,9444732965739290427392,false,102⟩,
  ⟨119641,531441,8,2076421118585951494,9223372036854775808,true,93⟩,
  ⟨296788,531441,9,5150878464204210097,9223372036854775808,true,93⟩,
  ⟨473935,531441,10,16450671619644937400,18446744073709551616,false,95⟩,
  ⟨21226,177147,11,17682684475638775679,147573952589676412928,false,99⟩,
  ⟨80275,531441,12,1426645376117992817531,9444732965739290427392,false,103⟩,
  ⟨257422,1594323,13,48798823445664956017737,302231454903657293676544,true,104⟩,
  ⟨788863,1594323,1,1196341133975072431279349,2417851639229258349412352,false,115⟩,
  ⟨1320304,4782969,14,10678888962052401143556246,38685626227668133590597632,false,114⟩,
  ⟨2914627,4782969,15,23574097704608445673755456,38685626227668133590597632,false,114⟩,
  ⟨4508950,4782969,16,71229114154618144929598,75557863725914323419136,false,108⟩,
  ⟨434569,531441,17,123570144319106982972696,151115727451828646838272,false,103⟩,
  ⟨139324,177147,18,127615168410734570858762095955286,162259276829213363391578010288128,true,132⟩,
  ⟨40909,177147,19,1116726569170899923546329,4835703278458516698824704,false,116⟩,
  ⟨99958,177147,20,341078457748800686227660,604462909807314587353088,false,111⟩,
  ⟨159007,177147,21,4340528754809911056096132,4835703278458516698824704,false,116⟩,
  ⟨8104,19683,22,1944368807070870586467,4722366482869645213696,false,104⟩,
  ⟨14665,177147,23,200163041736670947044942,2417851639229258349412352,false,108⟩,
  ⟨73714,531441,23,1341484784195231640243854,9671406556917033397649408,false,110⟩,
  ⟨250861,1594323,23,194785577379594358305862478,1237940039285380274899124224,false,117⟩,
  ⟨782302,1594323,10,74149445451829563387724,151115727451828646838272,false,108⟩,
  ⟨1313743,1594323,24,261140207847214389309084774915,316912650057057350374175801344,true,123⟩,
  ⟨428008,531441,25,486818072217078369083964,604462909807314587353088,false,109⟩,
  ⟨132763,531441,20,604021378185392171106780,2417851639229258349412352,false,113⟩,
  ⟨309910,1594323,26,7519850264507439755969189,38685626227668133590597632,false,111⟩,
  ⟨841351,1594323,27,5103764751765871071542099,9671406556917033397649408,true,118⟩,
  ⟨1372792,1594323,27,130118233396951284438932,151115727451828646838272,true,112⟩,
  ⟨487057,4782969,27,504245468957558951795297828,4951760157141521099596496896,true,127⟩,
  ⟨2081380,4782969,16,67338505875147895364399764,154742504910672534362390528,false,119⟩,
  ⟨3675703,4782969,28,1814565137411072898638,2361183241434822606848,true,109⟩,
  ⟨1018498,1594323,29,96536960629878251808205,151115727451828646838272,false,106⟩,
  ⟨1549939,1594323,30,300869365310439015944803904,309485009821345068724781056,false,122⟩,
  ⟨34348,59049,24,175804958952470703034219,302231454903657293676544,true,103⟩,
  ⟨54031,1594323,18,10488368441028828005504982,309485009821345068724781056,true,113⟩,
  ⟨585472,1594323,27,454600153525908736988391827,1237940039285380274899124224,true,125⟩,
  ⟨1116913,1594323,27,54202927080481385122173087,77371252455336267181195264,true,121⟩,
  ⟨231178,1594323,31,10955955018191311869961,75557863725914323419136,false,103⟩,
  ⟨762619,4782969,32,385513702330624920992091,2417851639229258349412352,false,113⟩,
  ⟨2356942,4782969,23,595732124370188852064767,1208925819614629174706176,false,107⟩,
  ⟨3951265,4782969,29,511338187558433404740350264,618970019642690137449562112,false,118⟩,
  ⟨1294060,4782969,24,334931908847211101203409251,1237940039285380274899124224,true,115⟩,
  ⟨2888383,4782969,10,46723661788062782885611496,77371252455336267181195264,false,117⟩,
  ⟨4482706,4782969,23,1160225268370797951136158186,1237940039285380274899124224,false,117⟩,
  ⟨408325,531441,18,7256727453734838760366,9444732965739290427392,true,98⟩,
  ⟨113080,177147,23,1543413952419592252274500,2417851639229258349412352,false,108⟩,
  ⟨172129,531441,15,100239551950052054844241938,309485009821345068724781056,false,117⟩,
  ⟨349276,531441,33,397268011504883615402026,604462909807314587353088,false,111⟩,
  ⟨526423,531441,25,38320361478868595915928939,38685626227668133590597632,true,115⟩,
  ⟨3730,1594323,24,90511894310541672725987,38685626227668133590597632,true,110⟩,
  ⟨535171,1594323,14,12985720636866586202925206,38685626227668133590597632,false,114⟩,
  ⟨1066612,1594323,15,25880929379422630733124416,38685626227668133590597632,false,114⟩,
  ⟨180877,1594323,34,137153587765496557795622,1208925819614629174706176,true,113⟩,
  ⟨712318,1594323,35,34568247102103868759318321,77371252455336267181195264,false,118⟩,
  ⟨1243759,1594323,36,3684000524122067738019,4722366482869645213696,false,103⟩,
  ⟨358024,1594323,27,69498541781449904209544191,309485009821345068724781056,true,123⟩,
  ⟨889465,1594323,37,2634585750151035468309,4722366482869645213696,false,103⟩,
  ⟨1420906,4782969,24,5884200142130061156111543123,19807040628566084398385987584,true,119⟩,
  ⟨3015229,4782969,24,195102297161230561805837539,309485009821345068724781056,true,113⟩,
  ⟨4609552,4782969,38,298263967101678918047431124,309485009821345068724781056,true,116⟩,
  ⟨62779,1594323,39,1523312865705657731637529,38685626227668133590597632,false,111⟩,
  ⟨594220,1594323,25,28837043216523404523674160,77371252455336267181195264,true,116⟩,
  ⟨1125661,1594323,40,853554073463054587251134,1208925819614629174706176,false,112⟩,
  ⟨239926,531441,23,68223231795597725488722,151115727451828646838272,false,104⟩,
  ⟨417073,531441,41,15180178041114531127656077,19342813113834066795298816,false,118⟩,
  ⟨121828,177147,39,51962938542787039286992,75557863725914323419136,false,102⟩,
  ⟨23413,177147,18,79890780671565987988666,604462909807314587353088,false,104⟩,
  ⟨82462,1594323,23,977008393312514526989,18889465931478580854784,false,101⟩,
  ⟨613903,1594323,42,3724030483015018570368404,9671406556917033397649408,false,118⟩,
  ⟨1145344,1594323,24,111165322698464475246693347,154742504910672534362390528,true,112⟩,
  ⟨259609,4782969,43,537541640848160249856681744,9903520314283042199192993792,false,119⟩,
  ⟨1853932,4782969,20,14994980777119170506201876,38685626227668133590597632,false,117⟩,
  ⟨3448255,4782969,23,27890189519675215036400986,38685626227668133590597632,false,112⟩,
  ⟨791050,4782969,14,204741598359951172887542422,1237940039285380274899124224,false,119⟩,
  ⟨2385373,4782969,44,617388278121744597853917163,1237940039285380274899124224,false,119⟩,
  ⟨3979696,4782969,29,515017478941769011410146434,618970019642690137449562112,false,118⟩,
  ⟨1322491,4782969,27,85572622903470578635749423,309485009821345068724781056,true,123⟩,
  ⟨2916814,4782969,5,386527831744345978628800755564,633825300114114700748351602688,false,126⟩,
  ⟨4511137,4782969,23,74725366472798026526448070550,79228162514264337593543950336,false,123⟩,
  ⟨436756,4782969,5,1766286502979121017456780,19342813113834066795298816,false,111⟩,
  ⟨2031079,4782969,23,2102756063809828680334451178,4951760157141521099596496896,false,119⟩,
  ⟨3625402,4782969,17,3753342782857002380199928006,4951760157141521099596496896,false,118⟩,
  ⟨968197,4782969,20,15294874844030449632122,75557863725914323419136,false,108⟩,
  ⟨2562520,4782969,31,331618954603194155869535459,618970019642690137449562112,false,116⟩,
  ⟨4156843,4782969,23,33621393405255679272045175,38685626227668133590597632,false,112⟩,
  ⟨1499638,1594323,24,1164420368095578085284462051,1237940039285380274899124224,true,115⟩,
  ⟨141511,531441,23,1257463681969902030097,4722366482869645213696,false,99⟩,
  ⟨318658,531441,45,22652686743411603477301,37778931862957161709568,true,101⟩,
  ⟨495805,531441,29,1127861248994047702842378,1208925819614629174706176,false,109⟩,
  ⟨43096,59049,46,6731567056535891109,9223372036854775808,true,104⟩,
  ⟨10291,19683,47,154317262128524170082,295147905179352825856,false,97⟩,
  ⟨16852,177147,48,460026123948138396545496,4835703278458516698824704,false,116⟩,
  ⟨75901,1594323,23,58934818610279650498002922,1237940039285380274899124224,false,117⟩,
  ⟨607342,1594323,18,14736921824127283608261786,38685626227668133590597632,true,110⟩,
  ⟨1138783,1594323,16,884228178133866500430752404,1237940039285380274899124224,false,122⟩,
  ⟨253048,531441,49,8994310540659063361517,18889465931478580854784,false,101⟩,
  ⟨430195,531441,50,1957222295614112893411627,2417851639229258349412352,false,120⟩,
  ⟨134950,177147,25,230239269349196845568456,302231454903657293676544,true,108⟩,
  ⟨36535,531441,25,5319074603846970232731080,77371252455336267181195264,true,116⟩,
  ⟨213682,1594323,24,82958645570557491448346202,618970019642690137449562112,true,114⟩,
  ⟨745123,1594323,51,9257023534446534525809072175,19807040628566084398385987584,false,129⟩,
  ⟨1276564,1594323,16,7743833208317983068979886,9671406556917033397649408,false,115⟩,
  ⟨390829,1594323,18,1185414782793148924031837,4835703278458516698824704,true,107⟩,
  ⟨922270,1594323,52,2667728305447248926,4611686018427387904,false,96⟩,
  ⟨1453711,4782969,29,1505012725224843965979867190,4951760157141521099596496896,false,121⟩,
  ⟨3048034,4782969,29,12326560329187569007208458,19342813113834066795298816,false,113⟩,
  ⟨4642357,4782969,53,2403093081659595682855427554,2475880078570760549798248448,false,123⟩,
  ⟨95584,531441,54,108717815876700520204666,604462909807314587353088,true,121⟩,
  ⟨272731,531441,55,310205452479138715989029,604462909807314587353088,true,121⟩,
  ⟨449878,531441,56,511693089081576911773391,604462909807314587353088,true,121⟩,
  ⟨154633,531441,57,351760722821693170932245,1208925819614629174706176,false,104⟩,
  ⟨331780,531441,26,3018943984106278250003845,4835703278458516698824704,false,108⟩,
  ⟨508927,531441,27,72356954326965372129355,75557863725914323419136,true,111⟩,
  ⟨56218,1594323,20,1364112757772867058425568,38685626227668133590597632,false,117⟩,
  ⟨587659,1594323,58,1740639831583119090408,4722366482869645213696,true,106⟩,
  ⟨1119100,1594323,59,6629523985079334989947,9444732965739290427392,false,124⟩,
  ⟨233365,531441,5,1061721688492165356592244,2417851639229258349412352,false,108⟩,
  ⟨410512,531441,49,7649985474158256700332831939,9903520314283042199192993792,false,120⟩,
  ⟨115267,531441,44,524421324218996834500604,2417851639229258349412352,false,110⟩,
  ⟨292414,531441,24,166296483828593702204755,302231454903657293676544,true,103⟩,
  ⟨469561,531441,60,273449269380928307299264727,309485009821345068724781056,false,122⟩,
  ⟨174316,1594323,61,8261161524537303078608,75557863725914323419136,true,105⟩,
  ⟨705757,1594323,62,33447116099842077551653,75557863725914323419136,true,105⟩,
  ⟨1237198,1594323,63,58633070675146852024699,75557863725914323419136,true,105⟩,
  ⟨351463,4782969,24,2842705871582815784326883,38685626227668133590597632,true,110⟩,
  ⟨1945786,4782969,27,64462498259512771848298881831,158456325028528675187087900672,true,132⟩,
  ⟨3540109,4782969,64,111848138112089472049708,151115727451828646838272,true,99⟩,
  ⟨882904,1594323,65,41842434291610335709335,75557863725914323419136,true,105⟩,
  ⟨1414345,1594323,66,67028388866915110182381,75557863725914323419136,true,105⟩,
  ⟨528610,531441,67,601243149793771665455332,604462909807314587353088,false,112⟩,
  ⟨5917,531441,68,6730246732256495178015,604462909807314587353088,false,106⟩,
  ⟨183064,531441,69,3253404427104604546287,9444732965739290427392,false,99⟩,
  ⟨360211,531441,70,6401648749017701355417,9444732965739290427392,false,99⟩,
  ⟨64966,531441,71,36946396133201280219734,302231454903657293676544,true,108⟩,
  ⟨242113,531441,72,137690214434420378111916,302231454903657293676544,true,108⟩,
  ⟨419260,531441,73,238434032735639476004097,302231454903657293676544,true,108⟩,
  ⟨124015,177147,27,27082624857705336134577043,38685626227668133590597632,true,120⟩,
  ⟨25600,59049,74,2096478857541973219092006,4835703278458516698824704,false,122⟩,
  ⟨45283,177147,18,77257915632530808028470,302231454903657293676544,true,103⟩,
  ⟨104332,1594323,23,39555940874166645760146,604462909807314587353088,false,106⟩,
  ⟨635773,4782969,75,40173929579434140257418,302231454903657293676544,false,96⟩,
  ⟨2230096,4782969,76,563670991522612952598397,1208925819614629174706176,false,119⟩,
  ⟨3824419,4782969,77,1933292529454978688334228,2417851639229258349412352,false,116⟩,
  ⟨1167214,1594323,27,110632803519760759332217,151115727451828646838272,true,112⟩,
  ⟨281479,531441,43,80038864806234533266200,151115727451828646838272,false,103⟩,
  ⟨458626,531441,78,33385158132952085046346412,38685626227668133590597632,true,118⟩,
  ⟨163381,1594323,79,123886912104430668361262,1208925819614629174706176,false,123⟩,
  ⟨694822,1594323,80,526862185309307059929987,1208925819614629174706176,false,109⟩,
  ⟨1226263,1594323,27,119019194689815481791835263,154742504910672534362390528,true,122⟩,
  ⟨340528,531441,81,774636009518168396652508,1208925819614629174706176,false,115⟩,
  ⟨517675,531441,82,294402820680761197055308,302231454903657293676544,false,96⟩,
  ⟨12478,177147,24,11429513397223767442570434267491,162259276829213363391578010288128,true,132⟩,
  ⟨71527,177147,53,3905054271636101915822310,9671406556917033397649408,false,115⟩,
  ⟨130576,177147,23,114061703316401808773950324,154742504910672534362390528,false,114⟩,
  ⟨32161,177147,83,857350007101283118874,4722366482869645213696,false,100⟩,
  ⟨91210,531441,84,207485625007601623333561,1208925819614629174706176,false,107⟩,
  ⟨268357,531441,85,76307612276559751862786,151115727451828646838272,false,104⟩,
  ⟨445504,531441,86,989683761149760162569,1180591620717411303424,false,98⟩,
  ⟨150259,531441,12,41724940927233124249,147573952589676412928,false,97⟩,
  ⟨327406,531441,29,186196497320192536356278,302231454903657293676544,false,107⟩,
  ⟨504553,531441,87,560430303948069598141,590295810358705651712,false,102⟩,
  ⟨51844,1594323,88,307123865352622056384,9444732965739290427392,true,90⟩,
  ⟨583285,4782969,43,9435458730026922982099902,77371252455336267181195264,false,112⟩,
  ⟨2177608,4782969,89,8806469053784753010624580,19342813113834066795298816,false,102⟩,
  ⟨3771931,4782969,82,15254073425062775275724185,19342813113834066795298816,false,102⟩,
  ⟨1114726,1594323,67,27048396837596429003349064,38685626227668133590597632,false,118⟩,
  ⟨228991,1594323,90,2713077278647308652189,18889465931478580854784,false,103⟩,
  ⟨760432,4782969,91,3003188640824500756816,18889465931478580854784,false,103⟩,
  ⟨2354755,4782969,53,19045739078964622080160199,38685626227668133590597632,false,117⟩,
  ⟨3949078,4782969,23,2044220660577322663062999886,2475880078570760549798248448,false,118⟩,
  ⟨1291873,1594323,92,15306054566299695888711,18889465931478580854784,false,103⟩,
  ⟨406138,1594323,93,4811906826589373191609,18889465931478580854784,false,103⟩,
  ⟨937579,1594323,94,11108395470415566809871,18889465931478580854784,false,103⟩,
  ⟨1469020,4782969,16,95053873775912334284840084,309485009821345068724781056,false,120⟩,
  ⟨3063343,4782969,18,96784933455254243421109,151115727451828646838272,true,102⟩,
  ⟨4657666,4782969,17,2411017709254472374144224442,2475880078570760549798248448,false,117⟩,
  ⟨110893,531441,95,126130327681849500087267,604462909807314587353088,false,113⟩,
  ⟨288040,4782969,18,18200998015793760881754,302231454903657293676544,true,103⟩,
  ⟨1882363,4782969,50,475779265268051435095753,1208925819614629174706176,false,119⟩,
  ⟨3476686,4782969,77,1799689294792556189008854144,2475880078570760549798248448,false,126⟩,
  ⟨819481,1594323,96,1242774498788803044299621,2417851639229258349412352,false,109⟩,
  ⟨1350922,1594323,97,8002832207806858700926,9444732965739290427392,true,90⟩,
  ⟨465187,1594323,98,47343567748727423024560841296720,162259276829213363391578010288128,true,137⟩,
  ⟨996628,1594323,99,23616010639459176646022,37778931862957161709568,false,107⟩,
  ⟨1528069,1594323,100,289671903416892511060361,302231454903657293676544,false,123⟩,
  ⟨169942,177147,101,2319514478591946784184637,2417851639229258349412352,false,115⟩,
  ⟨19039,19683,10,4677535479806414091001101,4835703278458516698824704,false,113⟩,
  ⟨570,59049,23,23347787423828546144594,2417851639229258349412352,false,108⟩,
  ⟨20253,177147,102,134976942355726127812,1180591620717411303424,false,95⟩,
  ⟨79302,177147,103,2164766648708559785796208,4835703278458516698824704,false,107⟩,
  ⟨138351,177147,20,236041733845504084504444,302231454903657293676544,false,110⟩,
  ⟨39936,59049,51,107167670615627144391522152495,158456325028528675187087900672,false,132⟩,
  ⟨7131,59049,15,285154267148840632021,2361183241434822606848,false,100⟩,
  ⟨26814,59049,44,1072215347627114834304,2361183241434822606848,false,100⟩,
  ⟨46497,59049,14,1859276428105389036587,2361183241434822606848,false,100⟩,
  ⟨13692,59049,98,560648151696997068236120,2417851639229258349412352,false,111⟩,
  ⟨33375,59049,104,83410565069992056357,147573952589676412928,false,89⟩,
  ⟨53058,59049,105,132601882599884194000,147573952589676412928,false,89⟩,
  ⟨2757,19683,106,330755414461005761210,2361183241434822606848,false,103⟩,
  ⟨9318,531441,24,2713230437494098210647635,154742504910672534362390528,true,112⟩,
  ⟨186465,1594323,23,4633093581458626246949938586,39614081257132168796771975168,false,122⟩,
  ⟨717906,1594323,30,34839428386398468448970880,77371252455336267181195264,false,120⟩,
  ⟨1249347,1594323,50,15521240543106702722398931518,19807040628566084398385987584,false,133⟩,
  ⟨363612,531441,107,103393457400334428176016,151115727451828646838272,false,104⟩,
  ⟨68367,177147,17,116641652895911079595194,302231454903657293676544,false,104⟩,
  ⟨127416,177147,23,111301361252930650873536532,154742504910672534362390528,false,114⟩,
  ⟨29001,177147,34,6333325742305921834716824,38685626227668133590597632,true,118⟩,
  ⟨88050,177147,84,9614267242430983182459074,19342813113834066795298816,false,111⟩,
  ⟨147099,531441,108,1307118458146891719365,4722366482869645213696,false,94⟩,
  ⟨324246,531441,109,360155077387930015491,590295810358705651712,true,100⟩,
  ⟨501393,531441,110,556920347507498566061,590295810358705651712,true,100⟩,
  ⟨48684,531441,111,1771954776081878335242001,19342813113834066795298816,false,110⟩,
  ⟨225831,1594323,18,1369926524559983433390038,9671406556917033397649408,true,108⟩,
  ⟨757272,1594323,112,287108044387437160371253,604462909807314587353088,false,113⟩,
  ⟨1288713,1594323,113,30537230061867209759726,37778931862957161709568,false,121⟩,
  ⟨402978,531441,114,14323401873669846548282,18889465931478580854784,true,106⟩,
  ⟨107733,531441,31,15317016535838095404720,75557863725914323419136,true,103⟩,
  ⟨284880,1594323,115,13184560908575152954,73786976294838206464,false,98⟩,
  ⟨816321,1594323,116,37780219673521221776,73786976294838206464,false,102⟩,
  ⟨1347762,1594323,117,127745799041981011144025,151115727451828646838272,false,105⟩,
  ⟨462027,1594323,118,21896308562149214783603,75557863725914323419136,false,107⟩,
  ⟨993468,4782969,119,31388175424969326171099,151115727451828646838272,false,108⟩,
  ⟨2587791,4782969,120,40880042287789437558594,75557863725914323419136,false,113⟩,
  ⟨4182114,4782969,10,1082425292604935569926395988,1237940039285380274899124224,false,121⟩,
  ⟨1524909,1594323,121,72268217712758763729694,75557863725914323419136,false,107⟩,
  ⟨166782,177147,23,1138192066925104970995074,1208925819614629174706176,false,107⟩,
  ⟨15879,19683,20,3994817817042074553865219452,4951760157141521099596496896,false,124⟩,
  ⟨4944,59049,122,50611977212054513376956,604462909807314587353088,false,112⟩,
  ⟨24627,59049,123,15386939319732221018,36893488147419103232,false,90⟩,
  ⟨44310,59049,35,1771825196941136347444,2361183241434822606848,false,103⟩,
  ⟨11505,531441,33,408939315090974231383,18889465931478580854784,false,106⟩,
  ⟨188652,531441,124,107286847342674685594304,302231454903657293676544,false,113⟩,
  ⟨365799,1594323,125,2166986100457226911317,9444732965739290427392,true,101⟩,
  ⟨897240,1594323,126,5315230422370323720448,9444732965739290427392,true,101⟩,
  ⟨1428681,4782969,17,46221856736779853985541306,154742504910672534362390528,false,113⟩,
  ⟨3023004,4782969,127,382041764480484500415378,604462909807314587353088,false,106⟩,
  ⟨4617327,4782969,53,583529401082922696199741,604462909807314587353088,false,111⟩,
  ⟨70554,177147,34,61630927577899960831286103,154742504910672534362390528,true,120⟩,
  ⟨129603,177147,128,26991787564307245958,36893488147419103232,false,95⟩,
  ⟨31188,59049,23,167385319000579125764648298610,316912650057057350374175801344,false,125⟩,
  ⟨50871,177147,13,21697908164628207091968,75557863725914323419136,false,102⟩,
  ⟨109920,531441,129,59615914331986721,288230376151711744,false,86⟩,
  ⟨287067,531441,20,10699121314221025305921741450,19807040628566084398385987584,false,126⟩,
  ⟨464214,531441,67,263999453589015504537716,302231454903657293676544,false,111⟩,
  ⟨168969,177147,130,35190340485955935565,36893488147419103232,false,96⟩,
  ⟨18066,59049,23,378751115838149926707191434,1237940039285380274899124224,false,117⟩,
  ⟨37749,59049,16,24731181112498229739800473,38685626227668133590597632,false,117⟩,
  ⟨57432,177147,131,11961107207951315011,36893488147419103232,true,95⟩,
  ⟨116481,177147,132,776285970893579181524,1180591620717411303424,true,99⟩,
  ⟨175530,177147,133,36556765972897383833,36893488147419103232,true,100⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1543_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.leaf 3) (.leaf 4) (.split (.leaf 5) (.leaf 6) (.leaf 7))) (.split (.leaf 8) (.leaf 9) (.leaf 10))) (.split (.leaf 11) (.split (.leaf 12) (.split (.leaf 13) (.leaf 14) (.split (.leaf 15) (.leaf 16) (.leaf 17))) (.leaf 18)) (.leaf 19)) (.split (.leaf 20) (.leaf 21) (.leaf 22))) (.leaf 23) (.split (.split (.leaf 24) (.split (.leaf 25) (.split (.leaf 26) (.leaf 27) (.leaf 28)) (.leaf 29)) (.split (.leaf 30) (.split (.leaf 31) (.leaf 32) (.leaf 33)) (.split (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.leaf 37) (.leaf 38)))) (.leaf 39) (.split (.split (.split (.leaf 40) (.leaf 41) (.leaf 42)) (.split (.leaf 43) (.split (.leaf 44) (.leaf 45) (.leaf 46)) (.split (.leaf 47) (.leaf 48) (.leaf 49))) (.leaf 50)) (.leaf 51) (.split (.leaf 52) (.leaf 53) (.leaf 54))))) (.split (.split (.split (.split (.split (.leaf 55) (.leaf 56) (.leaf 57)) (.split (.leaf 58) (.leaf 59) (.leaf 60)) (.split (.leaf 61) (.leaf 62) (.split (.leaf 63) (.leaf 64) (.leaf 65)))) (.split (.split (.leaf 66) (.leaf 67) (.leaf 68)) (.leaf 69) (.leaf 70)) (.leaf 71)) (.split (.leaf 72) (.split (.split (.leaf 73) (.leaf 74) (.leaf 75)) (.split (.split (.leaf 76) (.leaf 77) (.leaf 78)) (.split (.leaf 79) (.leaf 80) (.leaf 81)) (.split (.leaf 82) (.leaf 83) (.leaf 84))) (.split (.split (.leaf 85) (.leaf 86) (.leaf 87)) (.split (.leaf 88) (.leaf 89) (.leaf 90)) (.leaf 91))) (.split (.leaf 92) (.leaf 93) (.leaf 94))) (.leaf 95)) (.leaf 96) (.split (.split (.leaf 97) (.split (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.leaf 101) (.leaf 102)) (.leaf 103)) (.split (.split (.leaf 104) (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.split (.leaf 108) (.leaf 109) (.split (.leaf 110) (.leaf 111) (.leaf 112)))) (.split (.leaf 113) (.leaf 114) (.leaf 115)) (.split (.leaf 116) (.leaf 117) (.leaf 118))) (.split (.split (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.leaf 122) (.leaf 123)) (.split (.leaf 124) (.leaf 125) (.leaf 126)) (.split (.split (.leaf 127) (.leaf 128) (.leaf 129)) (.split (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133) (.leaf 134)) (.leaf 135))))) (.split (.split (.split (.split (.leaf 136) (.leaf 137) (.leaf 138)) (.split (.leaf 139) (.leaf 140) (.leaf 141)) (.leaf 142)) (.leaf 143) (.split (.leaf 144) (.split (.split (.leaf 145) (.split (.leaf 146) (.leaf 147) (.leaf 148)) (.leaf 149)) (.leaf 150) (.leaf 151)) (.split (.split (.leaf 152) (.leaf 153) (.leaf 154)) (.leaf 155) (.leaf 156)))) (.split (.split (.leaf 157) (.leaf 158) (.leaf 159)) (.split (.leaf 160) (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.split (.leaf 164) (.leaf 165) (.leaf 166))) (.split (.split (.split (.leaf 167) (.split (.leaf 168) (.leaf 169) (.leaf 170)) (.leaf 171)) (.split (.leaf 172) (.split (.leaf 173) (.leaf 174) (.leaf 175)) (.leaf 176)) (.split (.leaf 177) (.leaf 178) (.split (.leaf 179) (.leaf 180) (.leaf 181)))) (.split (.leaf 182) (.split (.split (.leaf 183) (.leaf 184) (.leaf 185)) (.leaf 186) (.leaf 187)) (.split (.leaf 188) (.leaf 189) (.leaf 190))) (.leaf 191))) (.leaf 192)))
theorem sector1543_2187 : Span 1543 2187 := section_paid cover1543_2187 paths (by decide +kernel)
private def cover570_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 193) (.split (.leaf 194) (.leaf 195) (.leaf 196)) (.leaf 197)) (.split (.leaf 198) (.leaf 199) (.leaf 200)) (.split (.leaf 201) (.leaf 202) (.leaf 203))) (.split (.leaf 204) (.split (.split (.split (.leaf 205) (.split (.leaf 206) (.leaf 207) (.leaf 208)) (.leaf 209)) (.leaf 210) (.leaf 211)) (.split (.leaf 212) (.leaf 213) (.split (.leaf 214) (.leaf 215) (.leaf 216))) (.split (.split (.leaf 217) (.split (.leaf 218) (.leaf 219) (.leaf 220)) (.leaf 221)) (.split (.leaf 222) (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.split (.leaf 226) (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.leaf 230))) (.leaf 231))) (.leaf 232)) (.split (.split (.leaf 233) (.leaf 234) (.leaf 235)) (.split (.split (.split (.leaf 236) (.leaf 237) (.split (.leaf 238) (.leaf 239) (.split (.leaf 240) (.leaf 241) (.leaf 242)))) (.leaf 243) (.leaf 244)) (.leaf 245) (.split (.leaf 246) (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.leaf 250))) (.split (.leaf 251) (.leaf 252) (.split (.leaf 253) (.leaf 254) (.leaf 255)))))
theorem sector570_2187 : Span 570 2187 := section_paid cover570_2187 paths (by decide +kernel)
#print axioms sector1543_2187
end CollatzConjecture.Row314Shared32DirectPage0358
