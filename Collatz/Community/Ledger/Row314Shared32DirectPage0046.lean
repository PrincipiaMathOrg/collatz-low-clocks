import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13CarryCompact11
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C2
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C49
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C57
import Collatz.Community.Ledger.Row314Common34C60
import Collatz.Community.Ledger.Row314Common34C63
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34C78
import Collatz.Community.Ledger.Row314Common34F24
import Collatz.Community.Ledger.Row314Common34F35
import Collatz.Community.Ledger.Row314Common34F36
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Exact30ComplementWallet027
import Collatz.Community.Ledger.Row314Exact30ComplementWallet067
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Carry022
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
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314Shared32DirectPage0046
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(22725336466,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry448 k⟩
private def p1 : Price := ⟨(5326784146,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry778 k⟩
private def p2 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p3 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p4 : Price := ⟨(102729144259378,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet784 k⟩
private def p5 : Price := ⟨(118234074898,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1029 k⟩
private def p6 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p7 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p8 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p9 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p10 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p11 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p12 : Price := ⟨(654015538,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet242 k⟩
private def p13 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p14 : Price := ⟨(4267181458,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry401 k⟩
private def p15 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p16 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p17 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p18 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p19 : Price := ⟨(16390959634,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry350 k⟩
private def p20 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p21 : Price := ⟨(16787393938,27518828544),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry439 k⟩
private def p22 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p23 : Price := ⟨(72658357138,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry381 k⟩
private def p24 : Price := ⟨(30486242962,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2387 k⟩
private def p25 : Price := ⟨(2703173266,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry468 k⟩
private def p26 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p27 : Price := ⟨(4515112594,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry467 k⟩
private def p28 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p29 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p30 : Price := ⟨(10979576722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry332 k⟩
private def p31 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p32 : Price := ⟨(3705543442,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry160 k⟩
private def p33 : Price := ⟨(65563582258,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet194 k⟩
private def p34 : Price := ⟨(3409782418,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1842 k⟩
private def p35 : Price := ⟨(67704501970,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1843 k⟩
private def p36 : Price := ⟨(301291573042,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet105 k⟩
private def p37 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p38 : Price := ⟨(4617741970,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2402 k⟩
private def p39 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p40 : Price := ⟨(8241620626,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry550 k⟩
private def p41 : Price := ⟨(993863314,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry61 k⟩
private def p42 : Price := ⟨(2201822866,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry69 k⟩
private def p43 : Price := ⟨(85476829906,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry247 k⟩
private def p44 : Price := ⟨(9449580178,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry551 k⟩
private def p45 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p46 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p47 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p48 : Price := ⟨(183695067442,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet163 k⟩
private def p49 : Price := ⟨(135013846834,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet98 k⟩
private def p50 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p51 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p52 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p53 : Price := ⟨(656303122,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry344 k⟩
private def p54 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p55 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p56 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p57 : Price := ⟨(107067702322,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet536 k⟩
private def p58 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p59 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p60 : Price := ⟨(4362825106,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry76 k⟩
private def p61 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p62 : Price := ⟨(112886166034,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1629 k⟩
private def p63 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p64 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p65 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p66 : Price := ⟨(25375900690,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry102 k⟩
private def p67 : Price := ⟨(99227799442,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry711 k⟩
private def p68 : Price := ⟨(4745217682,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry438 k⟩
private def p69 : Price := ⟨(106480311058,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry43 k⟩
private def p70 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p71 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p72 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p73 : Price := ⟨(5279938642,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry179 k⟩
private def p74 : Price := ⟨(2653425298,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2527 k⟩
private def p75 : Price := ⟨(36541304722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 k⟩
private def p76 : Price := ⟨(79243346962,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1586 k⟩
private def p77 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p78 : Price := ⟨(67606595218,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1235 k⟩
private def p79 : Price := ⟨(38615565970,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry466 k⟩
private def p80 : Price := ⟨(48279242386,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1232 k⟩
private def p81 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p82 : Price := ⟨(4496543506,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry269 k⟩
private def p83 : Price := ⟨(11854292626,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry617 k⟩
private def p84 : Price := ⟨(43861246930,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry85 k⟩
private def p85 : Price := ⟨(24159574162,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2019 k⟩
private def p86 : Price := ⟨(43486926994,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2020 k⟩
private def p87 : Price := ⟨(7128526786354,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1219 k⟩
private def p88 : Price := ⟨(2180724461362,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1218 k⟩
private def p89 : Price := ⟨(12076329111346,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1217 k⟩
private def p90 : Price := ⟨(104015127250,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry31 k⟩
private def p91 : Price := ⟨(108491056786,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1920 k⟩
private def p92 : Price := ⟨(166473115282,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1747 k⟩
private def p93 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p94 : Price := ⟨(37945820818,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1665 k⟩
private def p95 : Price := ⟨(278866070578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet191 k⟩
private def p96 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p97 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p98 : Price := ⟨(10181292562,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry103 k⟩
private def p99 : Price := ⟨(21334695058,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry155 k⟩
private def p100 : Price := ⟨(3280559113522,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray667 k⟩
private def p101 : Price := ⟨(500522777650,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet184 k⟩
private def p102 : Price := ⟨(28970190226,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry41 k⟩
private def p103 : Price := ⟨(4407660329266,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1183 k⟩
private def p104 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p105 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p106 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p107 : Price := ⟨(32997606706,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet262 k⟩
private def p108 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p109 : Price := ⟨(90277217938,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry976 k⟩
private def p110 : Price := ⟨(94930307794,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry544 k⟩
private def p111 : Price := ⟨(6860336062258,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet290 k⟩
private def p112 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p113 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p114 : Price := ⟨(297017026354,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1142 k⟩
private def p115 : Price := ⟨(36548652551986,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet132 k⟩
private def p116 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p117 : Price := ⟨(152455474,339738624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet401 k⟩
private def p118 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p119 : Price := ⟨(410579619634,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet157 k⟩
private def p120 : Price := ⟨(20259063442,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry126 k⟩
private def p121 : Price := ⟨(5763548818,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry127 k⟩
private def p122 : Price := ⟨(8179467922,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry128 k⟩
private def p123 : Price := ⟨(15427225234,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry129 k⟩
private def p124 : Price := ⟨(4175917714,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry141 k⟩
private def p125 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p126 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p127 : Price := ⟨(64156647826,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry445 k⟩
private def p128 : Price := ⟨(35165618578,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry403 k⟩
private def p129 : Price := ⟨(144960833170,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry409 k⟩
private def p130 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p131 : Price := ⟨(41022275986,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry118 k⟩
private def p132 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132]
private def entries : Array Entry := #[
  ⟨182,4782969,0,359786547762536771,9444732965739290427392,false,95⟩,
  ⟨1594505,4782969,1,806042651765979992551042,2417851639229258349412352,false,106⟩,
  ⟨3188828,4782969,2,3223986396351465551376982,4835703278458516698824704,false,117⟩,
  ⟨531623,1594323,3,25194589452451075355569,75557863725914323419136,false,108⟩,
  ⟨1063064,1594323,4,201522176111023399314459,302231454903657293676544,false,122⟩,
  ⟨177329,1594323,5,2100988267228639760051,18889465931478580854784,true,107⟩,
  ⟨708770,1594323,6,1074877044615018672424043,2417851639229258349412352,false,106⟩,
  ⟨1240211,1594323,7,1880827591024771455561494,2417851639229258349412352,false,106⟩,
  ⟨354476,1594323,8,537576680341850150332409,2417851639229258349412352,false,106⟩,
  ⟨885917,1594323,9,171971485024205175484142159,309485009821345068724781056,true,123⟩,
  ⟨1417358,1594323,10,2149477773161355716607311,2417851639229258349412352,false,106⟩,
  ⟨59231,177147,11,6315917117405370603939,18889465931478580854784,false,108⟩,
  ⟨118280,531441,12,67266164059901675851745,302231454903657293676544,true,106⟩,
  ⟨295427,531441,13,21505277742223459039220159,38685626227668133590597632,true,113⟩,
  ⟨472574,531441,14,67188450165584967909027,75557863725914323419136,false,109⟩,
  ⟨19865,59049,15,794346758070465571911,2361183241434822606848,false,97⟩,
  ⟨39548,59049,16,6477446506695638115100058,9671406556917033397649408,false,110⟩,
  ⟨6743,59049,17,1104442863963952894187094,9671406556917033397649408,true,108⟩,
  ⟨26426,177147,18,352233483854407879779,2361183241434822606848,true,96⟩,
  ⟨85475,531441,18,97219802823055537669347,604462909807314587353088,true,104⟩,
  ⟨262622,531441,19,4667303741023339585214,9444732965739290427392,false,106⟩,
  ⟨439769,531441,20,500195076027931929238075,604462909807314587353088,false,114⟩,
  ⟨144524,1594323,21,13698529029766800244233,151115727451828646838272,false,99⟩,
  ⟨675965,1594323,22,128140876360752698380648,302231454903657293676544,true,111⟩,
  ⟨1207406,1594323,17,228884694661971796272829,302231454903657293676544,true,103⟩,
  ⟨321671,531441,23,11433437029988743709848,18889465931478580854784,false,107⟩,
  ⟨498818,531441,24,2216240709226867166013,2361183241434822606848,false,97⟩,
  ⟨46109,59049,17,14750092256331982732978,18889465931478580854784,true,99⟩,
  ⟨13304,59049,25,531993064577707504483,2361183241434822606848,false,97⟩,
  ⟨32987,59049,26,21104866320895707308281,37778931862957161709568,false,114⟩,
  ⟨52670,59049,27,2106115225534255909048,2361183241434822606848,false,97⟩,
  ⟨2369,19683,28,1192066186034365024454630651,9903520314283042199192993792,false,119⟩,
  ⟨8930,59049,29,91415194175795744307176,604462909807314587353088,false,105⟩,
  ⟨28613,59049,16,292902830778233940091540,604462909807314587353088,false,106⟩,
  ⟨48296,177147,30,5149900701882001415373,18889465931478580854784,false,101⟩,
  ⟨107345,177147,9,2930275672501297928610601,4835703278458516698824704,true,117⟩,
  ⟨166394,177147,31,4435719497383597162973,4722366482869645213696,false,115⟩,
  ⟨15491,19683,32,3629556420363048008,4611686018427387904,false,90⟩,
  ⟨4556,6561,16,1679045897509141228783454,2417851639229258349412352,false,108⟩,
  ⟨911,531441,16,1061277983055707412715231,618970019642690137449562112,false,116⟩,
  ⟨178058,531441,33,791109534698304824432,2361183241434822606848,false,112⟩,
  ⟨355205,1594323,34,263028435862763171119,1180591620717411303424,false,97⟩,
  ⟨886646,1594323,35,656558976101900272260,1180591620717411303424,false,104⟩,
  ⟨1418087,4782969,13,2867444439288592720969118,9671406556917033397649408,true,111⟩,
  ⟨3012410,4782969,36,779679567990733293250421932,1237940039285380274899124224,false,126⟩,
  ⟨4606733,4782969,16,596163123876263359108397972,618970019642690137449562112,false,116⟩,
  ⟨59960,1594323,37,1454910929375443296675920,38685626227668133590597632,true,115⟩,
  ⟨591401,1594323,38,437930898191268549404,1180591620717411303424,false,97⟩,
  ⟨1122842,1594323,39,3487402037054404141705517977,4951760157141521099596496896,false,124⟩,
  ⟨237107,531441,40,526731614095531445929,1180591620717411303424,false,97⟩,
  ⟨414254,531441,41,920262154334668547071,1180591620717411303424,false,97⟩,
  ⟨119009,531441,42,264377920602773378502,1180591620717411303424,false,97⟩,
  ⟨296156,531441,43,1315816921683820959286,2361183241434822606848,false,104⟩,
  ⟨473303,531441,44,1051439001081047580784,1180591620717411303424,false,97⟩,
  ⟨20594,59049,17,105407637562694374608214,302231454903657293676544,true,103⟩,
  ⟨40277,59049,45,26387386350580924480050634,38685626227668133590597632,false,117⟩,
  ⟨7472,1594323,46,92830753747516370420154077,19807040628566084398385987584,false,123⟩,
  ⟨538913,4782969,47,4358839602823054147058814,38685626227668133590597632,false,119⟩,
  ⟨2133236,4782969,48,1053103536705267253250,2361183241434822606848,false,106⟩,
  ⟨3727559,4782969,49,7537314271983785801864306,9671406556917033397649408,false,121⟩,
  ⟨1070354,43046721,16,246250453817127888321191060,9903520314283042199192993792,false,120⟩,
  ⟨15419261,43046721,9,6928562288889600171976915,19342813113834066795298816,true,119⟩,
  ⟨29768168,129140163,50,38300132234176989496879695395425022,166153499473114484112975882535043072,false,146⟩,
  ⟨72814889,129140163,51,93684632058548484201204989573772712,166153499473114484112975882535043072,false,146⟩,
  ⟨115861610,129140163,45,17353930962611918675891384,19342813113834066795298816,false,116⟩,
  ⟨5853323,14348907,28,7705545043078863267316,18889465931478580854784,false,100⟩,
  ⟨10636292,14348907,52,117457571802241255430809119706,158456325028528675187087900672,false,123⟩,
  ⟨2664677,4782969,17,2694056407445555856748886,4835703278458516698824704,true,107⟩,
  ⟨4259000,4782969,28,275581280016963931073522448,309485009821345068724781056,false,114⟩,
  ⟨184619,531441,53,12816561641974828971,36893488147419103232,false,96⟩,
  ⟨361766,531441,13,822948365089107587291567,1208925819614629174706176,true,108⟩,
  ⟨66521,177147,54,55416104643913672367,147573952589676412928,false,94⟩,
  ⟨125570,177147,16,3427776009791268782399150,4835703278458516698824704,true,109⟩,
  ⟨27155,1594323,55,10295474839242030165839,604462909807314587353088,false,105⟩,
  ⟨558596,4782969,18,2313236331906992547978831659,19807040628566084398385987584,true,119⟩,
  ⟨2152919,4782969,56,278611975252990229607525769,618970019642690137449562112,false,116⟩,
  ⟨3747242,4782969,54,121233828783471735522678241,154742504910672534362390528,false,114⟩,
  ⟨1090037,1594323,26,413270748044118421734572,604462909807314587353088,false,118⟩,
  ⟨204302,531441,57,907711176250641743288,2361183241434822606848,false,105⟩,
  ⟨381449,531441,17,27767148654246558852241142,38685626227668133590597632,true,110⟩,
  ⟨86204,177147,16,294146910155616467276938,604462909807314587353088,false,106⟩,
  ⟨145253,531441,20,42294147990020664581235452,154742504910672534362390528,false,122⟩,
  ⟨322400,531441,17,11734372870030605337754038,19342813113834066795298816,false,109⟩,
  ⟨499547,4782969,16,64647030191319564810146314,618970019642690137449562112,false,116⟩,
  ⟨2093870,4782969,58,132309751011824354147133,302231454903657293676544,false,109⟩,
  ⟨3688193,4782969,46,29830856872069561861032440,38685626227668133590597632,false,114⟩,
  ⟨1030988,1594323,59,12215101027064679166065,18889465931478580854784,false,100⟩,
  ⟨1562429,1594323,28,303293885167876059698406407,309485009821345068724781056,false,114⟩,
  ⟨46838,59049,60,7491647769718328285346,9444732965739290427392,true,102⟩,
  ⟨14033,59049,60,8978295599452667747185,37778931862957161709568,true,104⟩,
  ⟨33716,177147,61,920374309849815679304896,4835703278458516698824704,false,111⟩,
  ⟨92765,177147,51,2532275402669321245579797,4835703278458516698824704,false,111⟩,
  ⟨151814,177147,62,3952194686402155696,4611686018427387904,false,96⟩,
  ⟨53399,59049,16,546628002796119075523662,604462909807314587353088,false,106⟩,
  ⟨3098,6561,63,17839773956812073542063,37778931862957161709568,false,109⟩,
  ⟨5285,19683,64,10144250414821486926193,37778931862957161709568,false,93⟩,
  ⟨11846,19683,65,22737227702473874162716,37778931862957161709568,false,93⟩,
  ⟨18407,177147,66,7851156664472502533163,75557863725914323419136,false,107⟩,
  ⟨77456,531441,67,172068287707173317740,1180591620717411303424,false,104⟩,
  ⟨254603,531441,68,72396649977127733616897,151115727451828646838272,false,106⟩,
  ⟨431750,531441,69,122768559127737282562985,151115727451828646838272,false,109⟩,
  ⟨136505,177147,70,3726276212165251294672254,4835703278458516698824704,false,114⟩,
  ⟨38090,531441,71,21661966474987680921128,302231454903657293676544,false,103⟩,
  ⟨215237,531441,72,122405784776206778813309,302231454903657293676544,false,103⟩,
  ⟨392384,4782969,9,203115727601141420219042195,2475880078570760549798248448,true,126⟩,
  ⟨1986707,4782969,47,2056818174249456540303584205,4951760157141521099596496896,false,126⟩,
  ⟨3581030,4782969,73,441957103406981258412,590295810358705651712,false,96⟩,
  ⟨923825,1594323,74,342044959623101022384,590295810358705651712,false,100⟩,
  ⟨1455266,1594323,2,1103483350512987285411412,1208925819614629174706176,false,115⟩,
  ⟨97139,177147,75,40461356866743686683,73786976294838206464,true,99⟩,
  ⟨156188,531441,13,44412256004566873091281,151115727451828646838272,true,105⟩,
  ⟨333335,1594323,16,517647920634136832886822514,2475880078570760549798248448,false,118⟩,
  ⟨864776,1594323,76,1280728607328151400393,2361183241434822606848,false,104⟩,
  ⟨1396217,4782969,16,45171554993360636099006694,154742504910672534362390528,false,114⟩,
  ⟨2990540,4782969,77,47242377911906647568263,75557863725914323419136,true,111⟩,
  ⟨4584863,4782969,16,607572889328881632627098882386,633825300114114700748351602688,false,126⟩,
  ⟨510482,531441,56,2322497188892575535735543,2417851639229258349412352,false,108⟩,
  ⟨57773,1594323,16,175230528341397467367298,4835703278458516698824704,false,109⟩,
  ⟨589214,1594323,78,13961965790319554950329,37778931862957161709568,false,105⟩,
  ⟨1120655,1594323,79,26554943077971942186852,37778931862957161709568,false,105⟩,
  ⟨234920,531441,9,8349971397826945188971,18889465931478580854784,true,109⟩,
  ⟨412067,1594323,16,624915628443867255775286,2417851639229258349412352,false,108⟩,
  ⟨943508,1594323,80,22357283982087813108011,37778931862957161709568,false,105⟩,
  ⟨1474949,1594323,81,2290500322573693769779395476,2475880078570760549798248448,false,122⟩,
  ⟨116822,177147,45,99655495246627586643146,151115727451828646838272,false,109⟩,
  ⟨175871,177147,82,73255568553338445111,73786976294838206464,true,95⟩,
  ⟨1640,59049,83,2049578074011244658,73786976294838206464,false,97⟩,
  ⟨21323,59049,46,1705295157693268062680,4722366482869645213696,false,101⟩,
  ⟨41006,59049,84,1601277987621980696,2305843009213693952,false,87⟩,
  ⟨8201,19683,29,245955143895838422364,590295810358705651712,false,95⟩,
  ⟨14762,531441,85,500398326749908,18014398509481984,false,85⟩,
  ⟨191909,531441,86,6505197829910569,18014398509481984,false,85⟩,
  ⟨369056,531441,12,13117682963522499204445,18889465931478580854784,true,102⟩,
  ⟨73811,531441,87,81985475744130515854,590295810358705651712,false,108⟩,
  ⟨250958,531441,88,278750745863699066425,590295810358705651712,false,108⟩,
  ⟨428105,531441,89,475516015983267616995,590295810358705651712,false,108⟩,
  ⟨132860,177147,90,3458763260562188266,4611686018427387904,false,96⟩,
  ⟨34445,59049,91,43042342682254692693,73786976294838206464,false,97⟩,
  ⟨54128,59049,92,67638001447200761514,73786976294838206464,false,97⟩,
  ⟨3827,6561,18,45132662891921822967581667,77371252455336267181195264,true,111⟩,
  ⟨6014,531441,17,56037989433705807034472342,4951760157141521099596496896,true,117⟩,
  ⟨183161,1594323,26,71109362853369979454157374,618970019642690137449562112,false,128⟩,
  ⟨714602,1594323,16,1109730810937066767749408116,2475880078570760549798248448,false,118⟩,
  ⟨1246043,1594323,93,3779344082930964097035470,4835703278458516698824704,false,114⟩,
  ⟨360308,4782969,16,11656984123361295856824468,154742504910672534362390528,false,114⟩,
  ⟨1954631,4782969,39,505902552748683791820970164,1237940039285380274899124224,false,122⟩,
  ⟨3548954,14348907,16,19136442343968275349736358,77371252455336267181195264,false,113⟩,
  ⟨8331923,14348907,94,701982184829380693908354,1208925819614629174706176,false,109⟩,
  ⟨13114892,14348907,16,2209914916068514170954157,2417851639229258349412352,false,108⟩,
  ⟨891749,4782969,46,901581118128209017617400,4835703278458516698824704,false,111⟩,
  ⟨2486072,4782969,50,80431430750326866684553690,154742504910672534362390528,false,116⟩,
  ⟨4080395,4782969,95,33003066430137761201337630,38685626227668133590597632,false,120⟩,
  ⟨1423190,4782969,20,179860185300172192463629,604462909807314587353088,false,114⟩,
  ⟨3017513,4782969,96,1562000678513092150263774475,2475880078570760549798248448,false,126⟩,
  ⟨4611836,4782969,97,9325367336080777344517669,9671406556917033397649408,true,110⟩,
  ⟨65063,177147,98,867224067377229271396,2361183241434822606848,false,101⟩,
  ⟨124112,1594323,61,376441775867563457121791,4835703278458516698824704,false,111⟩,
  ⟨655553,1594323,99,242717635337776980394,590295810358705651712,false,100⟩,
  ⟨1186994,1594323,50,3600243961506574589671594,4835703278458516698824704,false,111⟩,
  ⟨301259,1594323,100,27885197147849486670,147573952589676412928,false,107⟩,
  ⟨832700,4782969,16,110347036610188085187415038366,633825300114114700748351602688,false,126⟩,
  ⟨2427023,4782969,9,628168235641067028848042911,1237940039285380274899124224,true,125⟩,
  ⟨4021346,4782969,9,520407457701430226907205235,618970019642690137449562112,true,124⟩,
  ⟨1364141,1594323,16,32324565045154243060649,37778931862957161709568,true,102⟩,
  ⟨478406,531441,16,34825020105933612031321266,38685626227668133590597632,false,112⟩,
  ⟨25697,59049,101,16055469393361553275,36893488147419103232,true,102⟩,
  ⟨45380,177147,46,619387262857698512864661,2417851639229258349412352,false,110⟩,
  ⟨104429,177147,102,11135451634901963250017,18889465931478580854784,false,105⟩,
  ⟨163478,177147,103,35700613690835265266234674,38685626227668133590597632,false,124⟩,
  ⟨12575,59049,18,64363859736271779170659,302231454903657293676544,true,103⟩,
  ⟨32258,177147,104,429967911555965825684,2361183241434822606848,false,98⟩,
  ⟨91307,177147,64,1246237687843061788638357,2417851639229258349412352,false,99⟩,
  ⟨150356,177147,65,2052188234252814571775808,2417851639229258349412352,false,99⟩,
  ⟨51941,4782969,50,210055503279968375273104,19342813113834066795298816,false,113⟩,
  ⟨1646264,4782969,61,6657659874557990640372709,19342813113834066795298816,false,113⟩,
  ⟨3240587,4782969,51,13105264245836012905472314,19342813113834066795298816,false,113⟩,
  ⟨583382,1594323,16,884721360139740923864862,2417851639229258349412352,false,108⟩,
  ⟨1114823,4782969,105,577082677435560518656789517,2475880078570760549798248448,false,125⟩,
  ⟨2709146,4782969,37,1402376036959147368589539000,2475880078570760549798248448,true,121⟩,
  ⟨4303469,4782969,70,2227669396482734218522288482,2475880078570760549798248448,false,123⟩,
  ⟨229088,531441,11,2035669897655697666639,4722366482869645213696,false,106⟩,
  ⟨406235,531441,45,57756672937795937139284,75557863725914323419136,false,108⟩,
  ⟨110990,531441,106,252481311663274341614029,1208925819614629174706176,false,111⟩,
  ⟨288137,4782969,16,298305574624438378124058098,4951760157141521099596496896,false,119⟩,
  ⟨1882460,4782969,20,475803782634670917477920,1208925819614629174706176,false,115⟩,
  ⟨3476783,4782969,18,1757558111679094618093291,2417851639229258349412352,true,106⟩,
  ⟨819578,1594323,107,1213790627918476502531,2361183241434822606848,false,103⟩,
  ⟨1351019,4782969,39,349674180163971877841932276,1237940039285380274899124224,false,122⟩,
  ⟨2945342,4782969,16,1524641719851530605616613908,2475880078570760549798248448,false,118⟩,
  ⟨4539665,4782969,108,18358867807618105121479264,19342813113834066795298816,false,121⟩,
  ⟨465284,4782969,45,7526626546297081776009928,77371252455336267181195264,false,118⟩,
  ⟨2059607,4782969,104,130144703247692073579722,302231454903657293676544,false,105⟩,
  ⟨3653930,4782969,17,3694216344782578743550422,4835703278458516698824704,true,107⟩,
  ⟨996725,4782969,61,125964315427092016636536,604462909807314587353088,false,108⟩,
  ⟨2591048,4782969,50,327451952029530212420899,604462909807314587353088,false,108⟩,
  ⟨4185371,4782969,46,33058724289498025512828,37778931862957161709568,false,104⟩,
  ⟨1528166,1594323,37,18105643215116070177936,18889465931478580854784,true,104⟩,
  ⟨170039,1594323,109,31478385638962115245,295147905179352825856,false,99⟩,
  ⟨701480,1594323,110,1038888165589971124246,2361183241434822606848,false,103⟩,
  ⟨1232921,1594323,61,957323278322628205755490967,1237940039285380274899124224,false,119⟩,
  ⟨347186,531441,111,49361354746027678981603,75557863725914323419136,false,114⟩,
  ⟨524333,531441,112,2385513898282638510548776,2417851639229258349412352,false,106⟩,
  ⟨19136,1594323,113,29020780000991055348559,2417851639229258349412352,false,113⟩,
  ⟨550577,1594323,114,815401685947992029771,2361183241434822606848,false,107⟩,
  ⟨1082018,4782969,115,33384640967213879834,147573952589676412928,false,110⟩,
  ⟨2676341,4782969,116,1385394692112983030113556479,2475880078570760549798248448,false,116⟩,
  ⟨4270664,4782969,117,2158875050426337773482721,2417851639229258349412352,false,103⟩,
  ⟨196283,531441,118,6976663175099421477993,18889465931478580854784,false,99⟩,
  ⟨373430,531441,52,108733659700638638868515896,154742504910672534362390528,false,113⟩,
  ⟨78185,177147,119,4168506118822938598728,9444732965739290427392,false,110⟩,
  ⟨137234,177147,108,234136014103553133051488,302231454903657293676544,false,115⟩,
  ⟨38819,1594323,37,14717700059597326643968,604462909807314587353088,false,109⟩,
  ⟨570260,4782969,45,36899044123654062494432928,309485009821345068724781056,false,120⟩,
  ⟨2164583,4782969,16,286844342403281753571386936324,633825300114114700748351602688,false,126⟩,
  ⟨3758906,4782969,46,3891558144072812399641959357,4951760157141521099596496896,false,121⟩,
  ⟨1101701,1594323,17,3421740836982568699598371798,4951760157141521099596496896,true,117⟩,
  ⟨215966,4782969,55,1788701258410522310637918714,39614081257132168796771975168,false,121⟩,
  ⟨1810289,4782969,52,457562103600705319505669,1208925819614629174706176,false,106⟩,
  ⟨3404612,4782969,13,26891793025174428471074,37778931862957161709568,false,103⟩,
  ⟨747407,1594323,120,35420985274522698461222,75557863725914323419136,false,104⟩,
  ⟨1278848,1594323,121,60606939849827472934268,75557863725914323419136,false,104⟩,
  ⟨393113,1594323,122,18630348890986182145859,75557863725914323419136,false,104⟩,
  ⟨924554,1594323,123,43816303466290956618904,75557863725914323419136,false,104⟩,
  ⟨1455995,1594323,124,34501129020797865545975,37778931862957161709568,false,107⟩,
  ⟨97868,531441,125,1781050331407008723093732,9671406556917033397649408,true,113⟩,
  ⟨275015,531441,93,625606564630752481955441,1208925819614629174706176,false,112⟩,
  ⟨452162,1594323,126,10971539603580041317591077,38685626227668133590597632,false,118⟩,
  ⟨983603,1594323,127,23307371431773521335732,37778931862957161709568,false,105⟩,
  ⟨1515044,1594323,128,35900348719425908572255,37778931862957161709568,false,105⟩,
  ⟨156917,1594323,18,59492730415694703484923,604462909807314587353088,true,104⟩,
  ⟨688358,1594323,104,534487791653136177703526602,1237940039285380274899124224,false,117⟩,
  ⟨1219799,4782969,37,9865984077238850027811472,38685626227668133590597632,true,115⟩,
  ⟨2814122,4782969,46,11653730723734986013701331272,19807040628566084398385987584,false,123⟩,
  ⟨4408445,4782969,18,1141004849995230050822716615,1237940039285380274899124224,false,115⟩,
  ⟨334064,531441,16,742120757518598254373,1180591620717411303424,true,97⟩,
  ⟨511211,1594323,18,12702044748774561153538203107,39614081257132168796771975168,true,120⟩,
  ⟨1042652,1594323,53,24706591130401564362013,37778931862957161709568,false,106⟩,
  ⟨1574093,1594323,129,18649784209026975799267,18889465931478580854784,false,105⟩,
  ⟨58502,531441,61,8317576919605083544043,75557863725914323419136,false,105⟩,
  ⟨235649,531441,51,33503531494909858017088,75557863725914323419136,false,105⟩,
  ⟨412796,531441,50,58689486070214632490134,75557863725914323419136,false,105⟩,
  ⟨117551,531441,18,133703160890986733613843,604462909807314587353088,false,104⟩,
  ⟨294698,531441,130,20949424843339058087387,37778931862957161709568,false,101⟩,
  ⟨471845,531441,131,16771201065495722661955,18889465931478580854784,false,108⟩,
  ⟨176600,177147,132,38566215633625497384057031,38685626227668133590597632,false,117⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover182_729 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.leaf 3) (.leaf 4)) (.split (.leaf 5) (.leaf 6) (.leaf 7)) (.split (.leaf 8) (.leaf 9) (.leaf 10))) (.leaf 11) (.split (.leaf 12) (.leaf 13) (.leaf 14))) (.leaf 15) (.leaf 16)) (.split (.leaf 17) (.split (.leaf 18) (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.split (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.leaf 25) (.leaf 26))) (.leaf 27)) (.split (.leaf 28) (.leaf 29) (.leaf 30))) (.split (.leaf 31) (.split (.leaf 32) (.leaf 33) (.split (.leaf 34) (.leaf 35) (.leaf 36))) (.leaf 37)) (.leaf 38)) (.split (.split (.split (.split (.split (.leaf 39) (.leaf 40) (.split (.leaf 41) (.leaf 42) (.split (.leaf 43) (.leaf 44) (.leaf 45)))) (.split (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.leaf 49) (.leaf 50)) (.split (.leaf 51) (.leaf 52) (.leaf 53))) (.leaf 54) (.leaf 55)) (.split (.split (.split (.split (.leaf 56) (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.split (.split (.split (.leaf 60) (.leaf 61) (.split (.leaf 62) (.leaf 63) (.leaf 64))) (.leaf 65) (.leaf 66)) (.leaf 67) (.leaf 68))) (.leaf 69) (.leaf 70)) (.leaf 71) (.leaf 72)) (.split (.split (.split (.leaf 73) (.split (.leaf 74) (.leaf 75) (.leaf 76)) (.leaf 77)) (.leaf 78) (.leaf 79)) (.leaf 80) (.split (.leaf 81) (.leaf 82) (.split (.split (.leaf 83) (.leaf 84) (.leaf 85)) (.leaf 86) (.leaf 87)))) (.leaf 88)) (.split (.leaf 89) (.split (.leaf 90) (.leaf 91) (.leaf 92)) (.leaf 93))) (.leaf 94) (.split (.leaf 95) (.leaf 96) (.split (.split (.leaf 97) (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.leaf 101)) (.split (.split (.leaf 102) (.leaf 103) (.split (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.leaf 107) (.leaf 108))) (.leaf 109) (.split (.leaf 110) (.split (.leaf 111) (.leaf 112) (.split (.leaf 113) (.leaf 114) (.leaf 115))) (.leaf 116))) (.split (.split (.split (.leaf 117) (.leaf 118) (.leaf 119)) (.leaf 120) (.split (.leaf 121) (.leaf 122) (.leaf 123))) (.leaf 124) (.leaf 125))))) (.split (.split (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.leaf 129) (.split (.split (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.split (.leaf 133) (.leaf 134) (.leaf 135)) (.leaf 136)) (.leaf 137) (.leaf 138))) (.leaf 139) (.split (.split (.split (.split (.leaf 140) (.split (.leaf 141) (.leaf 142) (.leaf 143)) (.split (.split (.leaf 144) (.leaf 145) (.split (.leaf 146) (.leaf 147) (.leaf 148))) (.split (.leaf 149) (.leaf 150) (.leaf 151)) (.split (.leaf 152) (.leaf 153) (.leaf 154)))) (.leaf 155) (.split (.split (.leaf 156) (.leaf 157) (.leaf 158)) (.split (.leaf 159) (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.leaf 163)) (.leaf 164))) (.leaf 165) (.split (.leaf 166) (.leaf 167) (.leaf 168))) (.split (.leaf 169) (.split (.leaf 170) (.leaf 171) (.leaf 172)) (.split (.split (.split (.split (.leaf 173) (.leaf 174) (.leaf 175)) (.leaf 176) (.split (.leaf 177) (.leaf 178) (.leaf 179))) (.leaf 180) (.leaf 181)) (.split (.leaf 182) (.split (.split (.leaf 183) (.leaf 184) (.leaf 185)) (.leaf 186) (.split (.leaf 187) (.leaf 188) (.leaf 189))) (.split (.split (.leaf 190) (.leaf 191) (.leaf 192)) (.split (.leaf 193) (.leaf 194) (.leaf 195)) (.leaf 196))) (.split (.split (.leaf 197) (.leaf 198) (.leaf 199)) (.leaf 200) (.leaf 201)))) (.split (.split (.split (.split (.leaf 202) (.leaf 203) (.split (.leaf 204) (.leaf 205) (.leaf 206))) (.leaf 207) (.leaf 208)) (.leaf 209) (.leaf 210)) (.split (.split (.split (.leaf 211) (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.leaf 215)) (.split (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.leaf 219) (.leaf 220)) (.split (.leaf 221) (.leaf 222) (.leaf 223))) (.split (.leaf 224) (.leaf 225) (.split (.leaf 226) (.leaf 227) (.leaf 228))) (.split (.split (.leaf 229) (.leaf 230) (.split (.leaf 231) (.leaf 232) (.leaf 233))) (.leaf 234) (.split (.leaf 235) (.leaf 236) (.leaf 237)))) (.split (.split (.leaf 238) (.leaf 239) (.leaf 240)) (.split (.leaf 241) (.leaf 242) (.leaf 243)) (.leaf 244))))))
theorem sector182_729 : Span 182 729 := section_paid cover182_729 paths (by decide +kernel)
#print axioms sector182_729
end CollatzConjecture.Row314Shared32DirectPage0046
