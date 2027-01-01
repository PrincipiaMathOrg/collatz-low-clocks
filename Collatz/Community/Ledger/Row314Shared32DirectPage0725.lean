import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C43
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F14
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F24
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Common34F40
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet006
import Collatz.Community.Ledger.Row314Exact30ComplementWallet027
import Collatz.Community.Ledger.Row314Exact30ComplementWallet110
import Collatz.Community.Ledger.Row314Exact30ComplementWallet151
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry020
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
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor019
import Collatz.Community.Ledger.Row314Shared54Floor020
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0725
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(401573170,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet111 k⟩
private def p1 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p2 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p3 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p4 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p5 : Price := ⟨(321993640594,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry314 k⟩
private def p6 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p7 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p8 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p9 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p10 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p11 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p12 : Price := ⟨(931879010098,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet794 k⟩
private def p13 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p14 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p15 : Price := ⟨(895361842,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet254 k⟩
private def p16 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p17 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p18 : Price := ⟨(686136466,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry544 k⟩
private def p19 : Price := ⟨(14261709394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry538 k⟩
private def p20 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p21 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p22 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p23 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p24 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p25 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p26 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p27 : Price := ⟨(8643289906,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1224 k⟩
private def p28 : Price := ⟨(123654251314,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet521 k⟩
private def p29 : Price := ⟨(22509048466,97844723712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3646 k⟩
private def p30 : Price := ⟨(164819247922,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1290 k⟩
private def p31 : Price := ⟨(98610500242,97844723712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2661 k⟩
private def p32 : Price := ⟨(6531993298,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry11 k⟩
private def p33 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p34 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p35 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p36 : Price := ⟨(892342162,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry493 k⟩
private def p37 : Price := ⟨(42692626,75497472),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry489 k⟩
private def p38 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p39 : Price := ⟨(2961679762,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1109 k⟩
private def p40 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p41 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p42 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p43 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p44 : Price := ⟨(16113771154,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1408 k⟩
private def p45 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p46 : Price := ⟨(432277138,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry279 k⟩
private def p47 : Price := ⟨(73605252754,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry124 k⟩
private def p48 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p49 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p50 : Price := ⟨(11032602418,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet193 k⟩
private def p51 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p52 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p53 : Price := ⟨(134030199250,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry266 k⟩
private def p54 : Price := ⟨(47681708338,48922361856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet222 k⟩
private def p55 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p56 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p57 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p58 : Price := ⟨(521989714,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1407 k⟩
private def p59 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p60 : Price := ⟨(5190558994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry856 k⟩
private def p61 : Price := ⟨(4642399954,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry234 k⟩
private def p62 : Price := ⟨(14306076370,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2346 k⟩
private def p63 : Price := ⟨(3434440402,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2345 k⟩
private def p64 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p65 : Price := ⟨(536323474,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1055 k⟩
private def p66 : Price := ⟨(1622501074,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1545 k⟩
private def p67 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p68 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p69 : Price := ⟨(5895160210,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry48 k⟩
private def p70 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p71 : Price := ⟨(4818878002,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet106 k⟩
private def p72 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p73 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p74 : Price := ⟨(48283204239154,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet464 k⟩
private def p75 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p76 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p77 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p78 : Price := ⟨(2744478226,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry330 k⟩
private def p79 : Price := ⟨(9531049618,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry464 k⟩
private def p80 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p81 : Price := ⟨(40642975378,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry181 k⟩
private def p82 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p83 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p84 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p85 : Price := ⟨(8456314258,9172942848),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry362 k⟩
private def p86 : Price := ⟨(11513961874,9172942848),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry402 k⟩
private def p87 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p88 : Price := ⟨(27663236146,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet846 k⟩
private def p89 : Price := ⟨(124227487378,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1022 k⟩
private def p90 : Price := ⟨(8263370386,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry937 k⟩
private def p91 : Price := ⟨(185904991097650,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray654 k⟩
private def p92 : Price := ⟨(344234665497394,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1346 k⟩
private def p93 : Price := ⟨(27575316697906,474989023199232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1347 k⟩
private def p94 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p95 : Price := ⟨(12460821778,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1402 k⟩
private def p96 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p97 : Price := ⟨(4989020050,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry316 k⟩
private def p98 : Price := ⟨(235242514,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1404 k⟩
private def p99 : Price := ⟨(369337618,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry481 k⟩
private def p100 : Price := ⟨(211915262098,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry164 k⟩
private def p101 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p102 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p103 : Price := ⟨(41780242,150994944),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry158 k⟩
private def p104 : Price := ⟨(290830429234,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet245 k⟩
private def p105 : Price := ⟨(63497989522,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry37 k⟩
private def p106 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def p107 : Price := ⟨(3669893938,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet168 k⟩
private def p108 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p109 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p110 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p111 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p112 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p113 : Price := ⟨(28970190226,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry41 k⟩
private def p114 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p115 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p116 : Price := ⟨(209134605106,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet489 k⟩
private def p117 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p118 : Price := ⟨(103905154450,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1634 k⟩
private def p119 : Price := ⟨(31754953522,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet79 k⟩
private def p120 : Price := ⟨(28760910130,695784701952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet283 k⟩
private def p121 : Price := ⟨(6421846744882,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet422 k⟩
private def p122 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p123 : Price := ⟨(808458706738,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet449 k⟩
private def p124 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p125 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p126 : Price := ⟨(113449526290,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2418 k⟩
private def p127 : Price := ⟨(2088427115314,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet606 k⟩
private def p128 : Price := ⟨(4562328277810,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet608 k⟩
private def p129 : Price := ⟨(7036229440306,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet607 k⟩
private def p130 : Price := ⟨(91633913650,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet78 k⟩
private def p131 : Price := ⟨(14324502322,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet77 k⟩
private def p132 : Price := ⟨(168943324978,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray149 k⟩
private def p133 : Price := ⟨(10365650578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1067 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133]
private def entries : Array Entry := #[
  ⟨1085,531441,0,157992000996097470612204,77371252455336267181195264,true,113⟩,
  ⟨178232,531441,1,810887796440880829094080,2417851639229258349412352,false,101⟩,
  ⟨355379,531441,2,3233676685701267224463070,4835703278458516698824704,false,109⟩,
  ⟨60134,1594323,3,364783242890283076003263,9671406556917033397649408,true,118⟩,
  ⟨591575,1594323,4,459338934851749658694790693,1237940039285380274899124224,false,117⟩,
  ⟨1123016,1594323,5,26610889117844942738681,37778931862957161709568,true,109⟩,
  ⟨237281,4782969,4,30706858057314562563979338,618970019642690137449562112,false,116⟩,
  ⟨1831604,4782969,6,1896241583505690200377333667,4951760157141521099596496896,false,124⟩,
  ⟨3425927,4782969,7,6927399028423562305161709,9671406556917033397649408,false,117⟩,
  ⟨768722,1594323,8,38200820998763571222416046782,79228162514264337593543950336,false,129⟩,
  ⟨1300163,1594323,9,246468385709832574540190,302231454903657293676544,false,110⟩,
  ⟨414428,1594323,10,2455063183577106605829,9444732965739290427392,false,99⟩,
  ⟨945869,1594323,11,11475573771243936593839203,19342813113834066795298816,true,109⟩,
  ⟨1477310,4782969,12,186699772317937071447279,604462909807314587353088,true,116⟩,
  ⟨3071633,4782969,13,24843994170904017102824917,38685626227668133590597632,false,114⟩,
  ⟨4665956,4782969,14,73709380690351682877000,75557863725914323419136,false,102⟩,
  ⟨119183,177147,15,1626712842912889704144338,2417851639229258349412352,true,108⟩,
  ⟨20768,59049,16,870795055810462921469075926,2475880078570760549798248448,true,116⟩,
  ⟨40451,59049,17,6470063840233038983924,9444732965739290427392,false,104⟩,
  ⟨7646,59049,9,20037467674671147177945588,154742504910672534362390528,false,119⟩,
  ⟨27329,1594323,18,10118597898821700103,590295810358705651712,true,101⟩,
  ⟨558770,1594323,19,827535472073561002694,2361183241434822606848,false,102⟩,
  ⟨1090211,1594323,20,52907099834018535996699593,77371252455336267181195264,false,115⟩,
  ⟨204476,1594323,4,40644897555108062123494984158,316912650057057350374175801344,false,125⟩,
  ⟨735917,4782969,21,1453185554088425426829,9444732965739290427392,false,105⟩,
  ⟨2330240,4782969,22,36811439008012177887682,75557863725914323419136,true,109⟩,
  ⟨3924563,4782969,23,7749674197914619045091,9444732965739290427392,false,100⟩,
  ⟨1267358,1594323,13,1968124981196455435205303517,2475880078570760549798248448,false,120⟩,
  ⟨381623,4782969,16,1543323043377979215236106,19342813113834066795298816,false,109⟩,
  ⟨1975946,4782969,24,15607280106750002891280,37778931862957161709568,false,103⟩,
  ⟨3570269,4782969,2,112801029577609560511214,151115727451828646838272,false,104⟩,
  ⟨913064,1594323,25,1384696687676494988851045,2417851639229258349412352,true,113⟩,
  ⟨1444505,1594323,26,17525177872689982175907968,19342813113834066795298816,false,118⟩,
  ⟨86378,177147,4,1151330604835855405991,2361183241434822606848,false,98⟩,
  ⟨145427,177147,9,1938391685314129608273,2361183241434822606848,false,103⟩,
  ⟨47012,531441,27,835497623800452361514,9444732965739290427392,false,103⟩,
  ⟨224159,1594323,28,331978495476129097553,2361183241434822606848,true,105⟩,
  ⟨755600,1594323,29,559519787977201649918,1180591620717411303424,true,97⟩,
  ⟨1287041,1594323,30,30497610502922840033906,37778931862957161709568,false,112⟩,
  ⟨401306,1594323,10,9509315023502194639701,37778931862957161709568,false,101⟩,
  ⟨932747,1594323,31,690696634723580683631,1180591620717411303424,true,97⟩,
  ⟨1464188,1594323,32,2168454349925435569546,2361183241434822606848,false,101⟩,
  ⟨106061,177147,3,370588856701056050375907731,618970019642690137449562112,true,124⟩,
  ⟨165110,531441,33,5868654343485033801870,18889465931478580854784,true,104⟩,
  ⟨342257,531441,34,12165142987311227420132,18889465931478580854784,true,104⟩,
  ⟨519404,531441,35,9230815815568710519196,9444732965739290427392,false,108⟩,
  ⟨14207,531441,16,4039830656620284275702,151115727451828646838272,true,102⟩,
  ⟨191354,1594323,36,566788956325310762727,4722366482869645213696,false,104⟩,
  ⟨722795,1594323,37,1096146492048311893653683,2417851639229258349412352,false,104⟩,
  ⟨1254236,1594323,38,30433552615329034828657826,38685626227668133590597632,false,112⟩,
  ⟨368501,531441,39,3274489029932480692746,4722366482869645213696,false,100⟩,
  ⟨73256,177147,4,63991194747361691415758196,154742504910672534362390528,false,114⟩,
  ⟨132305,177147,40,7053956891942496919955,9444732965739290427392,false,107⟩,
  ⟨33890,59049,4,2841981257652374976181784239,4951760157141521099596496896,false,119⟩,
  ⟨53573,177147,41,731212235790942167324949,2417851639229258349412352,true,109⟩,
  ⟨112622,177147,42,1537162782200694950462399,2417851639229258349412352,true,109⟩,
  ⟨171671,177147,43,2343113328610447733599850,2417851639229258349412352,true,109⟩,
  ⟨3272,19683,44,6133360793717063932,36893488147419103232,false,97⟩,
  ⟨9833,531441,45,2796079813395357141232,151115727451828646838272,true,107⟩,
  ⟨186980,1594323,46,35445325976003270724881,302231454903657293676544,false,101⟩,
  ⟨718421,1594323,47,17023643034652796077131,37778931862957161709568,false,107⟩,
  ⟨1249862,1594323,14,30327419210040507713183309,38685626227668133590597632,false,111⟩,
  ⟨364127,4782969,48,48253089869079985244940705920,633825300114114700748351602688,false,134⟩,
  ⟨1958450,4782969,49,15840343622260633473371738,38685626227668133590597632,false,120⟩,
  ⟨3552773,4782969,50,7015515714066571778215,9444732965739290427392,false,104⟩,
  ⟨895568,4782969,38,1810884448472484279976427,9671406556917033397649408,false,110⟩,
  ⟨2489891,4782969,8,40277493072891963300209324,77371252455336267181195264,false,119⟩,
  ⟨4084214,4782969,6,16516977639501013090151987,19342813113834066795298816,false,116⟩,
  ⟨1427009,1594323,51,2216052615950454776954644935,2475880078570760549798248448,false,123⟩,
  ⟨68882,1594323,52,26115621595909164608794,604462909807314587353088,true,101⟩,
  ⟨600323,1594323,53,14225203637396710024570,37778931862957161709568,false,106⟩,
  ⟨1131764,1594323,54,26818180925049097261094,37778931862957161709568,true,101⟩,
  ⟨246029,1594323,55,186556334260110459740497,1208925819614629174706176,false,104⟩,
  ⟨777470,1594323,56,2358126429859947405236884,4835703278458516698824704,false,102⟩,
  ⟨1308911,4782969,57,2710205455482506561885383399,9903520314283042199192993792,false,128⟩,
  ⟨2903234,4782969,9,93927795212138343150255454,154742504910672534362390528,false,119⟩,
  ⟨4497557,4782969,38,4656276165835600680673690036,4951760157141521099596496896,false,119⟩,
  ⟨423176,531441,1,3850577103940831083160852,4835703278458516698824704,false,102⟩,
  ⟨127931,177147,58,54566028870702584657938,75557863725914323419136,false,105⟩,
  ⟨29516,59049,11,9442078433895970402147,18889465931478580854784,true,99⟩,
  ⟨49199,177147,38,2623094512953694003401,9444732965739290427392,true,100⟩,
  ⟨108248,531441,59,3939900644602395861355278,19342813113834066795298816,false,107⟩,
  ⟨285395,1594323,4,27050794312188588870974,151115727451828646838272,false,104⟩,
  ⟨816836,1594323,60,19355675865699534454266,37778931862957161709568,false,105⟩,
  ⟨1348277,1594323,61,1022356900907261494105260,1208925819614629174706176,false,106⟩,
  ⟨462542,4782969,62,116910481855266947163572,1208925819614629174706176,false,106⟩,
  ⟨2056865,4782969,63,519885755060143338732298,1208925819614629174706176,false,106⟩,
  ⟨3651188,4782969,64,29531552904480631369632586,38685626227668133590597632,false,122⟩,
  ⟨993983,1594323,65,12059307500330835728951101,19342813113834066795298816,false,107⟩,
  ⟨1525424,1594323,66,1156681991975553624628169,1208925819614629174706176,false,106⟩,
  ⟨167297,531441,7,380568881355941871857537,1208925819614629174706176,false,114⟩,
  ⟨344444,4782969,67,174120923235737391872519,2417851639229258349412352,false,113⟩,
  ⟨1938767,4782969,9,61254466852843135938121,151115727451828646838272,false,109⟩,
  ⟨3533090,4782969,68,55813188001726342442106,75557863725914323419136,false,108⟩,
  ⟨875885,4782969,11,7084337685957146446693115,38685626227668133590597632,true,110⟩,
  ⟨2470208,4782969,13,4994886607128297744223074,9671406556917033397649408,false,112⟩,
  ⟨4064531,4782969,14,4109344396383654438386476,4835703278458516698824704,false,108⟩,
  ⟨1407326,4782969,4,364247699204559827949646674,1237940039285380274899124224,false,117⟩,
  ⟨3001649,4782969,40,1553788757932706505832042841,2475880078570760549798248448,false,125⟩,
  ⟨4595972,4782969,7,9516328469825173423059168397,9903520314283042199192993792,false,127⟩,
  ⟨521591,531441,69,37078732117677957968595,37778931862957161709568,false,105⟩,
  ⟨16394,19683,16,2013857025796547068145654,2417851639229258349412352,true,106⟩,
  ⟨5459,59049,70,6821758169694272490,73786976294838206464,false,92⟩,
  ⟨25142,177147,71,654529519471673777,4611686018427387904,true,91⟩,
  ⟨84191,177147,3,18385800305832282952123791,38685626227668133590597632,true,120⟩,
  ⟨143240,531441,72,10427003016129442494107932,38685626227668133590597632,false,114⟩,
  ⟨320387,531441,73,23322211758685487024307143,38685626227668133590597632,false,114⟩,
  ⟨497534,531441,48,276316989908153774677,295147905179352825856,false,103⟩,
  ⟨44825,59049,7,458859116131011871812077,604462909807314587353088,false,113⟩,
  ⟨12020,177147,74,1281733213127932765675,18889465931478580854784,false,118⟩,
  ⟨71069,1594323,75,107779155298903130793766,2417851639229258349412352,false,107⟩,
  ⟨602510,1594323,76,913729701708655913931216,2417851639229258349412352,false,113⟩,
  ⟨1133951,1594323,77,859840124059204348534334,1208925819614629174706176,false,105⟩,
  ⟨248216,531441,78,70580500769153885969921,151115727451828646838272,false,105⟩,
  ⟨425363,531441,79,118117587812268979409,147573952589676412928,false,92⟩,
  ⟨130118,1594323,14,50516279298841058425774983,618970019642690137449562112,false,115⟩,
  ⟨661559,4782969,3,342452825572983694545291023,2475880078570760549798248448,true,126⟩,
  ⟨2255882,4782969,24,570188566941684836170908,1208925819614629174706176,false,108⟩,
  ⟨3850205,4782969,38,124564971538759837150674370,154742504910672534362390528,false,114⟩,
  ⟨1193000,1594323,49,1852651836242537933568620314,2475880078570760549798248448,false,126⟩,
  ⟨307265,1594323,80,931958796295364291043045,4835703278458516698824704,false,102⟩,
  ⟨838706,1594323,81,1242119086481870047518,2361183241434822606848,true,104⟩,
  ⟨1370147,1594323,82,129867530685449231987276,151115727451828646838272,false,120⟩,
  ⟨484412,1594323,83,89676462437044239082,295147905179352825856,false,102⟩,
  ⟨1015853,4782969,84,65731418738944818760735408,309485009821345068724781056,false,122⟩,
  ⟨2610176,4782969,4,691786091230794444809549657426,1267650600228229401496703205376,false,127⟩,
  ⟨4204499,4782969,48,66419618803672248838848,75557863725914323419136,false,111⟩,
  ⟨1547294,1594323,25,2402847409258262500190453303,2475880078570760549798248448,true,123⟩,
  ⟨31703,531441,16,2307797511557118160278534,38685626227668133590597632,true,110⟩,
  ⟨208850,1594323,85,19795581060043180586559,151115727451828646838272,false,99⟩,
  ⟨740291,4782969,17,95802013300944526721912348,618970019642690137449562112,false,120⟩,
  ⟨2334614,4782969,3,151062676590920619602549407,309485009821345068724781056,true,123⟩,
  ⟨3928937,4782969,4,63556086632842243961035284,77371252455336267181195264,false,113⟩,
  ⟨1271732,1594323,86,120539399361262278478740,151115727451828646838272,false,99⟩,
  ⟨385997,531441,87,54879326165369545352885,75557863725914323419136,false,101⟩,
  ⟨90752,177147,16,1238662579826712438189706,2417851639229258349412352,true,106⟩,
  ⟨149801,177147,88,2044613126236465221327176,2417851639229258349412352,false,114⟩,
  ⟨51386,1594323,89,2435285470672027486451,75557863725914323419136,true,107⟩,
  ⟨582827,1594323,90,27621240045976801959497,75557863725914323419136,true,107⟩,
  ⟨1114268,4782969,91,17602398207093858810847,75557863725914323419136,false,120⟩,
  ⟨2708591,4782969,92,42788352782398633283892,75557863725914323419136,false,120⟩,
  ⟨4302914,4782969,93,67974307357703407756938,75557863725914323419136,false,120⟩,
  ⟨228533,531441,94,2079475903188534843673628,4835703278458516698824704,false,108⟩,
  ⟨405680,531441,95,901215086916025490710,1180591620717411303424,true,104⟩,
  ⟨110435,531441,1,1004875174642197799490360,4835703278458516698824704,false,102⟩,
  ⟨287582,531441,96,5233552534923406731530500,9671406556917033397649408,true,108⟩,
  ⟨464729,1594323,2,2819118240187472621360110,9671406556917033397649408,false,110⟩,
  ⟨996170,4782969,13,515662543003859947000311773,2475880078570760549798248448,false,120⟩,
  ⟨2590493,4782969,16,5238108994247839050519742,9671406556917033397649408,false,108⟩,
  ⟨4184816,4782969,3,4131792568304126065951,4722366482869645213696,true,107⟩,
  ⟨1527611,1594323,56,4633361305732747443229856,4835703278458516698824704,false,102⟩,
  ⟨169484,531441,97,48192985591105197549432,151115727451828646838272,false,106⟩,
  ⟨346631,531441,98,98564894741714746495528,151115727451828646838272,false,107⟩,
  ⟨523778,531441,4,76255643592870039266103892,77371252455336267181195264,false,113⟩,
  ⟨18581,19683,99,34828296019487477557,36893488147419103232,false,92⟩,
  ⟨1545,177147,94,84360871995307370984870,9671406556917033397649408,false,109⟩,
  ⟨60594,531441,100,538437997661835693933,4722366482869645213696,true,106⟩,
  ⟨237741,531441,101,1081630801212612658432013,2417851639229258349412352,true,112⟩,
  ⟨414888,531441,11,3775162695244730883138787,4835703278458516698824704,true,107⟩,
  ⟨119643,531441,102,272165218469722068170189,1208925819614629174706176,false,111⟩,
  ⟨296790,1594323,73,115223977245798137128771327,618970019642690137449562112,false,118⟩,
  ⟨828231,1594323,1,157005525940768969537089,302231454903657293676544,false,98⟩,
  ⟨1359672,1594323,2,515498688483976134858544,604462909807314587353088,false,106⟩,
  ⟨473937,1594323,103,5615186275413931517227,18889465931478580854784,false,98⟩,
  ⟨1005378,1594323,104,1488959364905015641936,2361183241434822606848,true,108⟩,
  ⟨1536819,1594323,9,582661234018122200119998,604462909807314587353088,false,111⟩,
  ⟨21228,177147,11,1158961600541644415168219,9671406556917033397649408,true,108⟩,
  ⟨80277,177147,105,4280042759942046433318,9444732965739290427392,false,107⟩,
  ⟨139326,177147,52,1857071770463785810612,2361183241434822606848,true,93⟩,
  ⟨40911,531441,9,11633137130666570100788,151115727451828646838272,false,109⟩,
  ⟨218058,531441,106,1937657696289878720214,4722366482869645213696,false,99⟩,
  ⟨395205,531441,4,112376955431885667992970,151115727451828646838272,false,104⟩,
  ⟨99960,1594323,13,37898364685604115221536,604462909807314587353088,false,108⟩,
  ⟨631401,1594323,26,29923250161005288875735,75557863725914323419136,false,110⟩,
  ⟨1162842,1594323,107,440873637890480506790262,604462909807314587353088,false,112⟩,
  ⟨277107,1594323,6,881314791956678122001061632321,5070602400912917605986812821504,false,134⟩,
  ⟨808548,4782969,4,3269851166103342680184954,19342813113834066795298816,false,111⟩,
  ⟨2402871,4782969,7,38869822149525459781138597,77371252455336267181195264,false,120⟩,
  ⟨3997194,4782969,4,8276510673233606251716694900,9903520314283042199192993792,false,120⟩,
  ⟨1339989,1594323,49,8128578934794025152827459,9671406556917033397649408,false,118⟩,
  ⟨454254,531441,4,64583795907711092154166,75557863725914323419136,false,103⟩,
  ⟨159009,177147,80,264928182994567984753,295147905179352825856,false,88⟩,
  ⟨8106,4782969,70,4097788100408207275117,2417851639229258349412352,false,107⟩,
  ⟨1602429,4782969,4,829489494538404854182470002,2475880078570760549798248448,false,118⟩,
  ⟨3196752,4782969,13,26476525664991867265843513560,39614081257132168796771975168,false,124⟩,
  ⟨539547,1594323,48,26183805142751276958809728,77371252455336267181195264,false,121⟩,
  ⟨1070988,1594323,11,406048614280182547025063,604462909807314587353088,true,104⟩,
  ⟨185253,4782969,102,93647848812602960957056,2417851639229258349412352,false,112⟩,
  ⟨1779576,4782969,20,3514056231337327125369,9444732965739290427392,false,102⟩,
  ⟨3373899,4782969,108,218310264528909891485688276,309485009821345068724781056,false,120⟩,
  ⟨716694,1594323,4,34780610971121973312275786,77371252455336267181195264,false,113⟩,
  ⟨1248135,1594323,45,1848481093024721141744,2361183241434822606848,true,101⟩,
  ⟨362400,1594323,9,8386134774389543821,36893488147419103232,false,97⟩,
  ⟨893841,1594323,94,43377416799492669665741926,77371252455336267181195264,false,112⟩,
  ⟨1425282,1594323,109,540373705348474677547970,604462909807314587353088,false,108⟩,
  ⟨67155,531441,38,298369409219002076681,2361183241434822606848,false,98⟩,
  ⟨244302,4782969,110,15807727238400155159599305,309485009821345068724781056,false,123⟩,
  ⟨1838625,4782969,111,929448415459753995321819,2417851639229258349412352,false,115⟩,
  ⟨3432948,4782969,112,27766383389912108455348315,38685626227668133590597632,false,112⟩,
  ⟨775743,4782969,13,200779802207531762293855421,1237940039285380274899124224,false,119⟩,
  ⟨2370066,4782969,4,314074358768294495877237555722,633825300114114700748351602688,false,126⟩,
  ⟨3964389,4782969,113,15656633937547586246133,18889465931478580854784,false,105⟩,
  ⟨1307184,4782969,114,660798233323169734276002,2417851639229258349412352,false,116⟩,
  ⟨2901507,4782969,9,192249696057153620202416245913,316912650057057350374175801344,false,130⟩,
  ⟨4495830,4782969,101,290905513746262438470513357,309485009821345068724781056,false,119⟩,
  ⟨421449,4782969,49,13635067504780541815443745,154742504910672534362390528,true,122⟩,
  ⟨2015772,4782969,4,32607951237502359968120194,77371252455336267181195264,false,113⟩,
  ⟨3610095,4782969,115,1868747799123662368912591036,2475880078570760549798248448,true,124⟩,
  ⟨952890,1594323,3,11838212798024422856592393619,19807040628566084398385987584,true,129⟩,
  ⟨1484331,4782969,3,48022290818263327229308307,154742504910672534362390528,true,122⟩,
  ⟨3078654,4782969,38,199206251576975010700210210,309485009821345068724781056,false,115⟩,
  ⟨4672977,4782969,70,19351546977115095484275455882,19807040628566084398385987584,false,120⟩,
  ⟨126204,1594323,4,6124591543219652134055402,77371252455336267181195264,false,113⟩,
  ⟨657645,4782969,48,2723414103750975248593391232,19807040628566084398385987584,false,129⟩,
  ⟨2251968,4782969,70,145715015311557344500865336,309485009821345068724781056,false,114⟩,
  ⟨3846291,4782969,3,248876685252005700742459135,309485009821345068724781056,true,123⟩,
  ⟨1189086,4782969,16,76940568684591773673133966,309485009821345068724781056,true,113⟩,
  ⟨2783409,4782969,112,11256389914065008119670540,19342813113834066795298816,false,111⟩,
  ⟨4377732,4782969,3,8851997142671515192385111,9671406556917033397649408,true,118⟩,
  ⟨303351,531441,11,353313536918168363700516547,618970019642690137449562112,true,114⟩,
  ⟨480498,1594323,116,45543365624923915705053,151115727451828646838272,false,110⟩,
  ⟨1011939,1594323,117,1534644396408535434418313,2417851639229258349412352,false,115⟩,
  ⟨1543380,1594323,4,18724759542546305740446110,19342813113834066795298816,false,111⟩,
  ⟨27789,59049,4,291295073930961298540027274,618970019642690137449562112,false,116⟩,
  ⟨47472,177147,14,1265509068328496325234,4722366482869645213696,false,98⟩,
  ⟨106521,531441,43,496261525979799177099011209,2475880078570760549798248448,true,119⟩,
  ⟨283668,531441,41,1321554885503386027031760692,2475880078570760549798248448,true,119⟩,
  ⟨460815,531441,42,2146848245026972876964510174,2475880078570760549798248448,true,119⟩,
  ⟨165570,177147,118,4413753390241593134364,4722366482869645213696,false,106⟩,
  ⟨14667,59049,16,614984722708120627538269965,2475880078570760549798248448,true,116⟩,
  ⟨34350,59049,119,42923631734600886031,73786976294838206464,false,101⟩,
  ⟨54033,531441,16,491660469130923248134358,4835703278458516698824704,true,107⟩,
  ⟨231180,531441,120,525890390487607203602350,1208925819614629174706176,false,113⟩,
  ⟨408327,531441,121,29027051990390112349096,37778931862957161709568,false,116⟩,
  ⟨113082,177147,48,6173765000424550621356806,9671406556917033397649408,false,118⟩,
  ⟨172131,177147,122,9397567186063561753906608,9671406556917033397649408,false,116⟩,
  ⟨3732,6561,3,2750772864756155074570241,4835703278458516698824704,true,117⟩,
  ⟨5919,19683,4,5680565048926641459434,18889465931478580854784,false,101⟩,
  ⟨12480,59049,123,3992351230917611692565,18889465931478580854784,true,111⟩,
  ⟨32163,59049,38,329242875991801769946465,604462909807314587353088,false,106⟩,
  ⟨51846,59049,124,8292664259284999464543,9444732965739290427392,false,97⟩,
  ⟨19041,59049,125,3045590389429838115992,9444732965739290427392,false,97⟩,
  ⟨38724,59049,67,6342486744415165363326720,9671406556917033397649408,false,115⟩,
  ⟨58407,177147,126,1557013172209338622375,4722366482869645213696,false,106⟩,
  ⟨117456,531441,38,1068760860387289438529216,4835703278458516698824704,false,109⟩,
  ⟨294603,531441,38,2744997840083758084919418308,4951760157141521099596496896,false,119⟩,
  ⟨471750,1594323,122,11446834789403468189543682,38685626227668133590597632,false,118⟩,
  ⟨1003191,1594323,38,97368174127838050878971587,154742504910672534362390528,false,114⟩,
  ⟨1534632,1594323,51,1163664133578611164060700,1208925819614629174706176,false,112⟩,
  ⟨176505,1594323,127,2141414966213943947494450,19342813113834066795298816,false,122⟩,
  ⟨707946,1594323,128,8589019337491966212594055,19342813113834066795298816,false,122⟩,
  ⟨1239387,1594323,129,15036623708769988477693660,19342813113834066795298816,false,122⟩,
  ⟨353652,1594323,130,134081763228331813620656,604462909807314587353088,false,112⟩,
  ⟨885093,1594323,131,335569399830770009405019,604462909807314587353088,false,112⟩,
  ⟨1416534,1594323,132,537057036433208205189381,604462909807314587353088,false,112⟩,
  ⟨530799,531441,133,9433326973241150572597,9444732965739290427392,false,99⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1085_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.split (.split (.leaf 6) (.leaf 7) (.leaf 8)) (.leaf 9) (.leaf 10)) (.split (.leaf 11) (.leaf 12) (.split (.leaf 13) (.leaf 14) (.leaf 15)))) (.leaf 16)) (.leaf 17) (.leaf 18)) (.split (.leaf 19) (.split (.split (.split (.leaf 20) (.leaf 21) (.leaf 22)) (.split (.leaf 23) (.split (.leaf 24) (.leaf 25) (.leaf 26)) (.leaf 27)) (.split (.split (.leaf 28) (.leaf 29) (.leaf 30)) (.leaf 31) (.leaf 32))) (.leaf 33) (.leaf 34)) (.split (.split (.leaf 35) (.split (.leaf 36) (.leaf 37) (.leaf 38)) (.split (.leaf 39) (.leaf 40) (.leaf 41))) (.leaf 42) (.split (.leaf 43) (.leaf 44) (.leaf 45)))) (.split (.split (.split (.leaf 46) (.split (.leaf 47) (.leaf 48) (.leaf 49)) (.leaf 50)) (.leaf 51) (.leaf 52)) (.leaf 53) (.split (.leaf 54) (.leaf 55) (.leaf 56)))) (.split (.leaf 57) (.split (.split (.split (.leaf 58) (.split (.leaf 59) (.leaf 60) (.leaf 61)) (.split (.split (.leaf 62) (.leaf 63) (.leaf 64)) (.split (.leaf 65) (.leaf 66) (.leaf 67)) (.leaf 68))) (.split (.split (.leaf 69) (.leaf 70) (.leaf 71)) (.split (.leaf 72) (.leaf 73) (.split (.leaf 74) (.leaf 75) (.leaf 76))) (.leaf 77)) (.leaf 78)) (.leaf 79) (.split (.leaf 80) (.split (.leaf 81) (.split (.leaf 82) (.leaf 83) (.leaf 84)) (.split (.split (.leaf 85) (.leaf 86) (.leaf 87)) (.leaf 88) (.leaf 89))) (.split (.leaf 90) (.split (.split (.leaf 91) (.leaf 92) (.leaf 93)) (.split (.leaf 94) (.leaf 95) (.leaf 96)) (.split (.leaf 97) (.leaf 98) (.leaf 99))) (.leaf 100)))) (.leaf 101)) (.split (.split (.leaf 102) (.split (.leaf 103) (.leaf 104) (.split (.leaf 105) (.leaf 106) (.leaf 107))) (.leaf 108)) (.split (.split (.leaf 109) (.split (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.leaf 113) (.leaf 114)) (.split (.split (.leaf 115) (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.leaf 119)) (.split (.leaf 120) (.leaf 121) (.leaf 122)) (.split (.leaf 123) (.split (.leaf 124) (.leaf 125) (.leaf 126)) (.leaf 127)))) (.split (.split (.leaf 128) (.split (.leaf 129) (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133)) (.leaf 134)) (.leaf 135) (.leaf 136)) (.split (.split (.split (.leaf 137) (.leaf 138) (.split (.leaf 139) (.leaf 140) (.leaf 141))) (.leaf 142) (.leaf 143)) (.split (.leaf 144) (.leaf 145) (.split (.leaf 146) (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.leaf 150))) (.split (.leaf 151) (.leaf 152) (.leaf 153)))) (.leaf 154)))
theorem sector1085_2187 : Span 1085 2187 := section_paid cover1085_2187 paths (by decide +kernel)
private def cover1545_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 155) (.split (.leaf 156) (.leaf 157) (.leaf 158)) (.split (.leaf 159) (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.split (.leaf 163) (.leaf 164) (.leaf 165)))) (.split (.leaf 166) (.leaf 167) (.leaf 168)) (.split (.split (.leaf 169) (.leaf 170) (.leaf 171)) (.split (.split (.leaf 172) (.leaf 173) (.leaf 174)) (.split (.leaf 175) (.split (.leaf 176) (.leaf 177) (.leaf 178)) (.leaf 179)) (.leaf 180)) (.leaf 181))) (.split (.split (.split (.split (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.leaf 185) (.leaf 186)) (.split (.split (.leaf 187) (.leaf 188) (.leaf 189)) (.leaf 190) (.leaf 191)) (.split (.leaf 192) (.leaf 193) (.leaf 194))) (.split (.leaf 195) (.split (.split (.leaf 196) (.leaf 197) (.leaf 198)) (.split (.leaf 199) (.leaf 200) (.leaf 201)) (.split (.leaf 202) (.leaf 203) (.leaf 204))) (.split (.split (.leaf 205) (.leaf 206) (.leaf 207)) (.leaf 208) (.split (.leaf 209) (.leaf 210) (.leaf 211)))) (.split (.split (.leaf 212) (.split (.leaf 213) (.leaf 214) (.leaf 215)) (.split (.leaf 216) (.leaf 217) (.leaf 218))) (.leaf 219) (.split (.leaf 220) (.leaf 221) (.leaf 222)))) (.leaf 223) (.split (.leaf 224) (.split (.leaf 225) (.leaf 226) (.leaf 227)) (.leaf 228))) (.split (.leaf 229) (.leaf 230) (.split (.split (.leaf 231) (.leaf 232) (.leaf 233)) (.leaf 234) (.leaf 235)))) (.leaf 236) (.split (.leaf 237) (.split (.leaf 238) (.leaf 239) (.leaf 240)) (.split (.leaf 241) (.leaf 242) (.split (.leaf 243) (.split (.leaf 244) (.leaf 245) (.split (.leaf 246) (.leaf 247) (.leaf 248))) (.split (.split (.leaf 249) (.leaf 250) (.leaf 251)) (.split (.leaf 252) (.leaf 253) (.leaf 254)) (.leaf 255))))))
theorem sector1545_2187 : Span 1545 2187 := section_paid cover1545_2187 paths (by decide +kernel)
#print axioms sector1085_2187
end CollatzConjecture.Row314Shared32DirectPage0725
