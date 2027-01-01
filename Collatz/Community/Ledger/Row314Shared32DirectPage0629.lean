import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry3
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C2
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C25
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C42
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C69
import Collatz.Community.Ledger.Row314Common34C83
import Collatz.Community.Ledger.Row314Common34C87
import Collatz.Community.Ledger.Row314Common34F12
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F21
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F30
import Collatz.Community.Ledger.Row314Common34F49
import Collatz.Community.Ledger.Row314Exact30ComplementWallet088
import Collatz.Community.Ledger.Row314Exact30PositiveWallet015
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry021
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
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor019
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0629
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(1884531175787314,2533274790395904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet430 k⟩
private def p1 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p2 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p3 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p4 : Price := ⟨(67715090578,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry162 k⟩
private def p5 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p6 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p7 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p8 : Price := ⟨(52523782930,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry300 k⟩
private def p9 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p10 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p11 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p12 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p13 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p14 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p15 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p16 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p17 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def p18 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p19 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p20 : Price := ⟨(569313054514,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet528 k⟩
private def p21 : Price := ⟨(36541304722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 k⟩
private def p22 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p23 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p24 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p25 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p26 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p27 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p28 : Price := ⟨(1006058386,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1188 k⟩
private def p29 : Price := ⟨(859970962,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry337 k⟩
private def p30 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p31 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p32 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p33 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p34 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p35 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p36 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p37 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p38 : Price := ⟨(10979576722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry332 k⟩
private def p39 : Price := ⟨(6634345618,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2210 k⟩
private def p40 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p41 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p42 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p43 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p44 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p45 : Price := ⟨(25319354720050,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet427 k⟩
private def p46 : Price := ⟨(3220664338,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry599 k⟩
private def p47 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p48 : Price := ⟨(19407178026802,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet118 k⟩
private def p49 : Price := ⟨(9472103218,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet317 k⟩
private def p50 : Price := ⟨(48126808882,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet319 k⟩
private def p51 : Price := ⟨(28799456050,57982058496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet318 k⟩
private def p52 : Price := ⟨(950706583858,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet536 k⟩
private def p53 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p54 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p55 : Price := ⟨(10198619794,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2814 k⟩
private def p56 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p57 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p58 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p59 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p60 : Price := ⟨(96999515794,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry731 k⟩
private def p61 : Price := ⟨(39017457298,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry730 k⟩
private def p62 : Price := ⟨(135654221458,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry728 k⟩
private def p63 : Price := ⟨(19690104466,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry729 k⟩
private def p64 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p65 : Price := ⟨(69609106,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry261 k⟩
private def p66 : Price := ⟨(296101522,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry287 k⟩
private def p67 : Price := ⟨(23263774354,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2220 k⟩
private def p68 : Price := ⟨(37759288978,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry501 k⟩
private def p69 : Price := ⟨(1454613778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry147 k⟩
private def p70 : Price := ⟨(1232438464306,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet697 k⟩
private def p71 : Price := ⟨(8005794347314,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1595 k⟩
private def p72 : Price := ⟨(1850913754930,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet298 k⟩
private def p73 : Price := ⟨(4034922130,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry359 k⟩
private def p74 : Price := ⟨(411043474,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry39 k⟩
private def p75 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p76 : Price := ⟨(231360353074,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet429 k⟩
private def p77 : Price := ⟨(3422166418,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry450 k⟩
private def p78 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p79 : Price := ⟨(81634953682,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry215 k⟩
private def p80 : Price := ⟨(16466143762,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry810 k⟩
private def p81 : Price := ⟨(1016603460658,2087354105856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet166 k⟩
private def p82 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p83 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p84 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p85 : Price := ⟨(5371929337061170,7599824371187712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray370 k⟩
private def p86 : Price := ⟨(22077038386,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet426 k⟩
private def p87 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def p88 : Price := ⟨(56405215378,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry76 k⟩
private def p89 : Price := ⟨(2966564583730,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet989 k⟩
private def p90 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p91 : Price := ⟨(32997606706,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet262 k⟩
private def p92 : Price := ⟨(172369332370,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry726 k⟩
private def p93 : Price := ⟨(259342420114,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry725 k⟩
private def p94 : Price := ⟨(249260338,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet390 k⟩
private def p95 : Price := ⟨(80683943986,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet134 k⟩
private def p96 : Price := ⟨(4845318706,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet221 k⟩
private def p97 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p98 : Price := ⟨(7563227698,24461180928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet220 k⟩
private def p99 : Price := ⟨(6985313074,10871635968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet388 k⟩
private def p100 : Price := ⟨(5130107794,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1793 k⟩
private def p101 : Price := ⟨(3836440594,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry833 k⟩
private def p102 : Price := ⟨(169389868690,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry496 k⟩
private def p103 : Price := ⟨(42931149202,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry462 k⟩
private def p104 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p105 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p106 : Price := ⟨(151749336466,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry654 k⟩
private def p107 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p108 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p109 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p110 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p111 : Price := ⟨(97911460882,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1796 k⟩
private def p112 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p113 : Price := ⟨(63008146,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry220 k⟩
private def p114 : Price := ⟨(46440315233074,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2121 k⟩
private def p115 : Price := ⟨(30550749202,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1662 k⟩
private def p116 : Price := ⟨(229272838225714,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet814 k⟩
private def p117 : Price := ⟨(900625065778,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet172 k⟩
private def p118 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p119 : Price := ⟨(114420862738,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry3.carry459 k⟩
private def p120 : Price := ⟨(4949196051250,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet325 k⟩
private def p121 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p122 : Price := ⟨(5190558994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry856 k⟩
private def p123 : Price := ⟨(124912504594,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1084 k⟩
private def p124 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p125 : Price := ⟨(183695067442,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet163 k⟩
private def p126 : Price := ⟨(366178784050,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet462 k⟩
private def p127 : Price := ⟨(56941138738,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet461 k⟩
private def p128 : Price := ⟨(211559961394,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet463 k⟩
private def p129 : Price := ⟨(7495268050,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1367 k⟩
private def p130 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p131 : Price := ⟨(41621638546,73383542784),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry183 k⟩
private def p132 : Price := ⟨(66082819474,73383542784),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2658 k⟩
private def p133 : Price := ⟨(1511507602,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry154 k⟩
private def p134 : Price := ⟨(5135386258,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry465 k⟩
private def p135 : Price := ⟨(3927426706,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry111 k⟩
private def p136 : Price := ⟨(2115487378,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry482 k⟩
private def p137 : Price := ⟨(303548050,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry384 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137]
private def entries : Array Entry := #[
  ⟨2024,177147,0,13490241175024842156,1180591620717411303424,false,118⟩,
  ⟨61073,531441,1,8891504643586172371989332,77371252455336267181195264,false,113⟩,
  ⟨238220,1594323,2,722540044347880446508075,4835703278458516698824704,false,109⟩,
  ⟨769661,1594323,3,37351058194678176204529418,77371252455336267181195264,false,118⟩,
  ⟨1301102,1594323,4,30830798671772590461390,37778931862957161709568,true,109⟩,
  ⟨415367,531441,5,236220076616446681612464,302231454903657293676544,false,104⟩,
  ⟨120122,531441,6,273254851124326073835320,1208925819614629174706176,false,105⟩,
  ⟨297269,531441,7,169057531082300616351012,302231454903657293676544,false,110⟩,
  ⟨474416,1594323,8,22483445781959976186932,75557863725914323419136,false,109⟩,
  ⟨1005857,4782969,9,127118400952706001759936,604462909807314587353088,false,114⟩,
  ⟨2600180,43046721,10,18694032358692647682520314,309485009821345068724781056,false,117⟩,
  ⟨16949087,43046721,11,7798764947145024251143302378,19807040628566084398385987584,false,133⟩,
  ⟨31297994,129140163,1,307223718897786006412912682836,1267650600228229401496703205376,false,127⟩,
  ⟨74344715,129140163,12,178167460686978142963496247,309485009821345068724781056,false,123⟩,
  ⟨117391436,129140163,13,2304648238099877881488096997687,2535301200456458802993406410752,false,133⟩,
  ⟨7383149,43046721,14,6794400726038455436337278209,39614081257132168796771975168,true,130⟩,
  ⟨21732056,43046721,14,156242925612623789337978561,309485009821345068724781056,true,123⟩,
  ⟨36080963,129140163,15,86468198517690715193190749,309485009821345068724781056,false,122⟩,
  ⟨79127684,129140163,3,189629868458139071434784434,309485009821345068724781056,false,120⟩,
  ⟨122174405,129140163,15,37477316915019190742576403997,39614081257132168796771975168,false,129⟩,
  ⟨12166118,43046721,11,699747831885265748081994302,2475880078570760549798248448,false,130⟩,
  ⟨26515025,129140163,10,16267106041694427712157289211,79228162514264337593543950336,false,125⟩,
  ⟨69561746,129140163,1,10925182347890996968961349807138,20282409603651670423947251286016,false,131⟩,
  ⟨112608467,129140163,10,1105374096819263777725651897203,1267650600228229401496703205376,false,129⟩,
  ⟨40863932,43046721,10,37605352814919031167159925562,39614081257132168796771975168,false,124⟩,
  ⟨4194503,14348907,12,88348945692930398888111,302231454903657293676544,false,113⟩,
  ⟨8977472,43046721,16,63030921331383165593430,302231454903657293676544,false,113⟩,
  ⟨23326379,43046721,17,163774739632602263485612,302231454903657293676544,false,111⟩,
  ⟨37675286,43046721,18,138683905702007333914040583276,158456325028528675187087900672,false,124⟩,
  ⟨13760441,14348907,19,303915684116948419527283463808,316912650057057350374175801344,false,133⟩,
  ⟨1537298,1594323,20,9106919366571190641627,9444732965739290427392,false,109⟩,
  ⟨21707,177147,1,592556392126070275565714,4835703278458516698824704,false,109⟩,
  ⟨80756,177147,21,2152790512642163908047,4722366482869645213696,true,105⟩,
  ⟨139805,177147,22,954089644441270352028864,1208925819614629174706176,false,98⟩,
  ⟨41390,1594323,23,128552590950313392089013430,4951760157141521099596496896,true,117⟩,
  ⟨572831,4782969,1,303639775572904463693570456178,2535301200456458802993406410752,false,128⟩,
  ⟨2167154,4782969,24,8764192014503916916082044,19342813113834066795298816,true,116⟩,
  ⟨3761477,4782969,25,30423592771563878362363299,38685626227668133590597632,true,110⟩,
  ⟨1104272,4782969,1,18291872154904857556373370194,79228162514264337593543950336,false,123⟩,
  ⟨2698595,4782969,26,21826786943193182008897127,38685626227668133590597632,true,118⟩,
  ⟨4292918,4782969,27,17360997842874613269548183,19342813113834066795298816,true,117⟩,
  ⟨218537,531441,28,485478518461731404336,1180591620717411303424,false,100⟩,
  ⟨395684,531441,29,3516036234803474021909,4722366482869645213696,false,91⟩,
  ⟨100439,531441,18,58490834116666546430553207,309485009821345068724781056,false,115⟩,
  ⟨277586,1594323,23,1683880250594946902834877,9671406556917033397649408,false,108⟩,
  ⟨809027,1594323,30,5025466814703573028233903827,9903520314283042199192993792,false,119⟩,
  ⟨1340468,4782969,31,338811859244707048663936,1208925819614629174706176,false,109⟩,
  ⟨2934791,4782969,32,741787132449583440232661,1208925819614629174706176,false,109⟩,
  ⟨4529114,4782969,30,35773825176701869743793,37778931862957161709568,false,101⟩,
  ⟨454733,1594323,33,5516961958282567894036290,19342813113834066795298816,false,115⟩,
  ⟨986174,1594323,34,6125857960735022161477569945,9903520314283042199192993792,false,127⟩,
  ⟨1517615,4782969,31,383586889600804425504902,1208925819614629174706176,false,109⟩,
  ⟨3111938,4782969,35,786562162805680817073626,1208925819614629174706176,true,106⟩,
  ⟨4706261,4782969,36,1189537436010557208642353,1208925819614629174706176,false,109⟩,
  ⟨159488,531441,14,46439028715074665922209611,154742504910672534362390528,true,122⟩,
  ⟨336635,1594323,10,8168321973774903670250445,38685626227668133590597632,false,114⟩,
  ⟨868076,43046721,31,780130767271516600016653,38685626227668133590597632,false,114⟩,
  ⟨15216983,43046721,36,13675339509827561130215864,38685626227668133590597632,false,114⟩,
  ⟨29565890,43046721,37,830329632886987676887971,1208925819614629174706176,true,110⟩,
  ⟨5651045,14348907,38,476112532636581072820286,1208925819614629174706176,false,107⟩,
  ⟨10434014,14348907,39,879087805841457464389012,1208925819614629174706176,false,111⟩,
  ⟨2462399,4782969,40,637324340735990205771171651,1237940039285380274899124224,false,124⟩,
  ⟨4056722,4782969,41,131246377562222953842193350,154742504910672534362390528,true,119⟩,
  ⟨1399517,4782969,42,2829894954907249394220746,9671406556917033397649408,false,115⟩,
  ⟨2993840,4782969,43,48429577124370084214164393,77371252455336267181195264,false,120⟩,
  ⟨4588163,4782969,44,2319374831546317914830070,2417851639229258349412352,false,113⟩,
  ⟨513782,531441,1,74800349327761511081899412,77371252455336267181195264,false,113⟩,
  ⟨8585,19683,14,34557220347832260158113738627,79228162514264337593543950336,true,131⟩,
  ⟨15146,19683,1,930276609078781728454036,1208925819614629174706176,false,107⟩,
  ⟨4211,59049,14,86217051245773691946497,1208925819614629174706176,true,115⟩,
  ⟨23894,177147,14,5095753379694271703283,37778931862957161709568,true,110⟩,
  ⟨82943,531441,45,92128805559097181978,590295810358705651712,false,113⟩,
  ⟨260090,1594323,46,98609177831651236709998,604462909807314587353088,false,108⟩,
  ⟨791531,1594323,47,18756050902130589530897,37778931862957161709568,false,109⟩,
  ⟨1322972,1594323,2,2006337804146110513114847,2417851639229258349412352,false,108⟩,
  ⟨437237,531441,48,971318691596468566238,1180591620717411303424,true,111⟩,
  ⟨141992,531441,49,646009769706646318428357,2417851639229258349412352,false,112⟩,
  ⟨319139,531441,50,1451960316116399101565807,2417851639229258349412352,false,112⟩,
  ⟨496286,531441,51,2257910862526151884703258,2417851639229258349412352,false,112⟩,
  ⟨43577,531441,52,396518932291345100037329,4835703278458516698824704,true,120⟩,
  ⟨220724,4782969,53,28564195912687653920880222,618970019642690137449562112,false,116⟩,
  ⟨1815047,4782969,1,1879100286348674931232577306,4951760157141521099596496896,false,119⟩,
  ⟨3409370,4782969,14,6893919932413766857613359,9671406556917033397649408,true,118⟩,
  ⟨752165,4782969,54,190114536210260204587136,1208925819614629174706176,false,117⟩,
  ⟨2346488,4782969,10,19434366874915195982835293629,39614081257132168796771975168,false,124⟩,
  ⟨3940811,14348907,6,20751355887916937244262,75557863725914323419136,false,101⟩,
  ⟨8723780,14348907,1,12042190314070792396421876716,19807040628566084398385987584,false,121⟩,
  ⟨13506749,14348907,55,1111301016226976346724,1180591620717411303424,true,102⟩,
  ⟨1283606,4782969,56,83056544583309397788171518,309485009821345068724781056,false,120⟩,
  ⟨2877929,4782969,57,186218214523757754029765296,309485009821345068724781056,false,115⟩,
  ⟨4472252,4782969,3,36172485558025763783919707,38685626227668133590597632,false,117⟩,
  ⟨397871,531441,3,7240642235860712465174252,9671406556917033397649408,false,115⟩,
  ⟨102626,177147,14,1400728944846770433193229,2417851639229258349412352,true,116⟩,
  ⟨161675,4782969,10,20922590731913701606692850,618970019642690137449562112,false,118⟩,
  ⟨1755998,4782969,58,113622965306405207044940105,309485009821345068724781056,false,120⟩,
  ⟨3350321,4782969,59,26462968169781929112125,37778931862957161709568,false,110⟩,
  ⟨693116,1594323,60,256625282360685174277,590295810358705651712,false,100⟩,
  ⟨1224557,1594323,61,453390552480253724848,590295810358705651712,false,100⟩,
  ⟨338822,1594323,62,125448435614306140563,590295810358705651712,false,100⟩,
  ⟨870263,1594323,44,2639574677371901469773385,4835703278458516698824704,false,114⟩,
  ⟨1401704,1594323,63,518978975853443241705,590295810358705651712,false,100⟩,
  ⟨515969,531441,64,293432615404793329798149,302231454903657293676544,false,107⟩,
  ⟨10772,177147,65,71791061951193301585,1180591620717411303424,false,93⟩,
  ⟨69821,177147,66,465321602190330402726,1180591620717411303424,false,93⟩,
  ⟨128870,531441,67,9161089519247653374589,37778931862957161709568,false,104⟩,
  ⟨306017,531441,3,87016267227600162444448,151115727451828646838272,false,109⟩,
  ⟨483164,531441,68,34347044094552427847634,37778931862957161709568,false,104⟩,
  ⟨30455,59049,69,76112965761589625737,147573952589676412928,false,98⟩,
  ⟨50138,59049,3,128311586090477325700851,151115727451828646838272,false,109⟩,
  ⟨17333,59049,56,22711502936470908991510983,77371252455336267181195264,false,118⟩,
  ⟨37016,531441,70,657849398079196479653,9444732965739290427392,false,109⟩,
  ⟨214163,531441,71,3897439969272108327715197,9671406556917033397649408,true,123⟩,
  ⟨391310,531441,72,6954338041905390097914,9444732965739290427392,false,109⟩,
  ⟨96065,1594323,73,145686542681619519945719,2417851639229258349412352,false,107⟩,
  ⟨627506,1594323,14,487238189614782619178584447,1237940039285380274899124224,true,125⟩,
  ⟨1158947,1594323,74,1757587635501125086220621,2417851639229258349412352,false,107⟩,
  ⟨273212,531441,75,19422033975853302233976,37778931862957161709568,true,101⟩,
  ⟨450359,531441,76,128060045054022757882004,151115727451828646838272,true,114⟩,
  ⟨155114,177147,59,2117129430544328462648741,2417851639229258349412352,false,116⟩,
  ⟨56699,177147,77,23616898189129857098,73786976294838206464,true,85⟩,
  ⟨115748,177147,78,49369658320973748142415,75557863725914323419136,false,102⟩,
  ⟨174797,531441,79,388310483834783971955,1180591620717411303424,false,104⟩,
  ⟨351944,531441,80,97730128009240134137,147573952589676412928,false,101⟩,
  ⟨529091,531441,81,75223780116035723151244,75557863725914323419136,false,109⟩,
  ⟨6398,1594323,1,1241998995928851615170398,309485009821345068724781056,false,115⟩,
  ⟨537839,1594323,25,417614675745508831427054563,1237940039285380274899124224,true,115⟩,
  ⟨1069280,4782969,75,2214030281352806017049144796,9903520314283042199192993792,false,119⟩,
  ⟨2663603,4782969,64,1346485283068152689643590,2417851639229258349412352,false,110⟩,
  ⟨4257926,4782969,1,35265508630166003266044579082,39614081257132168796771975168,false,122⟩,
  ⟨183545,1594323,82,278353299292278414289335,2417851639229258349412352,false,115⟩,
  ⟨714986,4782969,44,740218091999253297443352473,4951760157141521099596496896,false,124⟩,
  ⟨2309309,4782969,1,74712650345200843665900447,154742504910672534362390528,false,114⟩,
  ⟨3903632,4782969,83,7893342832214063861668636,9671406556917033397649408,false,110⟩,
  ⟨1246427,1594323,75,30244070273788543689027784,38685626227668133590597632,false,111⟩,
  ⟨360692,1594323,84,34187717589303917208446,151115727451828646838272,false,103⟩,
  ⟨892133,1594323,53,21647264445417847335561643,38685626227668133590597632,false,112⟩,
  ⟨1423574,4782969,32,11514157729324630621920284,38685626227668133590597632,false,114⟩,
  ⟨3017897,4782969,31,24409366471880675152119495,38685626227668133590597632,false,114⟩,
  ⟨4612220,4782969,36,37304575214436719682318706,38685626227668133590597632,false,114⟩,
  ⟨65447,177147,7,223319650202750040582279,604462909807314587353088,false,111⟩,
  ⟨124496,177147,85,212403643402594118183316,302231454903657293676544,false,126⟩,
  ⟨26081,1594323,86,38626110735441801241,2361183241434822606848,false,106⟩,
  ⟨557522,4782969,87,140917280633807531268046,1208925819614629174706176,false,107⟩,
  ⟨2151845,4782969,35,278472987565406168492427449,618970019642690137449562112,false,115⟩,
  ⟨3746168,4782969,25,60599540930787860121951258,77371252455336267181195264,true,111⟩,
  ⟨1088963,1594323,88,25803972347071843292901,37778931862957161709568,true,105⟩,
  ⟨203228,1594323,89,150489902114099934334,1180591620717411303424,false,110⟩,
  ⟨734669,4782969,90,11884307903353914118976462,77371252455336267181195264,false,113⟩,
  ⟨2328992,4782969,23,9418681347116500794843830,19342813113834066795298816,true,109⟩,
  ⟨3923315,4782969,47,61977678587478605702903,75557863725914323419136,false,110⟩,
  ⟨1266110,1594323,91,7680417649396728927166201,9671406556917033397649408,false,115⟩,
  ⟨380375,1594323,92,9013335963535326977537,37778931862957161709568,true,105⟩,
  ⟨911816,1594323,1,44249729538432438710396564,77371252455336267181195264,false,113⟩,
  ⟨1443257,1594323,93,34199290538840101450582,37778931862957161709568,true,105⟩,
  ⟨85130,177147,94,567348038548625206726,1180591620717411303424,true,101⟩,
  ⟨144179,177147,18,122992458084833575407024,151115727451828646838272,false,104⟩,
  ⟨45764,59049,10,14991082048185981630798690,19342813113834066795298816,false,113⟩,
  ⟨12959,19683,10,99493939751311199741373,151115727451828646838272,false,106⟩,
  ⟨19520,59049,95,390275648182085283040,1180591620717411303424,false,105⟩,
  ⟨39203,59049,96,783806188421222384181,1180591620717411303424,true,95⟩,
  ⟨58886,177147,97,100466067512350676080892,302231454903657293676544,false,98⟩,
  ⟨117935,177147,98,785976116459256929582,1180591620717411303424,true,95⟩,
  ⟨176984,177147,99,1179506656698394030723,1180591620717411303424,true,97⟩,
  ⟨500,19683,100,937570053248347062,36893488147419103232,false,98⟩,
  ⟨7061,59049,101,2258841503696449104679,18889465931478580854784,false,103⟩,
  ⟨26744,59049,102,66838516777520646272,147573952589676412928,false,98⟩,
  ⟨46427,59049,24,3802065610585302103347706,4835703278458516698824704,false,114⟩,
  ⟨13622,59049,103,2127769068182867990,9223372036854775808,false,97⟩,
  ⟨33305,531441,104,2367591043436601613858,37778931862957161709568,false,100⟩,
  ⟨210452,531441,97,957476373189695286424368,2417851639229258349412352,false,101⟩,
  ⟨387599,531441,105,27553545618741376086903,37778931862957161709568,false,100⟩,
  ⟨92354,177147,64,19695750417962192078096,37778931862957161709568,false,104⟩,
  ⟨151403,177147,106,7882990162503559402,9223372036854775808,false,97⟩,
  ⟨52988,177147,107,180806915619102942726645,604462909807314587353088,true,107⟩,
  ⟨112037,177147,108,382294552221541138511007,604462909807314587353088,true,107⟩,
  ⟨171086,1594323,1,531371521205115411838623407,4951760157141521099596496896,false,119⟩,
  ⟨702527,4782969,31,90914926677178712987672043,618970019642690137449562112,false,118⟩,
  ⟨2296850,4782969,2,2322173957484964261491051,4835703278458516698824704,false,109⟩,
  ⟨3891173,4782969,32,503561606438972137954046784,618970019642690137449562112,false,118⟩,
  ⟨1233968,4782969,23,41861611075441599136504515614477,162259276829213363391578010288128,true,132⟩,
  ⟨2828291,4782969,10,178717145109883298973917,302231454903657293676544,false,107⟩,
  ⟨4422614,4782969,109,35771003316621106798860981,38685626227668133590597632,false,119⟩,
  ⟨348233,4782969,1,180261182370139996410077082,2475880078570760549798248448,false,118⟩,
  ⟨1942556,4782969,19,62847158868357927896426660,154742504910672534362390528,false,122⟩,
  ⟨3536879,4782969,1,28606998459645526504305579,38685626227668133590597632,false,112⟩,
  ⟨879674,4782969,1,7114983888718785620640490,38685626227668133590597632,false,112⟩,
  ⟨2473997,4782969,1,40980874508850852148919788916,79228162514264337593543950336,false,123⟩,
  ⟨4068320,4782969,59,32905401373830874681038895,38685626227668133590597632,false,120⟩,
  ⟨1411115,1594323,110,34240160408712401392120784,38685626227668133590597632,true,115⟩,
  ⟨525380,4782969,1,4249381945928553502818479,38685626227668133590597632,false,112⟩,
  ⟨2119703,4782969,44,17144590688484598033017689,38685626227668133590597632,false,117⟩,
  ⟨3714026,4782969,24,240318395448325140505735219,309485009821345068724781056,false,120⟩,
  ⟨1056821,4782969,84,17095569720227803359103106,77371252455336267181195264,false,112⟩,
  ⟨2651144,4782969,14,2744703181141753114848059287,4951760157141521099596496896,true,127⟩,
  ⟨4245467,4782969,9,137352809380903962959798797,154742504910672534362390528,false,122⟩,
  ⟨1588262,1594323,83,19731744421323647779253173960,19807040628566084398385987584,false,121⟩,
  ⟨2687,6561,23,967074530701956838198,2361183241434822606848,true,96⟩,
  ⟨4874,177147,111,4060499099954238519,147573952589676412928,false,101⟩,
  ⟨63923,177147,59,3489911054653612108172555,9671406556917033397649408,false,118⟩,
  ⟨122972,177147,34,13112721172446529767031,18889465931478580854784,false,108⟩,
  ⟨24557,59049,112,7855720298208621209800,18889465931478580854784,true,101⟩,
  ⟨44240,177147,25,19322482608858200511913754,77371252455336267181195264,true,111⟩,
  ⟨103289,531441,113,29370377665345240606974,151115727451828646838272,true,94⟩,
  ⟨280436,531441,114,318969147263819158212260,604462909807314587353088,false,122⟩,
  ⟨457583,531441,115,63532322249298993407,73786976294838206464,false,98⟩,
  ⟨162338,177147,5,8655190134165329422938,9444732965739290427392,false,99⟩,
  ⟨11435,1594323,14,284130013576933826719299919,39614081257132168796771975168,true,130⟩,
  ⟨542876,4782969,109,8992549177302882283762194509,79228162514264337593543950336,false,130⟩,
  ⟨2137199,4782969,90,1106310521314301921300321998,2475880078570760549798248448,false,118⟩,
  ⟨3731522,4782969,19,965801940418944385616536212,1237940039285380274899124224,false,125⟩,
  ⟨1074317,4782969,19,556114948298577354678471060,2475880078570760549798248448,false,126⟩,
  ⟨2668640,4782969,14,172676038477770525576404351,309485009821345068724781056,true,123⟩,
  ⟨4262963,4782969,116,2104474704118491224807,2361183241434822606848,false,116⟩,
  ⟨188582,1594323,117,285992101910567038555547,2417851639229258349412352,false,121⟩,
  ⟨720023,1594323,118,8735541186562558573544016,19342813113834066795298816,true,114⟩,
  ⟨1251464,4782969,14,1295628420935729564897591167,4951760157141521099596496896,true,127⟩,
  ⟨2845787,4782969,1,184138446248931454047690772,309485009821345068724781056,false,115⟩,
  ⟨4440110,4782969,1,1176781275911699702944918673776,1267650600228229401496703205376,false,127⟩,
  ⟨365729,531441,119,3173688606532008931,4611686018427387904,true,96⟩,
  ⟨70484,531441,120,40084492682316574196876,302231454903657293676544,true,117⟩,
  ⟨247631,531441,121,4506505951473141506849911,9671406556917033397649408,false,116⟩,
  ⟨424778,1594323,35,161048086189836513320825,604462909807314587353088,false,105⟩,
  ⟨956219,1594323,122,354038791789330770610,590295810358705651712,false,99⟩,
  ⟨1487660,4782969,14,1540159786720496038951739151,4951760157141521099596496896,true,127⟩,
  ⟨3081983,4782969,25,24927707076309919834509667,38685626227668133590597632,true,110⟩,
  ⟨4676306,4782969,1,77461331597037495018923743764,79228162514264337593543950336,false,123⟩,
  ⟨129533,177147,47,27624662043521102560351,37778931862957161709568,false,109⟩,
  ⟨31118,177147,123,3318183282050228583073,18889465931478580854784,true,108⟩,
  ⟨90167,177147,25,2461356013024364083541755,4835703278458516698824704,true,107⟩,
  ⟨149216,1594323,1,926892283640916115869386866,9903520314283042199192993792,false,120⟩,
  ⟨680657,4782969,124,88084702536151323241674938,618970019642690137449562112,false,115⟩,
  ⟨2274980,4782969,2,147204021208524017862431163,309485009821345068724781056,false,115⟩,
  ⟨3869303,4782969,10,500731382297944748208049762,618970019642690137449562112,false,118⟩,
  ⟨1212098,1594323,125,229774144281909512796978,302231454903657293676544,false,113⟩,
  ⟨326363,531441,82,2900052208431766389531,4722366482869645213696,false,106⟩,
  ⟨503510,531441,118,73304872868058149586485677,77371252455336267181195264,true,116⟩,
  ⟨50801,177147,41,10834025659984586244988,37778931862957161709568,true,107⟩,
  ⟨109850,531441,126,15618001965091315654340,75557863725914323419136,false,110⟩,
  ⟨286997,531441,127,40803956540396090127386,75557863725914323419136,false,110⟩,
  ⟨464144,531441,128,65989911115700864600431,75557863725914323419136,false,110⟩,
  ⟨168899,177147,129,4396970243565595790,4611686018427387904,false,92⟩,
  ⟨17996,1594323,130,218335412158257556684032,19342813113834066795298816,false,115⟩,
  ⟨549437,4782969,1,2221979927812093273927826,19342813113834066795298816,false,111⟩,
  ⟨2143760,4782969,23,142042469156292452991426371766,316912650057057350374175801344,true,123⟩,
  ⟨3738083,4782969,1,120937509362945102433016658,154742504910672534362390528,false,114⟩,
  ⟨1080878,1594323,1,104908353237714416695065566,154742504910672534362390528,false,114⟩,
  ⟨195143,531441,131,1693394329012106641,4611686018427387904,false,87⟩,
  ⟨372290,531441,132,3230623001821235942,4611686018427387904,false,87⟩,
  ⟨77045,177147,133,16045805131344490576,36893488147419103232,false,91⟩,
  ⟨136094,177147,134,28343634513817524986,36893488147419103232,false,91⟩,
  ⟨37679,59049,3,24106758788185500577282,37778931862957161709568,false,107⟩,
  ⟨57362,177147,135,11946528670520145772,36893488147419103232,false,91⟩,
  ⟨116411,531441,136,8081452684331060061,36893488147419103232,false,91⟩,
  ⟨293558,531441,44,2671153259060146270607001,4835703278458516698824704,false,114⟩,
  ⟨470705,531441,121,4182670265507472496954,4722366482869645213696,false,105⟩,
  ⟨175460,177147,137,36542187435466214594,36893488147419103232,false,91⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover2024_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.split (.leaf 1) (.split (.leaf 2) (.leaf 3) (.leaf 4)) (.leaf 5)) (.split (.leaf 6) (.leaf 7) (.split (.leaf 8) (.split (.leaf 9) (.split (.split (.leaf 10) (.leaf 11) (.split (.leaf 12) (.leaf 13) (.leaf 14))) (.split (.leaf 15) (.leaf 16) (.split (.leaf 17) (.leaf 18) (.leaf 19))) (.split (.leaf 20) (.split (.leaf 21) (.leaf 22) (.leaf 23)) (.leaf 24))) (.split (.leaf 25) (.split (.leaf 26) (.leaf 27) (.leaf 28)) (.leaf 29))) (.leaf 30)))) (.split (.leaf 31) (.leaf 32) (.leaf 33)) (.split (.split (.split (.leaf 34) (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.split (.leaf 38) (.leaf 39) (.leaf 40))) (.leaf 41) (.leaf 42)) (.split (.leaf 43) (.split (.leaf 44) (.leaf 45) (.split (.leaf 46) (.leaf 47) (.leaf 48))) (.split (.leaf 49) (.leaf 50) (.split (.leaf 51) (.leaf 52) (.leaf 53)))) (.split (.leaf 54) (.split (.leaf 55) (.split (.split (.split (.leaf 56) (.leaf 57) (.leaf 58)) (.leaf 59) (.leaf 60)) (.leaf 61) (.leaf 62)) (.split (.leaf 63) (.leaf 64) (.leaf 65))) (.leaf 66)))) (.leaf 67) (.leaf 68)) (.split (.split (.leaf 69) (.split (.leaf 70) (.split (.leaf 71) (.split (.leaf 72) (.leaf 73) (.leaf 74)) (.leaf 75)) (.split (.leaf 76) (.leaf 77) (.leaf 78))) (.split (.split (.leaf 79) (.split (.split (.leaf 80) (.leaf 81) (.leaf 82)) (.split (.leaf 83) (.leaf 84) (.split (.leaf 85) (.leaf 86) (.leaf 87))) (.split (.leaf 88) (.leaf 89) (.leaf 90))) (.leaf 91)) (.leaf 92) (.split (.split (.split (.leaf 93) (.leaf 94) (.leaf 95)) (.leaf 96) (.leaf 97)) (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.leaf 101)))) (.split (.split (.leaf 102) (.leaf 103) (.split (.leaf 104) (.leaf 105) (.leaf 106))) (.leaf 107) (.leaf 108)) (.split (.leaf 109) (.split (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.split (.split (.leaf 113) (.leaf 114) (.leaf 115)) (.leaf 116) (.leaf 117)) (.leaf 118)) (.split (.leaf 119) (.leaf 120) (.split (.leaf 121) (.leaf 122) (.leaf 123))))) (.split (.split (.split (.split (.split (.leaf 124) (.leaf 125) (.split (.leaf 126) (.leaf 127) (.leaf 128))) (.split (.leaf 129) (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133)) (.split (.leaf 134) (.leaf 135) (.split (.leaf 136) (.leaf 137) (.leaf 138)))) (.leaf 139) (.leaf 140)) (.split (.split (.split (.leaf 141) (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.leaf 145)) (.split (.leaf 146) (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.leaf 150)) (.split (.leaf 151) (.leaf 152) (.leaf 153))) (.leaf 154) (.leaf 155)) (.leaf 156)) (.leaf 157) (.split (.leaf 158) (.leaf 159) (.split (.leaf 160) (.leaf 161) (.leaf 162)))))
theorem sector2024_2187 : Span 2024 2187 := section_paid cover2024_2187 paths (by decide +kernel)
private def cover500_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 163) (.split (.leaf 164) (.leaf 165) (.leaf 166)) (.split (.leaf 167) (.split (.split (.leaf 168) (.leaf 169) (.leaf 170)) (.leaf 171) (.leaf 172)) (.split (.leaf 173) (.leaf 174) (.split (.split (.leaf 175) (.split (.leaf 176) (.leaf 177) (.leaf 178)) (.split (.leaf 179) (.leaf 180) (.leaf 181))) (.split (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.split (.leaf 185) (.leaf 186) (.leaf 187)) (.leaf 188)) (.split (.split (.leaf 189) (.leaf 190) (.leaf 191)) (.split (.leaf 192) (.leaf 193) (.leaf 194)) (.leaf 195)))))) (.leaf 196) (.split (.split (.split (.leaf 197) (.leaf 198) (.leaf 199)) (.leaf 200) (.split (.leaf 201) (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.leaf 205))) (.split (.split (.split (.split (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.split (.leaf 210) (.leaf 211) (.leaf 212))) (.split (.leaf 213) (.leaf 214) (.split (.leaf 215) (.leaf 216) (.leaf 217))) (.leaf 218)) (.split (.leaf 219) (.leaf 220) (.split (.leaf 221) (.leaf 222) (.split (.leaf 223) (.leaf 224) (.leaf 225)))) (.leaf 226)) (.split (.leaf 227) (.leaf 228) (.split (.split (.leaf 229) (.split (.leaf 230) (.leaf 231) (.leaf 232)) (.leaf 233)) (.leaf 234) (.leaf 235))) (.split (.leaf 236) (.split (.leaf 237) (.leaf 238) (.leaf 239)) (.leaf 240))) (.split (.split (.split (.split (.leaf 241) (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245)) (.leaf 246) (.leaf 247)) (.leaf 248) (.leaf 249)) (.leaf 250) (.split (.leaf 251) (.split (.leaf 252) (.leaf 253) (.leaf 254)) (.leaf 255)))))
theorem sector500_2187 : Span 500 2187 := section_paid cover500_2187 paths (by decide +kernel)
#print axioms sector2024_2187
end CollatzConjecture.Row314Shared32DirectPage0629
