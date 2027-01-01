import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry0
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C35
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C57
import Collatz.Community.Ledger.Row314Common34C60
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C69
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C89
import Collatz.Community.Ledger.Row314Common34C92
import Collatz.Community.Ledger.Row314Common34F23
import Collatz.Community.Ledger.Row314Common34F48
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet025
import Collatz.Community.Ledger.Row314Exact30ComplementWallet039
import Collatz.Community.Ledger.Row314Exact30ComplementWallet182
import Collatz.Community.Ledger.Row314Exact62Wallet05
import Collatz.Community.Ledger.Row314Exact62Wallet12
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry021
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
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor023
import Collatz.Community.Ledger.Row314Shared54Floor024

namespace CollatzConjecture.Row314Shared32DirectPage0424
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p1 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p2 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p3 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p4 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p5 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p6 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p7 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p8 : Price := ⟨(22787216146,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1227 k⟩
private def p9 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p10 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p11 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p12 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p13 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p14 : Price := ⟨(149797389970,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2872 k⟩
private def p15 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p16 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p17 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p18 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p19 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p20 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p21 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p22 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p23 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p24 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p25 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p26 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p27 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p28 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p29 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p30 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p31 : Price := ⟨(117847833490,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1277 k⟩
private def p32 : Price := ⟨(4057777810,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry218 k⟩
private def p33 : Price := ⟨(46719914770,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2972 k⟩
private def p34 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p35 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p36 : Price := ⟨(938567314,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry201 k⟩
private def p37 : Price := ⟨(485582482,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry99 k⟩
private def p38 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p39 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p40 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p41 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p42 : Price := ⟨(4218914098,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet749 k⟩
private def p43 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p44 : Price := ⟨(18108213778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry313 k⟩
private def p45 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p46 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p47 : Price := ⟨(6222652210,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet434 k⟩
private def p48 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p49 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p50 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p51 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p52 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p53 : Price := ⟨(15525455122,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1947 k⟩
private def p54 : Price := ⟨(95979228562,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2857 k⟩
private def p55 : Price := ⟨(57324522898,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2858 k⟩
private def p56 : Price := ⟨(4818878002,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet106 k⟩
private def p57 : Price := ⟨(7516564411186,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet290 k⟩
private def p58 : Price := ⟨(195543486226,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1416 k⟩
private def p59 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p60 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p61 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p62 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p63 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p64 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p65 : Price := ⟨(10885449106,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry423 k⟩
private def p66 : Price := ⟨(43861246930,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry85 k⟩
private def p67 : Price := ⟨(755614798642,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet517 k⟩
private def p68 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p69 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p70 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p71 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p72 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p73 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p74 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p75 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p76 : Price := ⟨(135013846834,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet98 k⟩
private def p77 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p78 : Price := ⟨(11669414194,27518828544),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet195 k⟩
private def p79 : Price := ⟨(13844877202,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry502 k⟩
private def p80 : Price := ⟨(77499623314,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1849 k⟩
private def p81 : Price := ⟨(1016603460658,2087354105856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet166 k⟩
private def p82 : Price := ⟨(30448236178,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry0.carry58 k⟩
private def p83 : Price := ⟨(67867297426,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray610 k⟩
private def p84 : Price := ⟨(25012418194,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1548 k⟩
private def p85 : Price := ⟨(3705543442,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry160 k⟩
private def p86 : Price := ⟨(1597693330,859963392),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry344 k⟩
private def p87 : Price := ⟨(42287183506,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry656 k⟩
private def p88 : Price := ⟨(8097596722,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet563 k⟩
private def p89 : Price := ⟨(4643622802,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry253 k⟩
private def p90 : Price := ⟨(1530829158706,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet122 k⟩
private def p91 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p92 : Price := ⟨(401802706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1772 k⟩
private def p93 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p94 : Price := ⟨(61941834802,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet431 k⟩
private def p95 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p96 : Price := ⟨(281510055730,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet166 k⟩
private def p97 : Price := ⟨(1518460636978,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet165 k⟩
private def p98 : Price := ⟨(899985346354,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet181 k⟩
private def p99 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p100 : Price := ⟨(211915262098,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry164 k⟩
private def p101 : Price := ⟨(125709144850,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1080 k⟩
private def p102 : Price := ⟨(4415732241202,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet174 k⟩
private def p103 : Price := ⟨(3240576658,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry280 k⟩
private def p104 : Price := ⟨(924444531154738,7599824371187712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4373 k⟩
private def p105 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p106 : Price := ⟨(109367201682226,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet270 k⟩
private def p107 : Price := ⟨(30202364482354,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet271 k⟩
private def p108 : Price := ⟨(8351768332594,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet136 k⟩
private def p109 : Price := ⟨(104076250930,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet337 k⟩
private def p110 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p111 : Price := ⟨(15958903186,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry233 k⟩
private def p112 : Price := ⟨(1226115044146,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray959 k⟩
private def p113 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p114 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p115 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p116 : Price := ⟨(19693882450738,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1544 k⟩
private def p117 : Price := ⟨(155009771218,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry210 k⟩
private def p118 : Price := ⟨(174337124050,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2227 k⟩
private def p119 : Price := ⟨(25465167580978,75144747810816),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet593 k⟩
private def p120 : Price := ⟨(9596929042,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1139 k⟩
private def p121 : Price := ⟨(49128883858,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2392 k⟩
private def p122 : Price := ⟨(78119913106,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1970 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122]
private def entries : Array Entry := #[
  ⟨1323,177147,0,70547557782371494401,9444732965739290427392,true,106⟩,
  ⟨60372,177147,1,3296042884808159542816974,9671406556917033397649408,false,114⟩,
  ⟨119421,1594323,2,724427230049685630596295,9671406556917033397649408,true,110⟩,
  ⟨650862,4782969,3,21057223550339716070112525,154742504910672534362390528,true,112⟩,
  ⟨2245185,4782969,4,4539878657535243386931770,9671406556917033397649408,false,110⟩,
  ⟨3839508,4782969,5,3881840421587127259740783,4835703278458516698824704,true,117⟩,
  ⟨1182303,1594323,6,28688126405310831582783640,38685626227668133590597632,false,117⟩,
  ⟨296568,531441,7,5147060275829380058,9223372036854775808,false,106⟩,
  ⟨473715,1594323,8,175392375924216291440,590295810358705651712,false,101⟩,
  ⟨1005156,4782969,9,8129907830375161135350190,38685626227668133590597632,true,117⟩,
  ⟨2599479,4782969,5,336401865166899290648790223,618970019642690137449562112,true,124⟩,
  ⟨4193802,4782969,10,34734413123058944200446578496,39614081257132168796771975168,true,117⟩,
  ⟨1536597,4782969,11,3107077686140127328020812,9671406556917033397649408,false,107⟩,
  ⟨3130920,4782969,12,6330879871779138460570610,9671406556917033397649408,false,110⟩,
  ⟨4725243,4782969,13,38218728229672598372481681,38685626227668133590597632,false,119⟩,
  ⟨21006,177147,14,559981165876701882055,4722366482869645213696,false,103⟩,
  ⟨80055,1594323,15,15540066180815987864889626,309485009821345068724781056,false,120⟩,
  ⟨611496,1594323,16,927357313447377688331900,2417851639229258349412352,false,110⟩,
  ⟨1142937,43046721,17,128393174804231886775507,4835703278458516698824704,false,115⟩,
  ⟨15491844,129140163,18,37126277709306398998408713,309485009821345068724781056,false,120⟩,
  ⟨58538565,387420489,19,196136766659718989640721020480911,1298074214633706907132624082305024,false,139⟩,
  ⟨187678728,387420489,10,9825440180275332687785349726944,20282409603651670423947251286016,true,126⟩,
  ⟨316818891,387420489,3,66344973525970224649737733040410,81129638414606681695789005144064,true,131⟩,
  ⟨101585286,129140163,20,30431202198775388935199510,38685626227668133590597632,false,114⟩,
  ⟨29840751,43046721,13,209512210027702688707831,302231454903657293676544,false,112⟩,
  ⟨5925906,43046721,9,41605846192337525554196,302231454903657293676544,true,110⟩,
  ⟨20274813,387420489,21,1012264280843069322285351,19342813113834066795298816,false,109⟩,
  ⟨149414976,387420489,22,7459868652121091587384957,19342813113834066795298816,false,116⟩,
  ⟨278555139,387420489,23,55629892093596455409938247,77371252455336267181195264,false,121⟩,
  ⟨63321534,129140163,24,77696181975508830060180781641,158456325028528675187087900672,false,124⟩,
  ⟨106368255,129140163,25,4276714110485082552922169244541772,5192296858534827628530496329220096,false,147⟩,
  ⟨34623720,43046721,26,497855452763700677301368828,618970019642690137449562112,false,120⟩,
  ⟨10708875,14348907,6,3608981710051706792876324,4835703278458516698824704,false,114⟩,
  ⟨2737260,4782969,15,2767439666057592547254468,4835703278458516698824704,false,114⟩,
  ⟨4331583,4782969,5,4379340758877098113529367,4835703278458516698824704,true,117⟩,
  ⟨257202,531441,12,4680683390090509994883055,9671406556917033397649408,false,110⟩,
  ⟨434349,531441,15,7904485575729521127432857,9671406556917033397649408,false,115⟩,
  ⟨139104,177147,25,474652862437094232471868,604462909807314587353088,false,114⟩,
  ⟨40689,59049,15,26032525268693232405841,37778931862957161709568,false,107⟩,
  ⟨7884,177147,27,420352482439382250971,9444732965739290427392,false,107⟩,
  ⟨66933,531441,28,76130065159519553282179,604462909807314587353088,true,104⟩,
  ⟨244080,531441,29,277617701761957749066543,604462909807314587353088,false,111⟩,
  ⟨421227,531441,30,59888167295549493106360,75557863725914323419136,true,108⟩,
  ⟨125982,177147,31,104950642597899622956,147573952589676412928,false,101⟩,
  ⟨27567,59049,16,17637207076924974248157,37778931862957161709568,false,104⟩,
  ⟨47250,177147,3,2519182030381446790391,9444732965739290427392,true,98⟩,
  ⟨106299,177147,32,181357643273425395184722,302231454903657293676544,false,103⟩,
  ⟨165348,177147,33,68872427142247190692,73786976294838206464,false,99⟩,
  ⟨14445,19683,34,110902666621880593085997,151115727451828646838272,false,111⟩,
  ⟨3510,59049,35,574922340356224245528939,9671406556917033397649408,false,117⟩,
  ⟨23193,177147,36,9660656041451099085,73786976294838206464,false,90⟩,
  ⟨82242,177147,5,1149451185741846935528821327,2475880078570760549798248448,true,126⟩,
  ⟨141291,177147,37,58851973571343236728,73786976294838206464,false,90⟩,
  ⟨42876,531441,38,3047971663035697270235,37778931862957161709568,true,101⟩,
  ⟨220023,1594323,39,21355108967339464713230618,154742504910672534362390528,false,113⟩,
  ⟨751464,1594323,12,72935943937563642834026190,154742504910672534362390528,false,114⟩,
  ⟨1282905,1594323,40,996134231262302567638593138,1237940039285380274899124224,false,117⟩,
  ⟨397170,531441,0,28911540468060643065122315,38685626227668133590597632,true,118⟩,
  ⟨101925,531441,41,7419525897133902181456996,38685626227668133590597632,false,111⟩,
  ⟨279072,531441,42,309978250727690837275,590295810358705651712,true,103⟩,
  ⟨456219,531441,43,64863170668449201644245,75557863725914323419136,false,108⟩,
  ⟨160974,531441,44,45773159419215821711679,151115727451828646838272,false,108⟩,
  ⟨338121,531441,12,393810200862004718214227988,618970019642690137449562112,false,116⟩,
  ⟨515268,531441,28,18754173148215669709294228,19342813113834066795298816,true,109⟩,
  ⟨10071,19683,45,19330348463701890113817,37778931862957161709568,false,107⟩,
  ⟨16632,177147,12,454020632908149722315958,4835703278458516698824704,false,109⟩,
  ⟨75681,177147,46,8462015388580476062068127492,19807040628566084398385987584,false,129⟩,
  ⟨134730,531441,18,39230110064503049118567342,154742504910672534362390528,false,119⟩,
  ⟨311877,531441,18,90810945034727227239364910,154742504910672534362390528,false,119⟩,
  ⟨489024,531441,34,8899486250309462835010081,9671406556917033397649408,false,117⟩,
  ⟨36315,177147,5,991320997181318244407583,4835703278458516698824704,true,117⟩,
  ⟨95364,531441,47,444283236693473930356470873,2475880078570760549798248448,false,123⟩,
  ⟨272511,1594323,48,6457400493454288636724,37778931862957161709568,true,103⟩,
  ⟨803952,1594323,49,19050377781106675873246,37778931862957161709568,true,103⟩,
  ⟨1335393,1594323,50,31643355068759063109769,37778931862957161709568,true,103⟩,
  ⟨449658,1594323,39,2793159940987530173629289574,9903520314283042199192993792,false,119⟩,
  ⟨981099,4782969,15,253930557461744898890012569,1237940039285380274899124224,false,122⟩,
  ⟨2575422,4782969,12,166644309305884580964096850,309485009821345068724781056,false,115⟩,
  ⟨4169745,4782969,12,4316895667941326995291048570,4951760157141521099596496896,false,119⟩,
  ⟨1512540,4782969,51,191152075544763691672588,604462909807314587353088,false,106⟩,
  ⟨3106863,4782969,46,823425157608928732684129876244,1267650600228229401496703205376,false,135⟩,
  ⟨4701186,4782969,12,304193202559815722619554964,309485009821345068724781056,false,115⟩,
  ⟨154413,177147,2,514541404152872238397,590295810358705651712,false,96⟩,
  ⟨55998,59049,52,17913531579544766794912,18889465931478580854784,false,102⟩,
  ⟨5697,59049,10,3645010090644543985376,37778931862957161709568,true,97⟩,
  ⟨25380,531441,53,902110409905385067883,18889465931478580854784,false,106⟩,
  ⟨202527,1594323,54,4799066035821052457429,37778931862957161709568,false,107⟩,
  ⟨733968,1594323,55,17392043323473439693952,37778931862957161709568,false,107⟩,
  ⟨1265409,1594323,56,59970041222251653860949,75557863725914323419136,true,105⟩,
  ⟨379674,4782969,15,196536459410476925720345892,2475880078570760549798248448,false,123⟩,
  ⟨1973997,4782969,12,2043659637868127551306189138,4951760157141521099596496896,false,119⟩,
  ⟨3568320,4782969,12,3694246356915301251171684978,4951760157141521099596496896,false,119⟩,
  ⟨911115,1594323,57,21589702419357568772793,37778931862957161709568,false,116⟩,
  ⟨1442556,1594323,58,17091339853504978004657,18889465931478580854784,true,107⟩,
  ⟨84429,177147,35,4501409936771174410953,9444732965739290427392,false,107⟩,
  ⟨143478,177147,16,3916622980446346864684253,4835703278458516698824704,false,111⟩,
  ⟨45063,4782969,41,22780021464453782485668,2417851639229258349412352,false,107⟩,
  ⟨1639386,43046721,59,736649393665961391664993,19342813113834066795298816,false,111⟩,
  ⟨15988293,43046721,60,3678337927651319632263475328,9903520314283042199192993792,false,128⟩,
  ⟨30337200,129140163,61,4543952712074001973954732,19342813113834066795298816,false,116⟩,
  ⟨73383921,129140163,3,703459653334529551299477773,1237940039285380274899124224,true,115⟩,
  ⟨116430642,129140163,43,2232212666192645952531705030,2475880078570760549798248448,false,123⟩,
  ⟨6422355,14348907,34,4227320582165969941452,9444732965739290427392,false,107⟩,
  ⟨11205324,43046721,62,80560836925620953094368926,309485009821345068724781056,false,127⟩,
  ⟨25554231,43046721,12,91861253433034654667981361,154742504910672534362390528,false,114⟩,
  ⟨39903138,43046721,38,1120641315650459631162329,1208925819614629174706176,false,106⟩,
  ⟨3233709,4782969,63,52309795657086699160338205,77371252455336267181195264,false,120⟩,
  ⟨576504,1594323,20,3415197698449664572634,9444732965739290427392,false,102⟩,
  ⟨1107945,1594323,64,26883858515405870619710508,38685626227668133590597632,false,111⟩,
  ⟨222210,531441,65,31592835612182400797139,75557863725914323419136,false,107⟩,
  ⟨399357,531441,66,56778790187487175270184,75557863725914323419136,false,102⟩,
  ⟨104112,177147,67,346926544421387917541,590295810358705651712,false,106⟩,
  ⟨163161,177147,28,8699069032655303489796,9444732965739290427392,true,98⟩,
  ⟨12258,4782969,5,198293660419885462166931,77371252455336267181195264,true,121⟩,
  ⟨1606581,4782969,19,12994355572765987261282554,38685626227668133590597632,false,114⟩,
  ⟨3200904,4782969,68,25889564315322031791481765,38685626227668133590597632,false,114⟩,
  ⟨543699,1594323,5,54037091259129334675249455780,158456325028528675187087900672,true,132⟩,
  ⟨1075140,4782969,60,34783810634322556338198361,154742504910672534362390528,false,122⟩,
  ⟨2669463,4782969,18,1381834329672747751343924679,2475880078570760549798248448,false,123⟩,
  ⟨4263786,4782969,69,34486370143692728144948012,38685626227668133590597632,false,114⟩,
  ⟨189405,1594323,6,18824574586122962411452089714,158456325028528675187087900672,false,129⟩,
  ⟨720846,1594323,12,34162211225334415820669,75557863725914323419136,false,103⟩,
  ⟨1252287,14348907,51,211015700624494898822096,2417851639229258349412352,false,108⟩,
  ⟨6035256,43046721,68,694248957975379750884379951,4951760157141521099596496896,false,121⟩,
  ⟨20384163,43046721,12,1172417838511276725374941487,2475880078570760549798248448,false,118⟩,
  ⟨34733070,43046721,70,3995422396069727150615377882,4951760157141521099596496896,false,121⟩,
  ⟨10818225,14348907,12,29166668695104007441551964,38685626227668133590597632,false,112⟩,
  ⟨2846610,4782969,71,23023962372531799673659717,38685626227668133590597632,false,119⟩,
  ⟨4440933,4782969,62,280618524336623782842648,302231454903657293676544,false,117⟩,
  ⟨366552,4782969,45,5790524947265966501768,75557863725914323419136,true,108⟩,
  ⟨1960875,4782969,6,126879660124449755032835444,309485009821345068724781056,false,120⟩,
  ⟨3555198,4782969,15,224649736391502061791436,302231454903657293676544,false,110⟩,
  ⟨897993,1594323,5,43578910123113138153831315,77371252455336267181195264,true,121⟩,
  ⟨1429434,4782969,1,11561554601370871202371530,38685626227668133590597632,false,116⟩,
  ⟨3023757,4782969,12,1528547708995432233285671,2417851639229258349412352,false,108⟩,
  ⟨4618080,4782969,6,74703944172965920525540088,77371252455336267181195264,false,118⟩,
  ⟨71307,531441,72,40552534266209630910033,302231454903657293676544,true,108⟩,
  ⟨248454,531441,73,141296352567428728802214,302231454903657293676544,true,108⟩,
  ⟨425601,531441,74,242040170868647826694396,302231454903657293676544,true,108⟩,
  ⟨130356,1594323,51,202434715738883859908636692,2475880078570760549798248448,false,118⟩,
  ⟨661797,1594323,62,64233004703904419365086638,154742504910672534362390528,false,126⟩,
  ⟨1193238,4782969,19,75399635204510805654869,302231454903657293676544,false,107⟩,
  ⟨2787561,4782969,70,176143453505729903547051,302231454903657293676544,false,107⟩,
  ⟨4381884,4782969,3,35441570791289472184221750,38685626227668133590597632,true,110⟩,
  ⟨307503,531441,75,43719406333625440358235,75557863725914323419136,false,103⟩,
  ⟨484650,531441,76,137810721817860429662552,151115727451828646838272,false,115⟩,
  ⟨31941,531441,12,595231345480857763497539887,9903520314283042199192993792,false,120⟩,
  ⟨209088,4782969,45,105696744346115591450426,2417851639229258349412352,false,113⟩,
  ⟨1803411,4782969,34,14586356652093893993406037,38685626227668133590597632,false,119⟩,
  ⟨3397734,4782969,45,219852523157199508188840989,309485009821345068724781056,false,120⟩,
  ⟨740529,1594323,38,280760194862024889372182,604462909807314587353088,false,105⟩,
  ⟨1271970,1594323,38,30863861213725637450018424,38685626227668133590597632,false,111⟩,
  ⟨386235,531441,12,219652655690599138273911,302231454903657293676544,false,105⟩,
  ⟨90990,177147,38,310477751131403850721654,604462909807314587353088,false,105⟩,
  ⟨150039,1594323,16,3640642757218432330709456,38685626227668133590597632,false,114⟩,
  ⟨681480,4782969,45,176382415997594419849692575,1237940039285380274899124224,false,122⟩,
  ⟨2275803,4782969,6,2300894905310108768812762,4835703278458516698824704,false,114⟩,
  ⟨3870126,4782969,12,125209471940147658722805234,154742504910672534362390528,false,114⟩,
  ⟨1212921,1594323,39,58862120484661042782215309,77371252455336267181195264,false,112⟩,
  ⟨327186,1594323,28,496190354462736281715155,2417851639229258349412352,true,106⟩,
  ⟨858627,4782969,3,27779005885279766716855526,154742504910672534362390528,true,112⟩,
  ⟨2452950,4782969,28,39679920427751972418826175,77371252455336267181195264,true,111⟩,
  ⟨4047273,4782969,77,4091896119554003842451541,4835703278458516698824704,false,108⟩,
  ⟨1390068,1594323,5,67458926313031739135681683,77371252455336267181195264,true,121⟩,
  ⟨504333,531441,78,35851900153093150441920,37778931862957161709568,true,97⟩,
  ⟨51624,177147,15,5636885122019575046359705,19342813113834066795298816,false,116⟩,
  ⟨110673,177147,12,12084489493297597311459311,19342813113834066795298816,false,111⟩,
  ⟨169722,177147,18,9488432058662717223198134487,9903520314283042199192993792,false,125⟩,
  ⟨18819,59049,79,1505041035301600267882,4722366482869645213696,true,104⟩,
  ⟨38502,177147,80,4105550928344198229930,18889465931478580854784,false,108⟩,
  ⟨97551,177147,59,2600509893042597962047,4722366482869645213696,false,99⟩,
  ⟨156600,531441,81,2783088035999430911075,9444732965739290427392,false,106⟩,
  ⟨333747,1594323,82,123569424123177660837,590295810358705651712,false,95⟩,
  ⟨865188,1594323,39,10496727260946307855427034,19342813113834066795298816,false,110⟩,
  ⟨1396629,1594323,83,16547198859594072383326,18889465931478580854784,false,104⟩,
  ⟨510894,531441,84,567473542489101533082,590295810358705651712,false,95⟩,
  ⟨58185,531441,85,4136253650857508512899,37778931862957161709568,false,103⟩,
  ⟨235332,531441,52,267667695016158331990768,604462909807314587353088,false,107⟩,
  ⟨412479,531441,86,1876621326474386111100543,2417851639229258349412352,false,98⟩,
  ⟨117234,1594323,12,5689284435108957929293770,77371252455336267181195264,false,113⟩,
  ⟨648675,1594323,38,61483792812931732401742,151115727451828646838272,true,103⟩,
  ⟨1180116,1594323,87,873872671590166260529,1180591620717411303424,true,99⟩,
  ⟨294381,531441,88,5109104012303228717,9223372036854775808,false,93⟩,
  ⟨471528,531441,89,33519867322046412064784,37778931862957161709568,false,105⟩,
  ⟨176283,177147,64,4699339440984662501468,4722366482869645213696,false,98⟩,
  ⟨1974,19683,90,57818924394927549,576460752303423488,true,97⟩,
  ⟨8535,59049,34,22367161435202026329981197,154742504910672534362390528,false,121⟩,
  ⟨28218,59049,91,35261152460778333878,73786976294838206464,false,92⟩,
  ⟨47901,177147,92,9976135204287400450,36893488147419103232,true,92⟩,
  ⟨106950,177147,93,182468317894741482378880,302231454903657293676544,false,112⟩,
  ⟨165999,177147,94,141606068097980290135532,151115727451828646838272,false,111⟩,
  ⟨15096,59049,5,38633567472600995153231,151115727451828646838272,true,112⟩,
  ⟨34779,59049,95,11125684577901318012415,18889465931478580854784,false,92⟩,
  ⟨54462,59049,59,69688692886910046522706,75557863725914323419136,false,103⟩,
  ⟨4161,6561,12,187192502930392991501,295147905179352825856,false,95⟩,
  ⟨6348,177147,12,10830701529701537821834,302231454903657293676544,false,105⟩,
  ⟨65397,531441,96,74383013220613757142675,604462909807314587353088,false,115⟩,
  ⟨242544,531441,97,275870649823051952927037,604462909807314587353088,false,115⟩,
  ⟨419691,531441,98,477358286425490148711400,604462909807314587353088,false,115⟩,
  ⟨124446,177147,99,6634948066629366675192,9444732965739290427392,false,97⟩,
  ⟨26031,1594323,100,154208244086022814070,9444732965739290427392,true,107⟩,
  ⟨557472,1594323,5,108214765682659151813085087,309485009821345068724781056,true,123⟩,
  ⟨1088913,1594323,18,3302756806611054813354355,4835703278458516698824704,false,114⟩,
  ⟨203178,531441,6,29580239291770185739016970,77371252455336267181195264,true,118⟩,
  ⟨380325,1594323,3,4724962711627287449550094349,19807040628566084398385987584,true,119⟩,
  ⟨911766,1594323,101,675160264242648020327,1180591620717411303424,true,104⟩,
  ⟨1443207,4782969,46,11672953427086378286766724,38685626227668133590597632,false,120⟩,
  ⟨3037530,4782969,16,49136324339284845633932410,77371252455336267181195264,false,115⟩,
  ⟨4631853,4782969,12,299706967297587738777323092,309485009821345068724781056,false,115⟩,
  ⟨85080,531441,102,96770528398662445563159,604462909807314587353088,false,118⟩,
  ⟨262227,531441,103,4660283828142197521054,9444732965739290427392,false,97⟩,
  ⟨439374,1594323,3,1301421358342549055030,4722366482869645213696,true,97⟩,
  ⟨970815,1594323,12,23004348154392779676770,37778931862957161709568,false,102⟩,
  ⟨1502256,1594323,9,72903322505308501838424020,77371252455336267181195264,false,118⟩,
  ⟨144129,177147,12,31475150195099234078325789,38685626227668133590597632,false,112⟩,
  ⟨45714,59049,40,119797627490069918335926732,154742504910672534362390528,false,114⟩,
  ⟨12909,59049,12,1057174037698842337539666,4835703278458516698824704,true,109⟩,
  ⟨32592,59049,12,41704298914349185997076,75557863725914323419136,false,103⟩,
  ⟨52275,59049,40,68495619573405655521432204,77371252455336267181195264,false,113⟩,
  ⟨19470,1594323,5,472436859843558773224051,38685626227668133590597632,false,120⟩,
  ⟨550911,1594323,22,26735291204799206606846599,77371252455336267181195264,true,118⟩,
  ⟨1082352,1594323,104,1602957418515359364845,2361183241434822606848,false,119⟩,
  ⟨196617,1594323,105,9541679548057813899914318,77371252455336267181195264,true,119⟩,
  ⟨728058,1594323,106,8626000252238745839919,18889465931478580854784,false,116⟩,
  ⟨1259499,1594323,107,14922488896064939458181,18889465931478580854784,false,116⟩,
  ⟨373764,1594323,108,2267310672053563781672544,9671406556917033397649408,false,118⟩,
  ⟨905205,4782969,15,234287481928216529673486965,1237940039285380274899124224,false,122⟩,
  ⟨2499528,4782969,12,646934161690009954639861707,1237940039285380274899124224,false,117⟩,
  ⟨4093851,4782969,18,4238323365807213518424947426,4951760157141521099596496896,false,124⟩,
  ⟨1436646,1594323,109,68085273776028015990407,75557863725914323419136,true,109⟩,
  ⟨78519,177147,28,8573570240574036744607987,19342813113834066795298816,true,109⟩,
  ⟨137568,1594323,12,6676077605267581782092266,77371252455336267181195264,false,113⟩,
  ⟨669009,4782969,110,10822165030126556947496896,77371252455336267181195264,true,116⟩,
  ⟨2263332,4782969,5,1144143203601207687746727,2417851639229258349412352,true,116⟩,
  ⟨3857655,4782969,16,499224000002805880546349658,618970019642690137449562112,false,118⟩,
  ⟨1200450,1594323,111,227566064748014687120660,302231454903657293676544,false,111⟩,
  ⟨314715,531441,112,11186193921121785743817,18889465931478580854784,false,114⟩,
  ⟨491862,1594323,40,11934844631004487244512226,38685626227668133590597632,false,112⟩,
  ⟨1023303,4782969,113,258646389307922205986576,1208925819614629174706176,false,114⟩,
  ⟨2617626,4782969,114,20675676953524956173602,37778931862957161709568,false,110⟩,
  ⟨4211949,4782969,115,1064596935717674989124028,1208925819614629174706176,false,115⟩,
  ⟨1554744,1594323,116,18420538142635047023881,18889465931478580854784,false,115⟩,
  ⟨39153,531441,117,173957003840685569981,2361183241434822606848,false,102⟩,
  ⟨216300,531441,71,30752578698206712712465,75557863725914323419136,false,110⟩,
  ⟨393447,531441,114,55938533273511487185510,75557863725914323419136,false,111⟩,
  ⟨98202,177147,46,83771653888021178382612,151115727451828646838272,false,112⟩,
  ⟨157251,531441,118,698664390826201704836,2361183241434822606848,false,102⟩,
  ⟨334398,4782969,12,173099563533173569864879070,2475880078570760549798248448,false,118⟩,
  ⟨1928721,4782969,28,998392923056760419797626723,2475880078570760549798248448,true,116⟩,
  ⟨3523044,4782969,1,14589490260642778157843027752,19807040628566084398385987584,false,125⟩,
  ⟨865839,1594323,119,1313078173948347226100958,2417851639229258349412352,false,116⟩,
  ⟨1397280,1594323,120,16166906130661773752,18446744073709551616,false,97⟩,
  ⟨511545,1594323,121,24243056552349334500291,75557863725914323419136,false,106⟩,
  ⟨1042986,1594323,122,49429011127654108973336,75557863725914323419136,false,106⟩,
  ⟨1574427,1594323,56,149229931405917766892764,151115727451828646838272,true,106⟩,
  ⟨58836,59049,3,154184850803552703749795350,154742504910672534362390528,true,112⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1323_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.split (.split (.leaf 2) (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.leaf 6)) (.leaf 7) (.split (.leaf 8) (.split (.leaf 9) (.leaf 10) (.leaf 11)) (.split (.leaf 12) (.leaf 13) (.leaf 14))))) (.split (.leaf 15) (.split (.split (.leaf 16) (.leaf 17) (.split (.split (.split (.leaf 18) (.split (.leaf 19) (.split (.leaf 20) (.leaf 21) (.leaf 22)) (.leaf 23)) (.leaf 24)) (.split (.leaf 25) (.split (.split (.leaf 26) (.leaf 27) (.leaf 28)) (.leaf 29) (.leaf 30)) (.leaf 31)) (.leaf 32)) (.leaf 33) (.leaf 34))) (.leaf 35) (.leaf 36)) (.leaf 37)) (.leaf 38)) (.split (.split (.leaf 39) (.split (.leaf 40) (.leaf 41) (.leaf 42)) (.leaf 43)) (.leaf 44) (.split (.leaf 45) (.leaf 46) (.leaf 47))) (.leaf 48)) (.split (.split (.leaf 49) (.split (.leaf 50) (.leaf 51) (.leaf 52)) (.split (.split (.leaf 53) (.split (.leaf 54) (.leaf 55) (.leaf 56)) (.leaf 57)) (.split (.leaf 58) (.leaf 59) (.leaf 60)) (.split (.leaf 61) (.leaf 62) (.leaf 63)))) (.leaf 64) (.split (.split (.leaf 65) (.leaf 66) (.split (.leaf 67) (.leaf 68) (.leaf 69))) (.split (.leaf 70) (.split (.leaf 71) (.split (.leaf 72) (.leaf 73) (.leaf 74)) (.split (.leaf 75) (.split (.leaf 76) (.leaf 77) (.leaf 78)) (.split (.leaf 79) (.leaf 80) (.leaf 81)))) (.leaf 82)) (.leaf 83))) (.split (.split (.leaf 84) (.split (.split (.leaf 85) (.split (.leaf 86) (.leaf 87) (.leaf 88)) (.split (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.leaf 92) (.leaf 93))) (.leaf 94) (.leaf 95)) (.split (.split (.split (.split (.leaf 96) (.split (.split (.leaf 97) (.leaf 98) (.split (.leaf 99) (.leaf 100) (.leaf 101))) (.leaf 102) (.split (.leaf 103) (.leaf 104) (.leaf 105))) (.leaf 106)) (.leaf 107) (.leaf 108)) (.leaf 109) (.leaf 110)) (.leaf 111) (.leaf 112))) (.split (.split (.split (.split (.split (.leaf 113) (.leaf 114) (.leaf 115)) (.leaf 116) (.split (.leaf 117) (.leaf 118) (.leaf 119))) (.split (.leaf 120) (.leaf 121) (.split (.split (.leaf 122) (.split (.leaf 123) (.leaf 124) (.leaf 125)) (.leaf 126)) (.leaf 127) (.leaf 128))) (.split (.split (.leaf 129) (.leaf 130) (.leaf 131)) (.leaf 132) (.split (.leaf 133) (.leaf 134) (.leaf 135)))) (.split (.leaf 136) (.leaf 137) (.leaf 138)) (.split (.split (.leaf 139) (.leaf 140) (.split (.leaf 141) (.leaf 142) (.leaf 143))) (.leaf 144) (.leaf 145))) (.split (.split (.leaf 146) (.split (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.leaf 150) (.leaf 151)) (.leaf 152)) (.leaf 153) (.split (.split (.leaf 154) (.split (.leaf 155) (.leaf 156) (.leaf 157)) (.leaf 158)) (.split (.leaf 159) (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.leaf 163)) (.leaf 164))) (.split (.leaf 165) (.leaf 166) (.leaf 167))) (.split (.leaf 168) (.split (.leaf 169) (.leaf 170) (.split (.leaf 171) (.split (.leaf 172) (.leaf 173) (.leaf 174)) (.leaf 175))) (.split (.split (.leaf 176) (.leaf 177) (.leaf 178)) (.split (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.leaf 182) (.leaf 183)) (.leaf 184)))))
theorem sector1323_2187 : Span 1323 2187 := section_paid cover1323_2187 paths (by decide +kernel)
private def cover1974_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 185) (.split (.leaf 186) (.leaf 187) (.split (.leaf 188) (.leaf 189) (.leaf 190))) (.split (.leaf 191) (.leaf 192) (.leaf 193))) (.leaf 194) (.split (.split (.split (.leaf 195) (.split (.leaf 196) (.leaf 197) (.leaf 198)) (.leaf 199)) (.split (.split (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203) (.split (.leaf 204) (.leaf 205) (.split (.leaf 206) (.leaf 207) (.leaf 208)))) (.split (.leaf 209) (.leaf 210) (.split (.leaf 211) (.leaf 212) (.leaf 213))) (.leaf 214)) (.leaf 215)) (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.split (.split (.split (.split (.leaf 219) (.leaf 220) (.leaf 221)) (.split (.leaf 222) (.leaf 223) (.leaf 224)) (.split (.leaf 225) (.split (.leaf 226) (.leaf 227) (.leaf 228)) (.leaf 229))) (.leaf 230) (.split (.split (.leaf 231) (.split (.leaf 232) (.leaf 233) (.leaf 234)) (.leaf 235)) (.leaf 236) (.split (.leaf 237) (.split (.leaf 238) (.leaf 239) (.leaf 240)) (.leaf 241)))) (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.split (.leaf 246) (.split (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.leaf 250) (.leaf 251)) (.split (.leaf 252) (.leaf 253) (.leaf 254)))) (.leaf 255))))
theorem sector1974_2187 : Span 1974 2187 := section_paid cover1974_2187 paths (by decide +kernel)
#print axioms sector1323_2187
end CollatzConjecture.Row314Shared32DirectPage0424
