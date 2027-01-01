import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13CarryCompact11
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C11
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C2
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C42
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C53
import Collatz.Community.Ledger.Row314Common34C72
import Collatz.Community.Ledger.Row314Common34C87
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F36
import Collatz.Community.Ledger.Row314Common34F47
import Collatz.Community.Ledger.Row314Exact30ComplementWallet065
import Collatz.Community.Ledger.Row314Exact30ComplementWallet149
import Collatz.Community.Ledger.Row314Exact30PositiveWallet003
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry023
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
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314Shared32DirectPage1053
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p1 : Price := ⟨(27432502930,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry26 k⟩
private def p2 : Price := ⟨(4845318706,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet221 k⟩
private def p3 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p4 : Price := ⟨(165341137618,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1721 k⟩
private def p5 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p6 : Price := ⟨(4594479634,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry165 k⟩
private def p7 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p8 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p9 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p10 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p11 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p12 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p13 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p14 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p15 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p16 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p17 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p18 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p19 : Price := ⟨(48891074194,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry558 k⟩
private def p20 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p21 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p22 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p23 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p24 : Price := ⟨(2234740114,2579890176),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1718 k⟩
private def p25 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p26 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p27 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p28 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p29 : Price := ⟨(6499175122,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry777 k⟩
private def p30 : Price := ⟨(61941834802,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet431 k⟩
private def p31 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p32 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p33 : Price := ⟨(8798305330,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet359 k⟩
private def p34 : Price := ⟨(53425751698,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry398 k⟩
private def p35 : Price := ⟨(169389868690,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry496 k⟩
private def p36 : Price := ⟨(729231922,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet109 k⟩
private def p37 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p38 : Price := ⟨(130735163026,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry9 k⟩
private def p39 : Price := ⟨(6033134386,6115295232),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet409 k⟩
private def p40 : Price := ⟨(196116274,1358954496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet124 k⟩
private def p41 : Price := ⟨(10738185135922,12524124635136),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet380 k⟩
private def p42 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p43 : Price := ⟨(995730706,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry460 k⟩
private def p44 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p45 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p46 : Price := ⟨(107067702322,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet536 k⟩
private def p47 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p48 : Price := ⟨(751134922555186,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet126 k⟩
private def p49 : Price := ⟨(15055636114,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry384 k⟩
private def p50 : Price := ⟨(7807878802,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry774 k⟩
private def p51 : Price := ⟨(19887474322,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry776 k⟩
private def p52 : Price := ⟨(76492630738,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry95 k⟩
private def p53 : Price := ⟨(5391959698,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry775 k⟩
private def p54 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p55 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p56 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p57 : Price := ⟨(7402314350386,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet416 k⟩
private def p58 : Price := ⟨(398355823666,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet377 k⟩
private def p59 : Price := ⟨(1553603986,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry35 k⟩
private def p60 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p61 : Price := ⟨(67715090578,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry162 k⟩
private def p62 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p63 : Price := ⟨(122092222546,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry463 k⟩
private def p64 : Price := ⟨(41831766802,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1356 k⟩
private def p65 : Price := ⟨(25288271506,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry572 k⟩
private def p66 : Price := ⟨(1016603460658,2087354105856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet166 k⟩
private def p67 : Price := ⟨(39783786130,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry573 k⟩
private def p68 : Price := ⟨(1047611026,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry376 k⟩
private def p69 : Price := ⟨(2255570578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry588 k⟩
private def p70 : Price := ⟨(33823853074,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2791 k⟩
private def p71 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p72 : Price := ⟨(3337231762,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1500 k⟩
private def p73 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p74 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p75 : Price := ⟨(3463530130,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1434 k⟩
private def p76 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p77 : Price := ⟨(3161862825778,12524124635136),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet370 k⟩
private def p78 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p79 : Price := ⟨(1276604434,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry679 k⟩
private def p80 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p81 : Price := ⟨(4704077458,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry30 k⟩
private def p82 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p83 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p84 : Price := ⟨(2137886281522,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet122 k⟩
private def p85 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p86 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p87 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p88 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p89 : Price := ⟨(9400524088114,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray3592 k⟩
private def p90 : Price := ⟨(16464357010,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1720 k⟩
private def p91 : Price := ⟨(30959871634,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2312 k⟩
private def p92 : Price := ⟨(82683784594,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry7 k⟩
private def p93 : Price := ⟨(895361842,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet254 k⟩
private def p94 : Price := ⟨(9680717458,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1224 k⟩
private def p95 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p96 : Price := ⟨(16928474770,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2319 k⟩
private def p97 : Price := ⟨(215481802899250,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet619 k⟩
private def p98 : Price := ⟨(4848879250,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry839 k⟩
private def p99 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p100 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p101 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p102 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p103 : Price := ⟨(687961663282,4174708211712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet185 k⟩
private def p104 : Price := ⟨(2430748306,2293235712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry534 k⟩
private def p105 : Price := ⟨(19065092345650,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray93 k⟩
private def p106 : Price := ⟨(9169487695666,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray89 k⟩
private def p107 : Price := ⟨(28960696995634,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1562 k⟩
private def p108 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p109 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p110 : Price := ⟨(938567314,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry201 k⟩
private def p111 : Price := ⟨(15714127666,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1166 k⟩
private def p112 : Price := ⟨(278866070578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet191 k⟩
private def p113 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p114 : Price := ⟨(9878928274,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry404 k⟩
private def p115 : Price := ⟨(33467104306,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1511 k⟩
private def p116 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p117 : Price := ⟨(6391318834,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet392 k⟩
private def p118 : Price := ⟨(3836440594,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry833 k⟩
private def p119 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p120 : Price := ⟨(4692688786,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry33 k⟩
private def p121 : Price := ⟨(494380306,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry84 k⟩
private def p122 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p123 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p124 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124]
private def entries : Array Entry := #[
  ⟨242,19683,0,1859498558154419685399,151115727451828646838272,true,109⟩,
  ⟨6803,531441,1,15113254545359944627,1180591620717411303424,false,101⟩,
  ⟨183950,531441,2,3347609966874599798935567,9671406556917033397649408,true,108⟩,
  ⟨361097,531441,3,25669578720756292701114,37778931862957161709568,false,102⟩,
  ⟨65852,177147,4,3510962431001735480182,9444732965739290427392,false,106⟩,
  ⟨124901,177147,5,111722950082310770921585053312,158456325028528675187087900672,false,132⟩,
  ⟨26486,1594323,6,19612956709162096399,1180591620717411303424,false,100⟩,
  ⟨557927,1594323,7,846117881750116756563576,2417851639229258349412352,true,107⟩,
  ⟨1089368,4782969,8,137672369013322461641752,604462909807314587353088,true,109⟩,
  ⟨2683691,4782969,9,21706240359408682075271343,38685626227668133590597632,true,113⟩,
  ⟨4278014,4782969,10,553623185631435625687528582,618970019642690137449562112,false,122⟩,
  ⟨203633,1594323,11,617635034953896468943774,4835703278458516698824704,false,109⟩,
  ⟨735074,1594323,12,17418250998229703400146,37778931862957161709568,true,110⟩,
  ⟨1266515,4782969,13,1250467845245087109861,4722366482869645213696,true,102⟩,
  ⟨2860838,4782969,14,370224661292860770146917752,618970019642690137449562112,false,118⟩,
  ⟨4455161,4782969,15,576548001173757482630105510,618970019642690137449562112,false,115⟩,
  ⟨380780,1594323,16,9239483193816519928284159,38685626227668133590597632,true,120⟩,
  ⟨912221,4782969,17,57642426917636886610631,302231454903657293676544,false,107⟩,
  ⟨2506544,4782969,18,158386245218855984502812,302231454903657293676544,false,107⟩,
  ⟨4100867,4782969,14,8292162032642402636639880,9671406556917033397649408,false,112⟩,
  ⟨1443662,1594323,11,2241913643451430975275678322,2475880078570760549798248448,false,118⟩,
  ⟨85535,531441,19,760062867495461291648,4722366482869645213696,true,105⟩,
  ⟨262682,4782969,20,4351236267367279145275425238,79228162514264337593543950336,true,121⟩,
  ⟨1857005,4782969,21,61521247544244116686246848770,158456325028528675187087900672,false,132⟩,
  ⟨3451328,4782969,9,7317761443440235205244343202600,10141204801825835211973625643008,true,131⟩,
  ⟨794123,1594323,11,1233221759589269269802322034,2475880078570760549798248448,false,118⟩,
  ⟨1325564,4782969,22,10721432912046125623620177,38685626227668133590597632,false,117⟩,
  ⟨2919887,4782969,23,6045860263578155559377763152,9903520314283042199192993792,false,119⟩,
  ⟨4514210,4782969,16,146047401588632858736074387,154742504910672534362390528,true,122⟩,
  ⟨439829,531441,24,2001053280977181747599095,2417851639229258349412352,true,98⟩,
  ⟨144584,531441,11,336794813590661346493445981,1237940039285380274899124224,false,117⟩,
  ⟨321731,4782969,25,41635638519580820636654043,618970019642690137449562112,false,121⟩,
  ⟨1916054,4782969,16,15134214990263521308583,37778931862957161709568,true,110⟩,
  ⟨3510377,4782969,16,29074068370007951718594016841,39614081257132168796771975168,true,130⟩,
  ⟨853172,1594323,26,161733523163886315621655,302231454903657293676544,false,112⟩,
  ⟨1384613,4782969,27,87492447155035137837944,302231454903657293676544,false,110⟩,
  ⟨2978936,4782969,11,752945061825016942920512,1208925819614629174706176,false,107⟩,
  ⟨4573259,4782969,28,295915605767652693629244746,309485009821345068724781056,false,115⟩,
  ⟨498878,4782969,11,252189273679307334293879,2417851639229258349412352,false,108⟩,
  ⟨2093201,4782969,22,541767587885598780124841032,1237940039285380274899124224,false,122⟩,
  ⟨3687524,4782969,11,954414267647392205091215774,1237940039285380274899124224,false,117⟩,
  ⟨1030319,4782969,27,33333725172217062101740500,154742504910672534362390528,false,119⟩,
  ⟨2624642,4782969,17,2717265924558119687121194991,4951760157141521099596496896,false,121⟩,
  ⟨4218965,4782969,11,545981580450661673373336926,618970019642690137449562112,false,116⟩,
  ⟨1561760,4782969,22,6467499114106682215510116121,19807040628566084398385987584,false,126⟩,
  ⟨3156083,4782969,11,13069845990295377014972111983,19807040628566084398385987584,false,121⟩,
  ⟨4750406,4782969,17,1229512054155254488402132087,1237940039285380274899124224,false,119⟩,
  ⟨46169,59049,29,115385046423314212990,147573952589676412928,true,95⟩,
  ⟨13364,19683,30,102603316859373517577580,151115727451828646838272,false,111⟩,
  ⟨2429,19683,31,18650134941690936000762,151115727451828646838272,false,111⟩,
  ⟨8990,59049,32,1437959251922926769722,9444732965739290427392,false,112⟩,
  ⟨28673,531441,33,63697271858833660817,1180591620717411303424,true,101⟩,
  ⟨205820,531441,34,3657822496783766095670,9444732965739290427392,false,104⟩,
  ⟨382967,531441,35,6806066818696862904800,9444732965739290427392,false,104⟩,
  ⟨87722,177147,36,74831661544401674699992,151115727451828646838272,false,105⟩,
  ⟨146771,531441,37,667752377040059859445765,2417851639229258349412352,false,113⟩,
  ⟨323918,531441,38,5756652044725830635090,9444732965739290427392,false,104⟩,
  ⟨501065,531441,39,36474455517753046811530980,38685626227668133590597632,false,108⟩,
  ⟨48356,177147,40,322268662322880016166,1180591620717411303424,false,94⟩,
  ⟨107405,177147,41,91622297927938191015355,151115727451828646838272,false,111⟩,
  ⟨166454,531441,42,23665701179757956660236,75557863725914323419136,false,103⟩,
  ⟨343601,531441,43,48851655755062731133286,75557863725914323419136,false,104⟩,
  ⟨520748,1594323,44,6317876081524693811739920,19342813113834066795298816,true,106⟩,
  ⟨1052189,4782969,22,68082562414947819076478868,309485009821345068724781056,false,120⟩,
  ⟨2646512,4782969,16,684976929421584701272293279,1237940039285380274899124224,true,125⟩,
  ⟨4240835,4782969,45,8575184446745141611239519,9671406556917033397649408,true,108⟩,
  ⟨1583630,1594323,37,76852339296322953367758078,77371252455336267181195264,false,118⟩,
  ⟨15551,59049,16,41731211305212543899777566099,158456325028528675187087900672,true,132⟩,
  ⟨35234,4782969,22,17811337000476620953494,2417851639229258349412352,false,113⟩,
  ⟨1629557,4782969,14,421766084306037454894564573,1237940039285380274899124224,false,119⟩,
  ⟨3223880,4782969,46,25464256715937221675443,37778931862957161709568,false,109⟩,
  ⟨566675,1594323,7,859384557411182645997937,2417851639229258349412352,false,107⟩,
  ⟨1098116,1594323,47,3330670207641870858270772,4835703278458516698824704,false,114⟩,
  ⟨212381,1594323,22,644168386276028247812505,4835703278458516698824704,false,114⟩,
  ⟨743822,1594323,27,564017369773883453521877,1208925819614629174706176,false,112⟩,
  ⟨1275263,1594323,13,247550116602562520343194340,309485009821345068724781056,true,118⟩,
  ⟨389528,531441,48,3380209209106054601,4611686018427387904,false,108⟩,
  ⟨94283,177147,49,20107135084728461701278,37778931862957161709568,false,103⟩,
  ⟨153332,177147,50,32700112372380848937801,37778931862957161709568,false,103⟩,
  ⟨54917,177147,51,11711816892960203543596,37778931862957161709568,false,103⟩,
  ⟨113966,177147,52,1519049636288286923756,2361183241434822606848,false,104⟩,
  ⟨173015,177147,53,36897771468264978016642,37778931862957161709568,false,103⟩,
  ⟨4616,177147,22,1968931740290414017561,75557863725914323419136,false,108⟩,
  ⟨63665,531441,54,35357924890097901680,295147905179352825856,false,95⟩,
  ⟨240812,4782969,18,997241894328943314446896960,19807040628566084398385987584,false,123⟩,
  ⟨1835135,4782969,55,7599588770517638113908892822,19807040628566084398385987584,false,123⟩,
  ⟨3429458,4782969,17,14201935646706332913370888683,19807040628566084398385987584,false,123⟩,
  ⟨772253,1594323,56,1143702573677960007524,2361183241434822606848,false,106⟩,
  ⟨1303694,1594323,57,15446109233249873678459,18889465931478580854784,false,112⟩,
  ⟨417959,531441,58,29711768961237305888146,37778931862957161709568,false,111⟩,
  ⟨122714,531441,59,34076068288346330054,147573952589676412928,true,86⟩,
  ⟨299861,531441,60,10658225384734523865232,18889465931478580854784,false,100⟩,
  ⟨477008,531441,61,33909428057121434966987,37778931862957161709568,true,109⟩,
  ⟨24299,1594323,62,35986978930759278386,2361183241434822606848,false,104⟩,
  ⟨555740,1594323,63,3292192237636133922675,9444732965739290427392,false,104⟩,
  ⟨1087181,1594323,64,25761746238196922927225,37778931862957161709568,true,108⟩,
  ⟨201446,1594323,65,19093803035105110132084,151115727451828646838272,false,106⟩,
  ⟨732887,1594323,66,1085401752901791548096,2361183241434822606848,false,104⟩,
  ⟨1264328,1594323,67,119837621336324208024265,151115727451828646838272,false,106⟩,
  ⟨378593,531441,68,107653318255924879342343,151115727451828646838272,false,103⟩,
  ⟨83348,531441,69,23700136338242297765525,151115727451828646838272,false,103⟩,
  ⟨260495,1594323,45,50566516387056194021797274,309485009821345068724781056,true,113⟩,
  ⟨791936,1594323,70,146606623008255529654,295147905179352825856,false,100⟩,
  ⟨1323377,1594323,71,256889856267952906504984779,309485009821345068724781056,false,114⟩,
  ⟨437642,531441,72,121527299452599019196,147573952589676412928,true,86⟩,
  ⟨142397,1594323,37,55283401689468674158440903,618970019642690137449562112,false,121⟩,
  ⟨673838,1594323,16,16350421348147836665101715,38685626227668133590597632,true,120⟩,
  ⟨1205279,1594323,73,1785011602215813061236,2361183241434822606848,false,106⟩,
  ⟨319544,1594323,74,473243134752022724098,2361183241434822606848,false,103⟩,
  ⟨850985,1594323,75,80659469774739003288417,151115727451828646838272,false,103⟩,
  ⟨1382426,1594323,18,8386008251222307343008517,9671406556917033397649408,false,112⟩,
  ⟨496691,531441,47,2259753456367966591569140,2417851639229258349412352,false,113⟩,
  ⟨43982,177147,16,586236503869591572903,2361183241434822606848,true,106⟩,
  ⟨103031,4782969,11,26666794218613846353370610,1237940039285380274899124224,false,117⟩,
  ⟨1697354,4782969,14,1799427989423748183325681653837,5070602400912917605986812821504,false,131⟩,
  ⟨3291677,4782969,16,212990038435550174071530319,309485009821345068724781056,true,123⟩,
  ⟨634472,1594323,31,939649700961370399525,2361183241434822606848,false,105⟩,
  ⟨1165913,1594323,20,7072607360776784289006742,9671406556917033397649408,true,108⟩,
  ⟨280178,1594323,13,3399207436090198136180836,19342813113834066795298816,true,114⟩,
  ⟨811619,1594323,11,19693623614736440802560878,38685626227668133590597632,false,112⟩,
  ⟨1343060,1594323,74,16294416178646242666380046,19342813113834066795298816,false,116⟩,
  ⟨457325,531441,11,8522356059928891736904715375,9903520314283042199192993792,false,120⟩,
  ⟨162080,177147,30,138262954548872958558032,151115727451828646838272,false,111⟩,
  ⟨11177,59049,27,28604226825279000420735,151115727451828646838272,false,109⟩,
  ⟨30860,59049,76,78976135975888549366826,151115727451828646838272,false,111⟩,
  ⟨50543,177147,77,43116015042166032770972,151115727451828646838272,false,111⟩,
  ⟨109592,177147,78,186975848385551163434120,302231454903657293676544,false,104⟩,
  ⟨168641,177147,79,4495619791980785333223,4722366482869645213696,false,104⟩,
  ⟨17738,19683,80,136184589626446550208296,151115727451828646838272,false,111⟩,
  ⟨2005,177147,81,13363616164194115049,1180591620717411303424,false,96⟩,
  ⟨61054,177147,82,416659616157011165380015,1208925819614629174706176,false,112⟩,
  ⟨120103,177147,83,51227180585117972309296,75557863725914323419136,false,110⟩,
  ⟨21688,531441,11,385441234428195063370,9444732965739290427392,false,100⟩,
  ⟨198835,531441,11,113077937802921339920010,302231454903657293676544,false,105⟩,
  ⟨375982,531441,16,53455439026035109453052,75557863725914323419136,true,111⟩,
  ⟨80737,531441,55,22957696134387637329288,151115727451828646838272,false,106⟩,
  ⟨257884,531441,18,73329605284997186275378,151115727451828646838272,false,106⟩,
  ⟨435031,531441,84,7731344652225420951341,9444732965739290427392,true,111⟩,
  ⟨139786,531441,13,5087786562294291666515392,19342813113834066795298816,true,114⟩,
  ⟨316933,531441,85,11535390933572313931614997,19342813113834066795298816,false,118⟩,
  ⟨494080,1594323,17,5994331768283445398904847,19342813113834066795298816,false,113⟩,
  ⟨1025521,1594323,86,48601313045161983062516,75557863725914323419136,false,110⟩,
  ⟨1556962,4782969,16,100744216057810612955221919,309485009821345068724781056,true,123⟩,
  ⟨3151285,4782969,37,1631247087986071753574522622,2475880078570760549798248448,false,123⟩,
  ⟨4745608,4782969,47,2398965280771150979987572,2417851639229258349412352,false,113⟩,
  ⟨41371,59049,14,847003575266157104571321,1208925819614629174706176,false,109⟩,
  ⟨8566,4782969,87,16915327924835691739,9444732965739290427392,false,108⟩,
  ⟨1602889,4782969,7,6482246962868085761782277,19342813113834066795298816,false,110⟩,
  ⟨3197212,4782969,20,51719405336584432107528086,77371252455336267181195264,true,111⟩,
  ⟨540007,4782969,88,69883009557847602721579199,618970019642690137449562112,false,123⟩,
  ⟨2134330,4782969,3,69051587359686078801190518,154742504910672534362390528,false,114⟩,
  ⟨3728653,4782969,54,482529689319641027687954143,618970019642690137449562112,false,116⟩,
  ⟨1071448,1594323,89,25388938510402802773921,37778931862957161709568,false,117⟩,
  ⟨185713,1594323,90,2200321515491078689858,18889465931478580854784,false,103⟩,
  ⟨717154,1594323,91,8496810159317272308119,18889465931478580854784,false,103⟩,
  ⟨1248595,1594323,92,115572646899558327547,147573952589676412928,false,97⟩,
  ⟨362860,531441,86,13206992066866616000344544,19342813113834066795298816,false,118⟩,
  ⟨67615,177147,93,1845738586052434168883886,4835703278458516698824704,true,109⟩,
  ⟨126664,1594323,94,46897239568033036772,590295810358705651712,false,97⟩,
  ⟨658105,1594323,95,7984333117443328814058684,19342813113834066795298816,true,117⟩,
  ⟨1189546,1594323,96,440427779807170137913,590295810358705651712,false,97⟩,
  ⟨303811,531441,97,2764447652443485477994497,4835703278458516698824704,false,125⟩,
  ⟨480958,1594323,98,178074086314412070486,590295810358705651712,false,97⟩,
  ⟨1012399,1594323,99,95958875247099038990563,151115727451828646838272,false,111⟩,
  ⟨1543840,1594323,11,1170646275181668703493234,1208925819614629174706176,false,107⟩,
  ⟨28249,59049,11,9036771767649575680074,18889465931478580854784,false,101⟩,
  ⟨47932,4782969,11,6202966384731333436645012,618970019642690137449562112,false,116⟩,
  ⟨1642255,4782969,71,830180883850109554374345,2417851639229258349412352,false,107⟩,
  ⟨3236578,4782969,13,837699292293049516806035568,1237940039285380274899124224,true,120⟩,
  ⟨579373,4782969,45,38388435461988814983359462554,316912650057057350374175801344,true,123⟩,
  ⟨2173696,14348907,10,750135341046916311326830726,4951760157141521099596496896,false,125⟩,
  ⟨6956665,43046721,55,12803850987168480059692422162,79228162514264337593543950336,false,125⟩,
  ⟨21305572,43046721,17,39213238491923259257540405607,79228162514264337593543950336,false,125⟩,
  ⟨35654479,43046721,18,65622625996678038455388389052,79228162514264337593543950336,false,125⟩,
  ⟨11739634,43046721,100,164848176234589180951246,604462909807314587353088,false,110⟩,
  ⟨26088541,129140163,18,32010911773449901548993157359,158456325028528675187087900672,false,126⟩,
  ⟨69135262,129140163,17,84829686782959459944689124250,158456325028528675187087900672,false,126⟩,
  ⟨112181983,129140163,55,137648461792469018340385091141,158456325028528675187087900672,false,126⟩,
  ⟨40437448,43046721,101,4651609697808101970083607483,4951760157141521099596496896,false,126⟩,
  ⟨3768019,14348907,11,665769428000072129509715791290,2535301200456458802993406410752,false,128⟩,
  ⟨8550988,43046721,102,1921170334055868865764428,9671406556917033397649408,false,108⟩,
  ⟨22899895,43046721,27,82319560315118079973027704,154742504910672534362390528,false,119⟩,
  ⟨37248802,129140163,7,1394795784222315188477338,4835703278458516698824704,true,108⟩,
  ⟨80295523,129140163,44,192428600130676528304143296,309485009821345068724781056,true,110⟩,
  ⟨123342244,129140163,103,9458888642275996305463584610,9903520314283042199192993792,false,127⟩,
  ⟨13333957,129140163,9,62411897137545956457243,604462909807314587353088,true,107⟩,
  ⟨56380678,129140163,42,33779140318717971486925609,77371252455336267181195264,false,113⟩,
  ⟨99427399,129140163,26,476556462430640484378592102,618970019642690137449562112,false,123⟩,
  ⟨27682864,129140163,13,16585528661976578779993328,77371252455336267181195264,true,116⟩,
  ⟨70729585,129140163,103,2648496634193041740024484,4835703278458516698824704,false,116⟩,
  ⟨113776306,129140163,86,68166363632200756900790170,77371252455336267181195264,false,120⟩,
  ⟨42031771,43046721,37,18886750867760456350094601,19342813113834066795298816,false,116⟩,
  ⟨1110814,4782969,14,9200119016874398405894482636,39614081257132168796771975168,false,124⟩,
  ⟨2705137,4782969,104,1367481248123278076465978,2417851639229258349412352,false,101⟩,
  ⟨4299460,4782969,45,34774908712528493753654863,38685626227668133590597632,true,110⟩,
  ⟨225079,1594323,105,333341010212553295660,2361183241434822606848,true,111⟩,
  ⟨756520,1594323,106,1120402090690827497943,2361183241434822606848,true,111⟩,
  ⟨1287961,1594323,107,1907463171169101700225,2361183241434822606848,true,111⟩,
  ⟨402226,1594323,16,624631169632500567861573011,2475880078570760549798248448,true,126⟩,
  ⟨933667,4782969,99,7551690256021288634345435,38685626227668133590597632,false,119⟩,
  ⟨2527990,14348907,27,872401023939299548353904724,4951760157141521099596496896,false,124⟩,
  ⟨7310959,14348907,31,1261493871493236624109701809,2475880078570760549798248448,false,125⟩,
  ⟨12093928,14348907,108,32606050484637866781913260,38685626227668133590597632,false,128⟩,
  ⟨4122313,4782969,16,8335526935283344423685962,9671406556917033397649408,true,118⟩,
  ⟨1465108,4782969,74,3033623851572899023636093279,9903520314283042199192993792,false,125⟩,
  ⟨3059431,4782969,42,6186325478190670335319428,9671406556917033397649408,false,110⟩,
  ⟨4653754,4782969,109,147033244747338772935456,151115727451828646838272,false,106⟩,
  ⟨106981,531441,18,1946892876399180808711474,9671406556917033397649408,false,112⟩,
  ⟨284128,531441,17,5170695062038191941261277,9671406556917033397649408,false,112⟩,
  ⟨461275,531441,55,8394497247677203073811080,9671406556917033397649408,false,112⟩,
  ⟨166030,1594323,110,251791133745459821074561,2417851639229258349412352,false,105⟩,
  ⟨697471,1594323,111,541563740239468853356550307,1237940039285380274899124224,true,125⟩,
  ⟨1228912,1594323,112,465923056641241346837359,604462909807314587353088,false,114⟩,
  ⟨343177,531441,16,97582746727883265397569,151115727451828646838272,true,112⟩,
  ⟨520324,531441,113,2367274494055885029498585,2417851639229258349412352,false,101⟩,
  ⟨15127,531441,16,2150716743006865156108,75557863725914323419136,true,111⟩,
  ⟨192274,531441,114,26695968084288710575,73786976294838206464,false,96⟩,
  ⟨369421,531441,115,410333014793878235173,590295810358705651712,false,102⟩,
  ⟨74176,177147,45,8099354829907294704991059,19342813113834066795298816,true,109⟩,
  ⟨133225,531441,37,4848986400395105656696959,19342813113834066795298816,false,116⟩,
  ⟨310372,531441,31,11296590771673127921796493,19342813113834066795298816,false,118⟩,
  ⟨487519,531441,16,17744195142951150186896098,19342813113834066795298816,true,119⟩,
  ⟨34810,59049,16,11402855747165839584773967,19342813113834066795298816,true,119⟩,
  ⟨54493,4782969,116,220376050844985948763871,19342813113834066795298816,false,117⟩,
  ⟨1648816,4782969,22,109248191236063366575939342453,316912650057057350374175801344,false,130⟩,
  ⟨3243139,4782969,45,104924678347208243831703539,154742504910672534362390528,true,112⟩,
  ⟨585934,1594323,117,27768486421144453560122,75557863725914323419136,false,110⟩,
  ⟨1117375,1594323,118,211817763985796912132667,302231454903657293676544,false,107⟩,
  ⟨231640,1594323,78,11511110081034780404359805137,79228162514264337593543950336,false,122⟩,
  ⟨763081,4782969,14,49375647898163489065374813,309485009821345068724781056,false,117⟩,
  ⟨2357404,4782969,14,76268658919305922653484248,154742504910672534362390528,false,116⟩,
  ⟨3951727,4782969,3,31213255344123559759345,37778931862957161709568,false,102⟩,
  ⟨1294522,4782969,31,83762871211646274479239287,309485009821345068724781056,false,122⟩,
  ⟨2888845,4782969,100,730173988875369651253250,1208925819614629174706176,false,111⟩,
  ⟨4483168,4782969,119,580172422185085973924853499,618970019642690137449562112,false,122⟩,
  ⟨408787,4782969,16,3306354044480204015349807,38685626227668133590597632,true,120⟩,
  ⟨2003110,4782969,16,259225004592579976728784255,618970019642690137449562112,true,124⟩,
  ⟨3597433,14348907,44,4849461921598715512624692,19342813113834066795298816,true,106⟩,
  ⟨8380402,14348907,9,353033321652398055553884,604462909807314587353088,false,107⟩,
  ⟨13163371,43046721,95,189276487084317440456788375,618970019642690137449562112,true,122⟩,
  ⟨27512278,43046721,16,202547111406189646305267598447,316912650057057350374175801344,true,133⟩,
  ⟨41861185,43046721,22,1232738645700835052386638170654,1267650600228229401496703205376,false,132⟩,
  ⟨940228,1594323,20,712945964874895518007757,1208925819614629174706176,true,105⟩,
  ⟨1471669,1594323,54,571351673896843217703165380,618970019642690137449562112,false,116⟩,
  ⟨113542,531441,44,4132585914697547627241453,19342813113834066795298816,true,106⟩,
  ⟨290689,1594323,120,1722036179358002912164,9444732965739290427392,false,99⟩,
  ⟨822130,1594323,99,38962244010168797770364,75557863725914323419136,false,110⟩,
  ⟨1353571,1594323,121,250578900724506141575,295147905179352825856,true,94⟩,
  ⟨467836,1594323,122,709491444052233006560014,2417851639229258349412352,false,108⟩,
  ⟨999277,1594323,123,47357562201937055928046,75557863725914323419136,false,107⟩,
  ⟨1530718,1594323,124,290174067108967321604359,302231454903657293676544,false,110⟩,
  ⟨172591,1594323,22,523482280982518476300660,4835703278458516698824704,false,114⟩,
  ⟨704032,1594323,22,17083066990416192340604532,38685626227668133590597632,false,117⟩,
  ⟨1235473,1594323,16,1873642233310764804425234,2417851639229258349412352,true,116⟩,
  ⟨349738,531441,25,49724186496360328049639,75557863725914323419136,false,108⟩,
  ⟨526885,531441,45,599281128573320820181475,604462909807314587353088,true,104⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover242_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 0) (.split (.split (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.leaf 4) (.leaf 5)) (.split (.split (.split (.leaf 6) (.leaf 7) (.split (.leaf 8) (.leaf 9) (.leaf 10))) (.split (.leaf 11) (.leaf 12) (.split (.leaf 13) (.leaf 14) (.leaf 15))) (.split (.leaf 16) (.split (.leaf 17) (.leaf 18) (.leaf 19)) (.leaf 20))) (.split (.leaf 21) (.split (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.leaf 25) (.split (.leaf 26) (.leaf 27) (.leaf 28))) (.leaf 29)) (.split (.leaf 30) (.split (.split (.leaf 31) (.leaf 32) (.leaf 33)) (.leaf 34) (.split (.leaf 35) (.leaf 36) (.leaf 37))) (.split (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.split (.leaf 41) (.leaf 42) (.leaf 43)) (.split (.leaf 44) (.leaf 45) (.leaf 46))))) (.leaf 47)) (.leaf 48)) (.split (.leaf 49) (.split (.leaf 50) (.split (.split (.leaf 51) (.leaf 52) (.leaf 53)) (.leaf 54) (.split (.leaf 55) (.leaf 56) (.leaf 57))) (.split (.leaf 58) (.leaf 59) (.split (.leaf 60) (.leaf 61) (.split (.leaf 62) (.split (.leaf 63) (.leaf 64) (.leaf 65)) (.leaf 66))))) (.split (.leaf 67) (.split (.split (.split (.split (.leaf 68) (.leaf 69) (.leaf 70)) (.leaf 71) (.leaf 72)) (.split (.leaf 73) (.leaf 74) (.leaf 75)) (.leaf 76)) (.leaf 77) (.leaf 78)) (.split (.leaf 79) (.leaf 80) (.leaf 81)))) (.split (.split (.split (.leaf 82) (.split (.leaf 83) (.split (.split (.leaf 84) (.leaf 85) (.leaf 86)) (.leaf 87) (.leaf 88)) (.leaf 89)) (.split (.leaf 90) (.leaf 91) (.leaf 92))) (.split (.split (.split (.leaf 93) (.leaf 94) (.leaf 95)) (.split (.leaf 96) (.leaf 97) (.leaf 98)) (.leaf 99)) (.split (.leaf 100) (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.leaf 104)) (.split (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.split (.leaf 108) (.leaf 109) (.leaf 110)) (.leaf 111))) (.split (.leaf 112) (.split (.split (.split (.leaf 113) (.leaf 114) (.leaf 115)) (.leaf 116) (.leaf 117)) (.split (.leaf 118) (.leaf 119) (.leaf 120)) (.leaf 121)) (.leaf 122))) (.split (.leaf 123) (.leaf 124) (.split (.leaf 125) (.leaf 126) (.leaf 127))) (.leaf 128)))
theorem sector242_2187 : Span 242 2187 := section_paid cover242_2187 paths (by decide +kernel)
private def cover2005_6561 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 129) (.leaf 130) (.leaf 131)) (.split (.split (.leaf 132) (.leaf 133) (.leaf 134)) (.split (.leaf 135) (.leaf 136) (.leaf 137)) (.split (.leaf 138) (.leaf 139) (.split (.leaf 140) (.leaf 141) (.split (.leaf 142) (.leaf 143) (.leaf 144))))) (.leaf 145)) (.split (.split (.split (.split (.split (.leaf 146) (.leaf 147) (.leaf 148)) (.split (.leaf 149) (.leaf 150) (.leaf 151)) (.leaf 152)) (.split (.leaf 153) (.leaf 154) (.leaf 155)) (.leaf 156)) (.leaf 157) (.split (.split (.leaf 158) (.leaf 159) (.leaf 160)) (.leaf 161) (.split (.leaf 162) (.leaf 163) (.leaf 164)))) (.leaf 165) (.split (.split (.split (.split (.leaf 166) (.leaf 167) (.leaf 168)) (.split (.leaf 169) (.split (.leaf 170) (.split (.leaf 171) (.leaf 172) (.leaf 173)) (.split (.leaf 174) (.split (.leaf 175) (.leaf 176) (.leaf 177)) (.leaf 178))) (.split (.leaf 179) (.split (.leaf 180) (.leaf 181) (.split (.leaf 182) (.leaf 183) (.leaf 184))) (.split (.split (.leaf 185) (.leaf 186) (.leaf 187)) (.split (.leaf 188) (.leaf 189) (.leaf 190)) (.leaf 191)))) (.split (.leaf 192) (.leaf 193) (.leaf 194))) (.split (.leaf 195) (.leaf 196) (.leaf 197)) (.split (.leaf 198) (.split (.leaf 199) (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.leaf 203)) (.split (.leaf 204) (.leaf 205) (.leaf 206)))) (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.split (.split (.leaf 210) (.leaf 211) (.leaf 212)) (.leaf 213) (.leaf 214)))) (.split (.split (.split (.leaf 215) (.leaf 216) (.leaf 217)) (.leaf 218) (.split (.leaf 219) (.leaf 220) (.leaf 221))) (.leaf 222) (.split (.split (.split (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.leaf 226) (.leaf 227)) (.split (.leaf 228) (.split (.leaf 229) (.leaf 230) (.leaf 231)) (.split (.leaf 232) (.leaf 233) (.leaf 234))) (.split (.split (.leaf 235) (.leaf 236) (.split (.leaf 237) (.leaf 238) (.split (.leaf 239) (.leaf 240) (.leaf 241)))) (.leaf 242) (.leaf 243))) (.split (.leaf 244) (.split (.leaf 245) (.leaf 246) (.leaf 247)) (.split (.leaf 248) (.leaf 249) (.leaf 250))) (.split (.split (.leaf 251) (.leaf 252) (.leaf 253)) (.leaf 254) (.leaf 255)))))
theorem sector2005_6561 : Span 2005 6561 := section_paid cover2005_6561 paths (by decide +kernel)
#print axioms sector242_2187
end CollatzConjecture.Row314Shared32DirectPage1053
