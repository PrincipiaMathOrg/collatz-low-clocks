import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C53
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C66
import Collatz.Community.Ledger.Row314Common34C68
import Collatz.Community.Ledger.Row314Common34C69
import Collatz.Community.Ledger.Row314Common34C77
import Collatz.Community.Ledger.Row314Common34C79
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34C91
import Collatz.Community.Ledger.Row314Common34F30
import Collatz.Community.Ledger.Row314Exact30ComplementWallet171
import Collatz.Community.Ledger.Row314Exact30PositiveWallet003
import Collatz.Community.Ledger.Row314Exact30PositiveWallet016
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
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
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor015

namespace CollatzConjecture.Row314Shared32DirectPage0412
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p1 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p2 : Price := ⟨(125181822610,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2113 k⟩
private def p3 : Price := ⟨(14358211282,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry310 k⟩
private def p4 : Price := ⟨(23713220242,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry335 k⟩
private def p5 : Price := ⟨(9217705618,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry854 k⟩
private def p6 : Price := ⟨(226712798866,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2177 k⟩
private def p7 : Price := ⟨(91358955154,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2214 k⟩
private def p8 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p9 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p10 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p11 : Price := ⟨(14049543826,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry328 k⟩
private def p12 : Price := ⟨(43040573074,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry374 k⟩
private def p13 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p14 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p15 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p16 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p17 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p18 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p19 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p20 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p21 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p22 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p23 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p24 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p25 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p26 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p27 : Price := ⟨(18108213778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry313 k⟩
private def p28 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p29 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p30 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p31 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p32 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p33 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p34 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p35 : Price := ⟨(9824523058,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet324 k⟩
private def p36 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p37 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p38 : Price := ⟨(1984327197490,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4121 k⟩
private def p39 : Price := ⟨(524068498,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry209 k⟩
private def p40 : Price := ⟨(4448536210,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry108 k⟩
private def p41 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p42 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p43 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p44 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p45 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p46 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p47 : Price := ⟨(5110906258,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry545 k⟩
private def p48 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p49 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p50 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p51 : Price := ⟨(3138391954,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry317 k⟩
private def p52 : Price := ⟨(3240576658,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry280 k⟩
private def p53 : Price := ⟨(4049962642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1715 k⟩
private def p54 : Price := ⟨(70995306898,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry356 k⟩
private def p55 : Price := ⟨(3097042066,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry14 k⟩
private def p56 : Price := ⟨(3959006482,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1210 k⟩
private def p57 : Price := ⟨(32311043794,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1648 k⟩
private def p58 : Price := ⟨(214237057330,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet190 k⟩
private def p59 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p60 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p61 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p62 : Price := ⟨(27479205586,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1881 k⟩
private def p63 : Price := ⟨(41974720210,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2552 k⟩
private def p64 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p65 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p66 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p67 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p68 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p69 : Price := ⟨(11669414194,27518828544),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet195 k⟩
private def p70 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p71 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p72 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p73 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p74 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p75 : Price := ⟨(51726464722,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry166 k⟩
private def p76 : Price := ⟨(32399111890,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry719 k⟩
private def p77 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p78 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p79 : Price := ⟨(14261709394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry538 k⟩
private def p80 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p81 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p82 : Price := ⟨(9397329995685682,15199648742375424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray395 k⟩
private def p83 : Price := ⟨(4939778962,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry406 k⟩
private def p84 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p85 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p86 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p87 : Price := ⟨(28743899698,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet376 k⟩
private def p88 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p89 : Price := ⟨(25676374546,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2709 k⟩
private def p90 : Price := ⟨(9943631506,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry261 k⟩
private def p91 : Price := ⟨(536323474,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1055 k⟩
private def p92 : Price := ⟨(24439146130,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry399 k⟩
private def p93 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p94 : Price := ⟨(3705543442,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry160 k⟩
private def p95 : Price := ⟨(1454613778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry147 k⟩
private def p96 : Price := ⟨(754395107122,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet972 k⟩
private def p97 : Price := ⟨(18914053906,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry185 k⟩
private def p98 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p99 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p100 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p101 : Price := ⟨(134030199250,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry266 k⟩
private def p102 : Price := ⟨(55751129468722,89060441849856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def p103 : Price := ⟨(79824317842,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry80 k⟩
private def p104 : Price := ⟨(11513961874,9172942848),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry402 k⟩
private def p105 : Price := ⟨(8456314258,9172942848),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry362 k⟩
private def p106 : Price := ⟨(20259063442,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry126 k⟩
private def p107 : Price := ⟨(3780263314,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry607 k⟩
private def p108 : Price := ⟨(36194732434,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry430 k⟩
private def p109 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p110 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p111 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p112 : Price := ⟨(33611720338,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2915 k⟩
private def p113 : Price := ⟨(12703120786,10319560704),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2465 k⟩
private def p114 : Price := ⟨(12130234278706,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray73 k⟩
private def p115 : Price := ⟨(72658357138,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry381 k⟩
private def p116 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p117 : Price := ⟨(995730706,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry460 k⟩
private def p118 : Price := ⟨(47558585746,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry629 k⟩
private def p119 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p120 : Price := ⟨(11991390994,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry456 k⟩
private def p121 : Price := ⟨(33945011506,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 k⟩
private def p122 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p123 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p124 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124]
private def entries : Array Entry := #[
  ⟨2016,59049,0,5159779346300487089684,151115727451828646838272,false,95⟩,
  ⟨21699,1594323,1,257091150448657574239,18889465931478580854784,false,97⟩,
  ⟨553140,1594323,2,799997533480816795,2305843009213693952,false,90⟩,
  ⟨1084581,1594323,3,51400273752404179243048,75557863725914323419136,false,106⟩,
  ⟨198846,531441,4,862763927633321086,2305843009213693952,false,90⟩,
  ⟨375993,531441,5,1631378264037885737,2305843009213693952,false,90⟩,
  ⟨80748,1594323,6,14948453121291860739,295147905179352825856,false,99⟩,
  ⟨612189,1594323,7,885399126414657312,2305843009213693952,false,90⟩,
  ⟨1143630,1594323,8,211713723240860411309,295147905179352825856,false,88⟩,
  ⟨257895,531441,9,9386589842548972421530174,19342813113834066795298816,false,123⟩,
  ⟨435042,531441,10,7917097106913497343315028,9671406556917033397649408,false,115⟩,
  ⟨139797,531441,11,606559148831799536,2305843009213693952,false,90⟩,
  ⟨316944,531441,12,1375173485236364186,2305843009213693952,false,90⟩,
  ⟨494091,531441,13,70247639339529956152330,75557863725914323419136,false,103⟩,
  ⟨41382,59049,14,105903597647519584981865,151115727451828646838272,false,95⟩,
  ⟨8577,531441,15,1219467540546500189164,75557863725914323419136,false,119⟩,
  ⟨185724,4782969,16,96139207988023840903494547,2475880078570760549798248448,true,126⟩,
  ⟨1780047,4782969,17,899836491710557315269768,2417851639229258349412352,false,113⟩,
  ⟨3374370,4782969,18,111790459330252642609215520086,158456325028528675187087900672,true,122⟩,
  ⟨717165,1594323,19,2175216764624332759068768,4835703278458516698824704,false,108⟩,
  ⟨1248606,1594323,13,236694866090239895333982,302231454903657293676544,false,105⟩,
  ⟨362871,531441,20,206365506764624196541040,302231454903657293676544,false,112⟩,
  ⟨67626,531441,16,307673143434072267099229,2417851639229258349412352,true,116⟩,
  ⟨244773,4782969,16,64873281900093260882054854703,1267650600228229401496703205376,true,135⟩,
  ⟨1839096,4782969,13,7615991905877652000744100884,19807040628566084398385987584,false,121⟩,
  ⟨3433419,4782969,16,1777292347758293350025757769,2475880078570760549798248448,true,126⟩,
  ⟨776214,1594323,21,588579221512180566608169,1208925819614629174706176,false,114⟩,
  ⟨1307655,1594323,22,247888623679264239544224,302231454903657293676544,false,112⟩,
  ⟨421920,1594323,23,79982259843899076390589,302231454903657293676544,true,110⟩,
  ⟨953361,4782969,24,493502677388269361241485134,2475880078570760549798248448,false,117⟩,
  ⟨2547684,4782969,25,1318796036911856211174234719,2475880078570760549798248448,true,116⟩,
  ⟨4142007,4782969,24,1072044698217721530553491638,1237940039285380274899124224,false,116⟩,
  ⟨1484802,4782969,13,6148803711169053156419212810,19807040628566084398385987584,false,121⟩,
  ⟨3079125,4782969,26,3113073873866637684541310,4835703278458516698824704,false,108⟩,
  ⟨4673448,4782969,13,18899899866744573003264850,19342813113834066795298816,false,111⟩,
  ⟨126675,177147,17,3376894485765565594599,4722366482869645213696,true,104⟩,
  ⟨28260,177147,10,94169693854748115040,590295810358705651712,true,101⟩,
  ⟨87309,531441,27,3103306282392711099852,18889465931478580854784,false,105⟩,
  ⟨264456,1594323,8,3208463334816052810449669,19342813113834066795298816,false,104⟩,
  ⟨795897,1594323,13,18859507238464990381931,37778931862957161709568,false,102⟩,
  ⟨1327338,1594323,28,515317506475907114900764164,618970019642690137449562112,false,121⟩,
  ⟨441603,531441,29,490508861563909323011,590295810358705651712,false,104⟩,
  ⟨146358,177147,30,7990480635394215381923831,9671406556917033397649408,false,110⟩,
  ⟨47943,177147,31,40898078010352033765742,151115727451828646838272,false,104⟩,
  ⟨106992,177147,32,91269987160961582711833,151115727451828646838272,false,95⟩,
  ⟨166041,177147,33,141641896311571131657924,151115727451828646838272,false,102⟩,
  ⟨15138,59049,34,1210657878542922491262,4722366482869645213696,true,98⟩,
  ⟨34821,177147,35,928260013166490298609,4722366482869645213696,true,102⟩,
  ⟨93870,531441,36,13666343180277288704271626,77371252455336267181195264,true,113⟩,
  ⟨271017,531441,37,1233023770793418055145920,2417851639229258349412352,true,111⟩,
  ⟨448164,531441,38,4077948634406341676566761,4835703278458516698824704,false,120⟩,
  ⟨152919,177147,39,2087170219560748599162864,2417851639229258349412352,false,104⟩,
  ⟨54504,59049,28,35708126826135710108801945,38685626227668133590597632,false,117⟩,
  ⟨4203,1594323,40,6374315935296390633958,2417851639229258349412352,false,105⟩,
  ⟨535644,1594323,41,49580374898989817735,147573952589676412928,false,92⟩,
  ⟨1067085,1594323,42,98771692428881955377,147573952589676412928,false,92⟩,
  ⟨181350,531441,43,825073494215641955039327,2417851639229258349412352,false,105⟩,
  ⟨358497,531441,44,1631024040625394738176778,2417851639229258349412352,false,105⟩,
  ⟨63252,1594323,45,5995273540468196519741,151115727451828646838272,false,104⟩,
  ⟨594693,1594323,46,56367182691077745465832,151115727451828646838272,false,104⟩,
  ⟨1126134,1594323,47,213478183683374588823848,302231454903657293676544,true,97⟩,
  ⟨240399,531441,48,1093723676352226216085144,2417851639229258349412352,false,105⟩,
  ⟨417546,531441,49,1899674222761978999222595,2417851639229258349412352,false,105⟩,
  ⟨122301,531441,50,1112846624158115387987028,4835703278458516698824704,false,113⟩,
  ⟨299448,531441,51,41576350661889968174,73786976294838206464,false,97⟩,
  ⟨476595,1594323,52,722774801632854420089470,2417851639229258349412352,false,105⟩,
  ⟨1008036,1594323,53,191090668505325900403364,302231454903657293676544,false,104⟩,
  ⟨1539477,1594323,13,1167337947226179993182186,1208925819614629174706176,false,107⟩,
  ⟨23886,177147,54,159188977321412000366,1180591620717411303424,false,103⟩,
  ⟨82935,177147,13,36223026302848145916438154,77371252455336267181195264,false,113⟩,
  ⟨141984,177147,55,30280001849589958484786,37778931862957161709568,true,103⟩,
  ⟨43569,177147,1,290365824067791034080,1180591620717411303424,false,93⟩,
  ⟨102618,177147,24,44819832131218842269904294,77371252455336267181195264,false,112⟩,
  ⟨161667,177147,28,1103285150255170802036085,1208925819614629174706176,false,112⟩,
  ⟨10764,177147,56,1147803938514548979590,18889465931478580854784,false,104⟩,
  ⟨69813,177147,57,7444292582340742597851,18889465931478580854784,true,103⟩,
  ⟨128862,531441,19,293136666158227972610412,1208925819614629174706176,false,106⟩,
  ⟨306009,531441,58,5568895514904834913433074,9671406556917033397649408,false,118⟩,
  ⟨483156,531441,59,8792697700543846045982877,9671406556917033397649408,true,115⟩,
  ⟨30447,59049,60,4869950229684920278516,9444732965739290427392,true,95⟩,
  ⟨50130,177147,61,2736877073612123165916745,9671406556917033397649408,false,118⟩,
  ⟨109179,177147,62,11641951678224871676692,18889465931478580854784,true,103⟩,
  ⟨168228,531441,60,191343363435211363146176,604462909807314587353088,true,101⟩,
  ⟨345375,531441,63,12275968751176548716579,18889465931478580854784,true,103⟩,
  ⟨522522,1594323,25,3245772180903732591082970083,9903520314283042199192993792,true,118⟩,
  ⟨1053963,1594323,64,1636736404749519997703494180,2475880078570760549798248448,false,123⟩,
  ⟨1585404,1594323,65,307753720534138355954529964,309485009821345068724781056,false,117⟩,
  ⟨17325,531441,66,615804595942856830909,18889465931478580854784,false,109⟩,
  ⟨194472,1594323,16,37750337480125374186408851,309485009821345068724781056,true,123⟩,
  ⟨725913,1594323,67,8600586390415877101318,18889465931478580854784,false,109⟩,
  ⟨1257354,1594323,68,238353200547873131513277,302231454903657293676544,false,112⟩,
  ⟨371619,531441,69,6604390941797622033716,9444732965739290427392,true,95⟩,
  ⟨76374,177147,70,33357424360057913798623035,77371252455336267181195264,false,115⟩,
  ⟨135423,177147,26,28880782150961915458498,37778931862957161709568,false,101⟩,
  ⟨37008,59049,19,184980156364248517132,295147905179352825856,false,94⟩,
  ⟨56691,177147,13,12380309265843608722578383,38685626227668133590597632,false,112⟩,
  ⟨115740,177147,28,25275518008399653252777593,38685626227668133590597632,false,117⟩,
  ⟨174789,177147,70,305365814007645582263813820,309485009821345068724781056,false,117⟩,
  ⟨6390,177147,71,2661708485567192594,73786976294838206464,false,91⟩,
  ⟨65439,177147,65,893169410064818550070376,2417851639229258349412352,false,110⟩,
  ⟨124488,177147,72,51853026015459330237,73786976294838206464,false,91⟩,
  ⟨26073,177147,73,10860261407215882201,73786976294838206464,false,91⟩,
  ⟨85122,177147,74,35455920172161951022,73786976294838206464,false,91⟩,
  ⟨144171,177147,75,7686602103949826540053,9444732965739290427392,true,104⟩,
  ⟨45756,177147,76,2439528234094665191502,9444732965739290427392,true,104⟩,
  ⟨104805,4782969,77,3311272625782377481856,151115727451828646838272,false,106⟩,
  ⟨1699128,4782969,78,53683181776391926427947,151115727451828646838272,false,106⟩,
  ⟨3293451,4782969,70,104055090927001475374037,151115727451828646838272,false,106⟩,
  ⟨636246,1594323,79,241222908111826725566640,604462909807314587353088,false,110⟩,
  ⟨1167687,4782969,68,147570181571421640450330,604462909807314587353088,false,113⟩,
  ⟨2762010,4782969,80,89358801452508118076082375,154742504910672534362390528,false,119⟩,
  ⟨4356333,4782969,81,70469818211366148098439679,77371252455336267181195264,true,114⟩,
  ⟨281952,531441,13,5010835173915684142674,9444732965739290427392,false,100⟩,
  ⟨459099,531441,82,32636317983315123807222,37778931862957161709568,false,124⟩,
  ⟨163854,177147,83,1092002109740107351220,1180591620717411303424,false,97⟩,
  ⟨12951,1594323,64,1287192025259198386557217530,158456325028528675187087900672,false,129⟩,
  ⟨544392,1594323,84,103198942250764382900721,302231454903657293676544,false,112⟩,
  ⟨1075833,1594323,85,13052336675326942770745778,19342813113834066795298816,false,111⟩,
  ⟨190098,1594323,86,4398974208571571977,36893488147419103232,false,99⟩,
  ⟨721539,4782969,13,373501173808708036011202674,2475880078570760549798248448,false,118⟩,
  ⟨2315862,4782969,13,1198794533332294885943956318,2475880078570760549798248448,false,118⟩,
  ⟨3910185,4782969,87,30161259961960937617,36893488147419103232,false,98⟩,
  ⟨1252980,4782969,70,5313322682913344055886843759424,20282409603651670423947251286016,false,133⟩,
  ⟨2847303,4782969,78,12074125884130567530535927521430,20282409603651670423947251286016,false,133⟩,
  ⟨4441626,4782969,88,34260536422785282420,36893488147419103232,false,99⟩,
  ⟨367245,1594323,19,142576987102599885352947744,618970019642690137449562112,false,115⟩,
  ⟨898686,4782969,34,908594601519522390198265,4835703278458516698824704,false,108⟩,
  ⟨2493009,4782969,26,78765490448094623639786,151115727451828646838272,false,103⟩,
  ⟨4087332,4782969,16,16529587148634134090992290,19342813113834066795298816,true,119⟩,
  ⟨1430127,1594323,89,2118010203797887078549,2361183241434822606848,false,103⟩,
  ⟨72000,1594323,90,6824440769284814609391,151115727451828646838272,false,106⟩,
  ⟨603441,1594323,91,3660566394873239267550831,9671406556917033397649408,false,106⟩,
  ⟨1134882,1594323,92,107568259070503912501572,151115727451828646838272,false,106⟩,
  ⟨249147,531441,93,1133523703335423884388212,2417851639229258349412352,false,106⟩,
  ⟨426294,531441,94,60608570304536770860176,75557863725914323419136,false,104⟩,
  ⟨131049,531441,95,2328997418211935008971,9444732965739290427392,false,104⟩,
  ⟨308196,1594323,96,7131825182454468513,36893488147419103232,false,104⟩,
  ⟨839637,1594323,97,79583865097943051975966,151115727451828646838272,false,109⟩,
  ⟨1371078,4782969,98,10575827982466845778,36893488147419103232,false,97⟩,
  ⟨2965401,4782969,99,22873657364939880188,36893488147419103232,false,90⟩,
  ⟨4559724,4782969,100,36879976887655244339080567,38685626227668133590597632,false,116⟩,
  ⟨485343,531441,101,69003888496305029017857,75557863725914323419136,false,107⟩,
  ⟨32634,59049,102,5345029278046137379928100,9671406556917033397649408,false,123⟩,
  ⟨52317,177147,103,348666644843959493508,1180591620717411303424,false,103⟩,
  ⟨111366,1594323,104,10308294237265230480,147573952589676412928,false,89⟩,
  ⟨642807,1594323,105,59499611767157368123,147573952589676412928,false,89⟩,
  ⟨1174248,4782969,13,18995116646430497093117722,77371252455336267181195264,false,113⟩,
  ⟨2768571,4782969,80,2799095883221411634594759,4835703278458516698824704,false,114⟩,
  ⟨4362894,4782969,85,70575951616654675213914027,77371252455336267181195264,false,113⟩,
  ⟨288513,4782969,16,583388366559917063000863,9671406556917033397649408,true,118⟩,
  ⟨1882836,4782969,16,1903595276099464097775369,4835703278458516698824704,true,117⟩,
  ⟨3477159,4782969,88,219718523057435604003141,302231454903657293676544,false,112⟩,
  ⟨819954,4782969,25,3315978190212508214368410,19342813113834066795298816,true,109⟩,
  ⟨2414277,4782969,106,38138994380822384685421,75557863725914323419136,false,104⟩,
  ⟨4008600,4782969,107,506599591649017273267737,604462909807314587353088,true,98⟩,
  ⟨1351395,1594323,13,1024721183869721681762802,1208925819614629174706176,false,107⟩,
  ⟨465660,531441,80,66205449099048942965298,75557863725914323419136,false,108⟩,
  ⟨170415,531441,108,5915248569386633831,18446744073709551616,false,94⟩,
  ⟨347562,531441,109,98829625431024853299870,151115727451828646838272,false,112⟩,
  ⟨524709,531441,13,1193612276653075217967687,1208925819614629174706176,false,107⟩,
  ⟨19512,531441,110,22193248756621272858067,604462909807314587353088,false,105⟩,
  ⟨196659,531441,111,223680885359059468642429,604462909807314587353088,false,105⟩,
  ⟨373806,531441,1,6802696351383962630828708,9671406556917033397649408,false,106⟩,
  ⟨78561,1594323,112,7446316190897278176626,151115727451828646838272,true,106⟩,
  ⟨610002,4782969,25,4933821895808582581138531,38685626227668133590597632,true,110⟩,
  ⟨2204325,4782969,113,139289301862223649307325,302231454903657293676544,true,97⟩,
  ⟨3798648,4782969,61,120016560081721373599753,151115727451828646838272,false,112⟩,
  ⟨1141443,4782969,78,9232224809993930757871514,38685626227668133590597632,false,114⟩,
  ⟨2735766,4782969,13,11329245978905587347492274910,19807040628566084398385987584,false,121⟩,
  ⟨4330089,4782969,77,35022642295106019818269935,38685626227668133590597632,false,114⟩,
  ⟨255708,531441,114,145421715446602766951937,302231454903657293676544,false,119⟩,
  ⟨432855,1594323,25,84024502185923196533460314,309485009821345068724781056,true,113⟩,
  ⟨964296,1594323,115,178514644743320038580,295147905179352825856,false,101⟩,
  ⟨1495737,1594323,116,2322782736534559272133187123,2475880078570760549798248448,false,118⟩,
  ⟨137610,177147,117,917099647411601972935,1180591620717411303424,false,98⟩,
  ⟨39195,531441,77,178323055738679845114204,2417851639229258349412352,false,110⟩,
  ⟨216342,531441,78,984273602148432628251655,2417851639229258349412352,false,110⟩,
  ⟨393489,531441,70,1790224148558185411389105,2417851639229258349412352,false,110⟩,
  ⟨98244,177147,36,83807482101612019904992,151115727451828646838272,false,104⟩,
  ⟨157293,1594323,66,954164560015797822941079,9671406556917033397649408,false,118⟩,
  ⟨688734,1594323,16,33423733965238471643927455,77371252455336267181195264,true,121⟩,
  ⟨1220175,4782969,16,631617615470405980846142867,2475880078570760549798248448,true,126⟩,
  ⟨2814498,4782969,10,45528467968562275961840380,77371252455336267181195264,false,118⟩,
  ⟨4408821,4782969,59,71318885453674365022238262,77371252455336267181195264,true,118⟩,
  ⟨334440,531441,100,6086295865686404601373041,9671406556917033397649408,false,114⟩,
  ⟨511587,531441,50,9310098051325415733922844,9671406556917033397649408,false,114⟩,
  ⟨58878,59049,34,2468718641211260302505282809,2475880078570760549798248448,false,117⟩,
  ⟨262,6561,17,188723254216154242894,4722366482869645213696,false,104⟩,
  ⟨2449,6561,13,7220614820547390044001102,19342813113834066795298816,false,111⟩,
  ⟨4636,19683,68,17797160406022672277469,75557863725914323419136,false,110⟩,
  ⟨11197,531441,13,397991805382661543986,18889465931478580854784,false,101⟩,
  ⟨188344,531441,16,6694480449208855162246,18889465931478580854784,true,109⟩,
  ⟨365491,531441,25,1743618356185384871689084746211,2535301200456458802993406410752,true,126⟩,
  ⟨70246,531441,118,19506416822849422526,147573952589676412928,false,100⟩,
  ⟨247393,4782969,119,16007732332591185376903314,309485009821345068724781056,false,122⟩,
  ⟨1841716,4782969,13,1906710436368632665895952202,4951760157141521099596496896,false,119⟩,
  ⟨3436039,4782969,50,868480750833937101015979,1208925819614629174706176,false,111⟩,
  ⟨778834,1594323,116,9449054183638869523268958,19342813113834066795298816,false,111⟩,
  ⟨1310275,1594323,16,254346536878670268613897289,309485009821345068724781056,true,123⟩,
  ⟨424540,1594323,77,643831408681690168316974,2417851639229258349412352,false,110⟩,
  ⟨955981,1594323,78,1449781955091442951454425,2417851639229258349412352,false,110⟩,
  ⟨1487422,1594323,70,2255732501501195734591875,2417851639229258349412352,false,110⟩,
  ⟨129295,177147,120,26927641999610101305,36893488147419103232,false,96⟩,
  ⟨30880,177147,34,421479035403526293936557,2417851639229258349412352,false,107⟩,
  ⟨89929,531441,34,799107800659686899136,4722366482869645213696,false,98⟩,
  ⟨267076,4782969,50,17281333196053510762602035,309485009821345068724781056,false,119⟩,
  ⟨1861399,4782969,65,481772012546007468016778779,1237940039285380274899124224,false,119⟩,
  ⟨3455722,4782969,24,7155349538462407143865259946,9903520314283042199192993792,false,119⟩,
  ⟨798517,1594323,31,4843927172769027766543740,9671406556917033397649408,false,110⟩,
  ⟨1329958,1594323,20,64541834867264311192748346,77371252455336267181195264,false,120⟩,
  ⟨444223,531441,98,1010522143378632629316405,1208925819614629174706176,false,112⟩,
  ⟨148978,1594323,116,462706944733418805523675725,4951760157141521099596496896,false,119⟩,
  ⟨680419,4782969,13,704431221260197501796391034,4951760157141521099596496896,false,119⟩,
  ⟨2274742,4782969,25,588754485076842800415471843,1237940039285380274899124224,true,115⟩,
  ⟨3869065,4782969,68,4005604659354544901527388749,4951760157141521099596496896,false,126⟩,
  ⟨1211860,1594323,13,470485047853470775656832978,618970019642690137449562112,false,116⟩,
  ⟨326125,1594323,67,3863916464802335251409,18889465931478580854784,false,109⟩,
  ⟨857566,4782969,121,3386801702876176289890,18889465931478580854784,false,108⟩,
  ⟨2451889,4782969,13,1239461164377903348243390,2417851639229258349412352,false,108⟩,
  ⟨4046212,4782969,81,261812698980819984816748656,309485009821345068724781056,false,116⟩,
  ⟨1389007,1594323,122,16456893752454722487931,18889465931478580854784,false,107⟩,
  ⟨503272,531441,13,36635111502301592314859380,38685626227668133590597632,true,112⟩,
  ⟨50563,531441,37,3594423008021409140533,37778931862957161709568,false,105⟩,
  ⟨227710,531441,88,8093700147836898188527,18889465931478580854784,false,108⟩,
  ⟨404857,1594323,61,4796729597221030602262,18889465931478580854784,false,109⟩,
  ⟨936298,4782969,65,484670100430180591010858205,2475880078570760549798248448,false,120⟩,
  ⟨2530621,4782969,16,1309963459953767440943608761,2475880078570760549798248448,true,126⟩,
  ⟨4124944,4782969,66,2085211737770853799683943,2417851639229258349412352,false,116⟩,
  ⟨1467739,1594323,18,139117655078987342710285,151115727451828646838272,true,102⟩,
  ⟨109612,1594323,77,2659697358133090378879311,38685626227668133590597632,false,114⟩,
  ⟨641053,1594323,86,7595168994477116654823,18889465931478580854784,false,108⟩,
  ⟨1172494,1594323,70,28450114843245179439277732,38685626227668133590597632,false,114⟩,
  ⟨286759,1594323,13,27180079188743900607862,151115727451828646838272,false,104⟩,
  ⟨818200,1594323,13,317652944237991729372991454,618970019642690137449562112,false,116⟩,
  ⟨1349641,1594323,68,2046782359839407976000696,2417851639229258349412352,false,115⟩,
  ⟨463906,531441,37,4221188694938920024629688,4835703278458516698824704,true,112⟩,
  ⟨168661,4782969,28,21315095466292741863492,604462909807314587353088,false,111⟩,
  ⟨1762984,4782969,16,222802732068730937647855,604462909807314587353088,true,114⟩,
  ⟨3357307,4782969,85,106072592167792283358053,151115727451828646838272,false,104⟩,
  ⟨700102,1594323,13,33975414144168501935979770,77371252455336267181195264,false,113⟩,
  ⟨1231543,4782969,16,10200035264730554196715229135,39614081257132168796771975168,true,130⟩,
  ⟨2825866,4782969,68,5714045170192369090732199,9671406556917033397649408,false,117⟩,
  ⟨4420189,4782969,24,558615459739461263955126,604462909807314587353088,false,105⟩,
  ⟨345808,531441,123,393323495799072872555784,604462909807314587353088,false,113⟩,
  ⟨522955,531441,19,19490771186532714687370466984,19807040628566084398385987584,false,120⟩,
  ⟨17758,59049,58,22723023185544073741186,75557863725914323419136,false,111⟩,
  ⟨37441,59049,16,1533087288347163142855489,2417851639229258349412352,true,116⟩,
  ⟨57124,177147,123,24949736904073769877257960,77371252455336267181195264,false,120⟩,
  ⟨116173,177147,25,24775466010344657684402,37778931862957161709568,false,100⟩,
  ⟨175222,531441,22,797193457023936958313071,2417851639229258349412352,false,115⟩,
  ⟨352369,1594323,19,8550101351646345287736080,38685626227668133590597632,false,111⟩,
  ⟨883810,4782969,68,57187493584539706181160909,309485009821345068724781056,false,122⟩,
  ⟨2478133,4782969,124,641396654099952249691015875,1237940039285380274899124224,false,119⟩,
  ⟨4072456,4782969,77,16469427091589776166521629,19342813113834066795298816,false,113⟩,
  ⟨1415251,1594323,25,1098896602776269899140303203,1237940039285380274899124224,true,115⟩,
  ⟨529516,531441,85,1233456409519842572589041604,1237940039285380274899124224,false,117⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover2016_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.split (.split (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.leaf 4) (.leaf 5)) (.split (.split (.leaf 6) (.leaf 7) (.leaf 8)) (.leaf 9) (.leaf 10)) (.split (.leaf 11) (.leaf 12) (.leaf 13))) (.leaf 14)) (.split (.split (.split (.leaf 15) (.split (.split (.leaf 16) (.leaf 17) (.leaf 18)) (.leaf 19) (.leaf 20)) (.leaf 21)) (.split (.leaf 22) (.split (.split (.leaf 23) (.leaf 24) (.leaf 25)) (.leaf 26) (.leaf 27)) (.split (.leaf 28) (.split (.leaf 29) (.leaf 30) (.leaf 31)) (.split (.leaf 32) (.leaf 33) (.leaf 34)))) (.leaf 35)) (.split (.leaf 36) (.split (.leaf 37) (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.leaf 41)) (.leaf 42)) (.split (.leaf 43) (.leaf 44) (.leaf 45))) (.split (.leaf 46) (.split (.leaf 47) (.split (.leaf 48) (.leaf 49) (.leaf 50)) (.leaf 51)) (.leaf 52))) (.split (.split (.split (.split (.split (.leaf 53) (.leaf 54) (.leaf 55)) (.leaf 56) (.leaf 57)) (.split (.split (.leaf 58) (.leaf 59) (.leaf 60)) (.leaf 61) (.leaf 62)) (.split (.leaf 63) (.leaf 64) (.split (.leaf 65) (.leaf 66) (.leaf 67)))) (.split (.leaf 68) (.leaf 69) (.leaf 70)) (.split (.leaf 71) (.leaf 72) (.leaf 73))) (.split (.split (.leaf 74) (.leaf 75) (.split (.leaf 76) (.leaf 77) (.leaf 78))) (.leaf 79) (.split (.leaf 80) (.leaf 81) (.split (.leaf 82) (.leaf 83) (.split (.leaf 84) (.leaf 85) (.leaf 86))))) (.split (.split (.split (.leaf 87) (.split (.leaf 88) (.leaf 89) (.leaf 90)) (.leaf 91)) (.leaf 92) (.leaf 93)) (.leaf 94) (.split (.leaf 95) (.leaf 96) (.leaf 97)))) (.split (.split (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.split (.leaf 104) (.split (.split (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.leaf 108) (.split (.leaf 109) (.leaf 110) (.leaf 111))) (.leaf 112) (.leaf 113)) (.leaf 114))) (.split (.split (.split (.split (.leaf 115) (.leaf 116) (.leaf 117)) (.split (.leaf 118) (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.split (.leaf 122) (.leaf 123) (.leaf 124))) (.split (.leaf 125) (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.leaf 129))) (.split (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133) (.leaf 134)) (.split (.leaf 135) (.split (.leaf 136) (.leaf 137) (.split (.leaf 138) (.leaf 139) (.leaf 140))) (.leaf 141))) (.leaf 142) (.split (.leaf 143) (.split (.split (.leaf 144) (.leaf 145) (.split (.leaf 146) (.leaf 147) (.leaf 148))) (.split (.split (.leaf 149) (.leaf 150) (.leaf 151)) (.split (.leaf 152) (.leaf 153) (.leaf 154)) (.leaf 155)) (.leaf 156)) (.split (.leaf 157) (.leaf 158) (.leaf 159)))) (.split (.split (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.split (.split (.leaf 163) (.split (.leaf 164) (.leaf 165) (.leaf 166)) (.split (.leaf 167) (.leaf 168) (.leaf 169))) (.leaf 170) (.split (.leaf 171) (.leaf 172) (.leaf 173))) (.leaf 174)) (.split (.split (.leaf 175) (.leaf 176) (.leaf 177)) (.leaf 178) (.split (.split (.leaf 179) (.leaf 180) (.split (.leaf 181) (.leaf 182) (.leaf 183))) (.leaf 184) (.leaf 185))) (.leaf 186))))
theorem sector2016_2187 : Span 2016 2187 := section_paid cover2016_2187 paths (by decide +kernel)
private def cover262_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 187) (.leaf 188) (.split (.leaf 189) (.split (.split (.split (.leaf 190) (.leaf 191) (.leaf 192)) (.split (.leaf 193) (.split (.split (.leaf 194) (.leaf 195) (.leaf 196)) (.leaf 197) (.leaf 198)) (.split (.leaf 199) (.leaf 200) (.leaf 201))) (.leaf 202)) (.split (.leaf 203) (.split (.leaf 204) (.split (.split (.leaf 205) (.leaf 206) (.leaf 207)) (.leaf 208) (.leaf 209)) (.leaf 210)) (.split (.split (.leaf 211) (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.leaf 215)) (.split (.leaf 216) (.split (.leaf 217) (.leaf 218) (.leaf 219)) (.leaf 220)) (.leaf 221))) (.split (.split (.leaf 222) (.leaf 223) (.split (.leaf 224) (.split (.leaf 225) (.leaf 226) (.leaf 227)) (.leaf 228))) (.split (.split (.leaf 229) (.leaf 230) (.leaf 231)) (.split (.leaf 232) (.leaf 233) (.leaf 234)) (.leaf 235)) (.split (.split (.split (.leaf 236) (.leaf 237) (.leaf 238)) (.leaf 239) (.split (.leaf 240) (.leaf 241) (.leaf 242))) (.leaf 243) (.leaf 244)))) (.split (.leaf 245) (.leaf 246) (.split (.leaf 247) (.leaf 248) (.split (.leaf 249) (.split (.leaf 250) (.split (.leaf 251) (.leaf 252) (.leaf 253)) (.leaf 254)) (.leaf 255))))))
theorem sector262_2187 : Span 262 2187 := section_paid cover262_2187 paths (by decide +kernel)
#print axioms sector2016_2187
end CollatzConjecture.Row314Shared32DirectPage0412
