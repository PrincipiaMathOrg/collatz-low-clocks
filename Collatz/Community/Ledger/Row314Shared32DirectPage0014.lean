import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry3
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C77
import Collatz.Community.Ledger.Row314Common34C83
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34C86
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common34F28
import Collatz.Community.Ledger.Row314Common34F44
import Collatz.Community.Ledger.Row314Common34F47
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet053
import Collatz.Community.Ledger.Row314Exact30PositiveWallet000
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314Shared32DirectPage0014
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(59003424396082,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet103 k⟩
private def p1 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p2 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p3 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p4 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p5 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p6 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p7 : Price := ⟨(2703173266,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry468 k⟩
private def p8 : Price := ⟨(3952834642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry423 k⟩
private def p9 : Price := ⟨(4515112594,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry467 k⟩
private def p10 : Price := ⟨(9593603218,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2488 k⟩
private def p11 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p12 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p13 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p14 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p15 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p16 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p17 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p18 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p19 : Price := ⟨(8399816722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry3.carry427 k⟩
private def p20 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p21 : Price := ⟨(1152059410,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2768 k⟩
private def p22 : Price := ⟨(19029218770,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2672 k⟩
private def p23 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p24 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p25 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p26 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p27 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p28 : Price := ⟨(1926653842,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry28 k⟩
private def p29 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p30 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p31 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p32 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p33 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p34 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p35 : Price := ⟨(8565434002,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry685 k⟩
private def p36 : Price := ⟨(6753494674,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry265 k⟩
private def p37 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p38 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p39 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p40 : Price := ⟨(3240576658,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry280 k⟩
private def p41 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p42 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p43 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p44 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p45 : Price := ⟨(1782129106,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry477 k⟩
private def p46 : Price := ⟨(4043730322,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry413 k⟩
private def p47 : Price := ⟨(1297148626,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry114 k⟩
private def p48 : Price := ⟨(12614730130,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry370 k⟩
private def p49 : Price := ⟨(12283493266,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry871 k⟩
private def p50 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p51 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p52 : Price := ⟨(8091805330,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry526 k⟩
private def p53 : Price := ⟨(36168500530,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet716 k⟩
private def p54 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p55 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p56 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p57 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p58 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p59 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p60 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p61 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p62 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p63 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p64 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p65 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p66 : Price := ⟨(2946075346,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry965 k⟩
private def p67 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p68 : Price := ⟨(300535418674,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet311 k⟩
private def p69 : Price := ⟨(229272838225714,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet814 k⟩
private def p70 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p71 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p72 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p73 : Price := ⟨(28947876470578,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet130 k⟩
private def p74 : Price := ⟨(7415350930,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry255 k⟩
private def p75 : Price := ⟨(3791472274,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry106 k⟩
private def p76 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p77 : Price := ⟨(604917605170,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray8 k⟩
private def p78 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p79 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p80 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p81 : Price := ⟨(272256171058,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1521 k⟩
private def p82 : Price := ⟨(45051922,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry593 k⟩
private def p83 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p84 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p85 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p86 : Price := ⟨(64611458866,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet101 k⟩
private def p87 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p88 : Price := ⟨(85462930,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry38 k⟩
private def p89 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p90 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p91 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p92 : Price := ⟨(688957673266,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1426 k⟩
private def p93 : Price := ⟨(47558585746,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry629 k⟩
private def p94 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p95 : Price := ⟨(71060155282,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry195 k⟩
private def p96 : Price := ⟨(109714860946,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry278 k⟩
private def p97 : Price := ⟨(477765010,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry215 k⟩
private def p98 : Price := ⟨(494380306,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry84 k⟩
private def p99 : Price := ⟨(859970962,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry337 k⟩
private def p100 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p101 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p102 : Price := ⟨(53022713324338,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet249 k⟩
private def p103 : Price := ⟨(8516425618,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2699 k⟩
private def p104 : Price := ⟨(37025155378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet542 k⟩
private def p105 : Price := ⟨(1655142419321650,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet166 k⟩
private def p106 : Price := ⟨(10867295890,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry123 k⟩
private def p107 : Price := ⟨(3619538578,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry4 k⟩
private def p108 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p109 : Price := ⟨(1203619474,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry184 k⟩
private def p110 : Price := ⟨(4827498130,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry120 k⟩
private def p111 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p112 : Price := ⟨(110486753074,173946175488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet927 k⟩
private def p113 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p114 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p115 : Price := ⟨(4989020050,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry316 k⟩
private def p116 : Price := ⟨(4718786194,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry491 k⟩
private def p117 : Price := ⟨(132813766450,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet289 k⟩
private def p118 : Price := ⟨(937832493106,1043677052928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet273 k⟩
private def p119 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p120 : Price := ⟨(4643622802,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry253 k⟩
private def p121 : Price := ⟨(80683943986,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet134 k⟩
private def p122 : Price := ⟨(134030199250,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry266 k⟩
private def p123 : Price := ⟨(114702846418,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry163 k⟩
private def p124 : Price := ⟨(95375493586,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry263 k⟩
private def p125 : Price := ⟨(3705543442,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry160 k⟩
private def p126 : Price := ⟨(2246017254706,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1273 k⟩
private def p127 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p128 : Price := ⟨(16222627090,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry155 k⟩
private def p129 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p130 : Price := ⟨(2137886281522,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet122 k⟩
private def p131 : Price := ⟨(3138391954,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry317 k⟩
private def p132 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p133 : Price := ⟨(14408894098,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry673 k⟩
private def p134 : Price := ⟨(1619003026,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry432 k⟩
private def p135 : Price := ⟨(4745217682,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry438 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135]
private def entries : Array Entry := #[
  ⟨1491,59049,0,62524970379574149119583070,2475880078570760549798248448,false,134⟩,
  ⟨21174,1594323,1,32111484733187246782855,2417851639229258349412352,true,107⟩,
  ⟨552615,4782969,2,8729812824405625311669,75557863725914323419136,false,111⟩,
  ⟨2146938,4782969,3,33915767399710399784715,75557863725914323419136,false,107⟩,
  ⟨3741261,4782969,4,15130040825603884609986695,19342813113834066795298816,false,116⟩,
  ⟨1084056,1594323,5,1644012577552692813057757,2417851639229258349412352,true,107⟩,
  ⟨198321,531441,6,112785625076164315435751,302231454903657293676544,true,111⟩,
  ⟨375468,1594323,7,569411849006355768874489,2417851639229258349412352,true,107⟩,
  ⟨906909,1594323,8,171920299427013569001490,302231454903657293676544,false,104⟩,
  ⟨1438350,1594323,9,2181312941825861335149390,2417851639229258349412352,true,107⟩,
  ⟨80223,177147,10,1069290926766052738460,2361183241434822606848,false,101⟩,
  ⟨139272,177147,11,15207235643345526298564883,19342813113834066795298816,true,119⟩,
  ⟨40857,177147,12,8713336636488585657680,37778931862957161709568,false,101⟩,
  ⟨99906,531441,13,227267348524170377538126,1208925819614629174706176,false,106⟩,
  ⟨277053,1594323,14,53780703720878657630452574,309485009821345068724781056,false,115⟩,
  ⟨808494,1594323,15,613056147114558647937684,1208925819614629174706176,false,112⟩,
  ⟨1339935,4782969,16,1354708560425913386008549,4835703278458516698824704,false,116⟩,
  ⟨2934258,4782969,14,1518904142461654503569123166,2475880078570760549798248448,false,118⟩,
  ⟨4528581,4782969,17,2289255373032462259279176,2417851639229258349412352,false,112⟩,
  ⟨454200,1594323,14,5510495439647590190269932,19342813113834066795298816,false,111⟩,
  ⟨985641,1594323,14,23916199621851224910738202,38685626227668133590597632,false,112⟩,
  ⟨1517082,1594323,18,1150356511387727170029293,1208925819614629174706176,false,114⟩,
  ⟨158955,1594323,19,15066351649685937835877,151115727451828646838272,false,104⟩,
  ⟨690396,1594323,20,8179782600036935847746,18889465931478580854784,false,99⟩,
  ⟨1221837,1594323,21,115810169950905035728059,151115727451828646838272,false,104⟩,
  ⟨336102,1594323,22,31856988033222454151241,151115727451828646838272,true,108⟩,
  ⟨867543,1594323,23,10278612147979000387166,18889465931478580854784,false,99⟩,
  ⟨1398984,1594323,24,16575100791805194005427,18889465931478580854784,false,99⟩,
  ⟨513249,531441,25,72971436625138455699906,75557863725914323419136,false,102⟩,
  ⟨8052,177147,26,109903241174295713681831,2417851639229258349412352,false,106⟩,
  ⟨67101,177147,27,457926893792024248409637,1208925819614629174706176,false,104⟩,
  ⟨126150,531441,28,35870923624870859999098,151115727451828646838272,false,106⟩,
  ⟨303297,1594323,29,229980887401281090520504,1208925819614629174706176,true,110⟩,
  ⟨834738,4782969,30,6751532379799013142285084,38685626227668133590597632,false,112⟩,
  ⟨2429061,4782969,11,613960660073595552265129,1208925819614629174706176,true,115⟩,
  ⟨4023384,4782969,29,4067743733113887775335408,4835703278458516698824704,true,112⟩,
  ⟨1366179,1594323,18,517965716905516936828977,604462909807314587353088,false,113⟩,
  ⟨480444,1594323,11,93262330488210744587113363,309485009821345068724781056,true,123⟩,
  ⟨1011885,4782969,15,65474666809553033609569016,309485009821345068724781056,false,120⟩,
  ⟨2606208,4782969,14,84318168375000694925581396,154742504910672534362390528,false,114⟩,
  ⟨4200531,4782969,31,135899003345224873046378105,154742504910672534362390528,false,119⟩,
  ⟨1543326,1594323,31,73141032804957875261302,75557863725914323419136,false,108⟩,
  ⟨27735,177147,32,189276711655439987363820,1208925819614629174706176,false,104⟩,
  ⟨86784,177147,33,592251984860316378932545,1208925819614629174706176,false,104⟩,
  ⟨145833,531441,34,5307878709681028109340108,19342813113834066795298816,false,123⟩,
  ⟨322980,531441,35,22959927892498145262576,37778931862957161709568,false,101⟩,
  ⟨500127,531441,36,35552905180150532499099,37778931862957161709568,false,101⟩,
  ⟨47418,177147,37,662736491978203377431967420,2475880078570760549798248448,false,126⟩,
  ⟨106467,531441,38,1847781056540447258,9223372036854775808,false,81⟩,
  ⟨283614,531441,39,4922238402158705861,9223372036854775808,false,81⟩,
  ⟨460761,531441,40,1048142905052622286289268,1208925819614629174706176,false,104⟩,
  ⟨165516,531441,41,376517449711161633674726,1208925819614629174706176,true,105⟩,
  ⟨342663,531441,42,779492722916038025243451,1208925819614629174706176,true,105⟩,
  ⟨519810,531441,15,295616999030228604203043,302231454903657293676544,false,110⟩,
  ⟨14613,177147,43,797813207545961869454968,9671406556917033397649408,false,112⟩,
  ⟨73662,177147,41,2010807696592486501002422,4835703278458516698824704,true,107⟩,
  ⟨132711,531441,44,2358534368106765668799,9444732965739290427392,true,101⟩,
  ⟨309858,531441,45,88108459040317799646895,151115727451828646838272,false,105⟩,
  ⟨487005,531441,46,2163755752983239821765,2361183241434822606848,false,101⟩,
  ⟨34296,531441,47,9752155917147390175199,151115727451828646838272,false,105⟩,
  ⟨211443,531441,38,939438516683702173769,2361183241434822606848,false,89⟩,
  ⟨388590,531441,48,110495974218366488067380,151115727451828646838272,false,106⟩,
  ⟨93345,177147,49,9953547112756464933961,18889465931478580854784,false,107⟩,
  ⟨152394,1594323,31,462223239298351176596551,4835703278458516698824704,false,114⟩,
  ⟨683835,4782969,14,11327484352472988291735292010,79228162514264337593543950336,false,123⟩,
  ⟨2278158,4782969,50,36852413923073991689046172,77371252455336267181195264,false,115⟩,
  ⟨3872481,4782969,51,62642831408186080749444593,77371252455336267181195264,false,121⟩,
  ⟨1215276,1594323,52,230376589058585144321644,302231454903657293676544,false,105⟩,
  ⟨329541,531441,53,93705337834829971752016,151115727451828646838272,false,109⟩,
  ⟨506688,531441,14,18009655873179940087262,18889465931478580854784,false,101⟩,
  ⟨53979,4782969,54,426362075323876730008,37778931862957161709568,false,107⟩,
  ⟨1648302,4782969,54,6357099298328253889,18446744073709551616,true,96⟩,
  ⟨3242625,4782969,54,102449266602514604812216,151115727451828646838272,false,109⟩,
  ⟨585420,4782969,14,303039851476287868688780372,2475880078570760549798248448,false,118⟩,
  ⟨2179743,4782969,55,275471975341766288725959,604462909807314587353088,false,108⟩,
  ⟨3774066,4782969,56,476959611944204484510322,604462909807314587353088,false,108⟩,
  ⟨1116861,1594323,11,867206456976225227999545407,1237940039285380274899124224,true,125⟩,
  ⟨231126,129140163,57,8862320528719482455419811,4951760157141521099596496896,true,122⟩,
  ⟨43277847,129140163,58,103715564973493323895057429,309485009821345068724781056,true,120⟩,
  ⟨86324568,129140163,59,6464913591060677504270347,9671406556917033397649408,false,110⟩,
  ⟨14580033,43046721,31,26834778890133314355708129817,79228162514264337593543950336,false,128⟩,
  ⟨28928940,43046721,16,13311041598722023388389029490,19807040628566084398385987584,false,128⟩,
  ⟨5014095,14348907,11,108146725237853065122767378,309485009821345068724781056,true,123⟩,
  ⟨9797064,43046721,11,144253197775053770318070512363,633825300114114700748351602688,true,134⟩,
  ⟨24145971,43046721,60,10849862604159301876857128,19342813113834066795298816,true,106⟩,
  ⟨38494878,129140163,29,92253157202332395423769245,309485009821345068724781056,true,118⟩,
  ⟨81541599,129140163,44,48853706785695187916340710,77371252455336267181195264,false,114⟩,
  ⟨124588320,129140163,61,298576497083229107906956615,309485009821345068724781056,false,120⟩,
  ⟨1825449,4782969,43,7382302239541405180319677,19342813113834066795298816,false,113⟩,
  ⟨3419772,4782969,62,55319626443277709781677140,77371252455336267181195264,false,121⟩,
  ⟨762567,4782969,62,6167798650712114007173197,38685626227668133590597632,false,120⟩,
  ⟨2356890,4782969,34,152504059146145268298979326,309485009821345068724781056,false,127⟩,
  ⟨3951213,4782969,41,3994777016978025383446454,4835703278458516698824704,true,107⟩,
  ⟨1294008,1594323,31,62797209389384773103437721,77371252455336267181195264,false,118⟩,
  ⟨408273,531441,63,3714971296412117125520066,4835703278458516698824704,false,108⟩,
  ⟨113028,177147,14,25275665818737242482161188848,39614081257132168796771975168,false,122⟩,
  ⟨172077,531441,57,801674157731554835022590628,2475880078570760549798248448,true,121⟩,
  ⟨349224,531441,64,1626967517255141684955340110,2475880078570760549798248448,true,121⟩,
  ⟨526371,531441,65,2452260876778728534888089593,2475880078570760549798248448,true,121⟩,
  ⟨3678,59049,66,18384961193664261924,295147905179352825856,false,100⟩,
  ⟨23361,59049,67,14946252320441412762797,37778931862957161709568,false,98⟩,
  ⟨43044,59049,14,440627673729500799989108,604462909807314587353088,false,106⟩,
  ⟨10239,177147,14,2236052182587103438545358,38685626227668133590597632,false,112⟩,
  ⟨69288,531441,11,1291200932278881959999322367,9903520314283042199192993792,true,128⟩,
  ⟨246435,531441,68,70074071813556356197060,151115727451828646838272,false,111⟩,
  ⟨423582,1594323,30,10278057042275490572215628,38685626227668133590597632,false,112⟩,
  ⟨955023,1594323,61,5793316446207883775603700,9671406556917033397649408,false,115⟩,
  ⟨1486464,1594323,12,18034237263693789816307024,19342813113834066795298816,false,110⟩,
  ⟨128337,531441,14,74737252447197846663851416,309485009821345068724781056,false,115⟩,
  ⟨305484,531441,41,177898922387646202905426446,309485009821345068724781056,true,113⟩,
  ⟨482631,4782969,69,7624256519316801192139,75557863725914323419136,false,121⟩,
  ⟨2076954,4782969,70,4199707020111561685143690,9671406556917033397649408,false,115⟩,
  ⟨3671277,4782969,71,475104589168036660332383359,618970019642690137449562112,false,116⟩,
  ⟨1014072,1594323,72,1537879172264165697582815,2417851639229258349412352,false,108⟩,
  ⟨1545513,1594323,73,4687659437347836961440627,4835703278458516698824704,false,122⟩,
  ⟨29922,1594323,59,177258439040051313348,9444732965739290427392,false,100⟩,
  ⟨561363,1594323,74,13302011043812592489916,37778931862957161709568,false,102⟩,
  ⟨1092804,1594323,75,25894988331464979726439,37778931862957161709568,false,102⟩,
  ⟨207069,1594323,76,10290080728050479833514969658,79228162514264337593543950336,false,122⟩,
  ⟨738510,1594323,77,34179043241595159313,73786976294838206464,false,102⟩,
  ⟨1269951,1594323,58,7703717741401371854151732,9671406556917033397649408,true,115⟩,
  ⟨384216,531441,60,27968569184036239598824730,38685626227668133590597632,true,107⟩,
  ⟨88971,4782969,14,92110998942001759504488964,4951760157141521099596496896,false,119⟩,
  ⟨1683294,4782969,12,850926620111902079770503,2417851639229258349412352,false,107⟩,
  ⟨3277617,4782969,78,809022053965651788529,1180591620717411303424,false,103⟩,
  ⟨620412,4782969,71,1225102561870052959683,9444732965739290427392,false,100⟩,
  ⟨2214735,4782969,79,4478307208993945363265259,9671406556917033397649408,false,117⟩,
  ⟨3809058,4782969,72,1925527348658239123953770,2417851639229258349412352,false,108⟩,
  ⟨1151853,4782969,80,72784554746914727340584,302231454903657293676544,false,107⟩,
  ⟨2746176,4782969,56,173528373048133825232766,302231454903657293676544,false,107⟩,
  ⟨4340499,4782969,55,274272191349352923124947,302231454903657293676544,false,107⟩,
  ⟨266118,531441,30,9685881677832771622679369,19342813113834066795298816,false,111⟩,
  ⟨443265,531441,15,8066743024555396943889450,9671406556917033397649408,false,115⟩,
  ⟨148020,177147,81,1972953648796663859599,2361183241434822606848,false,107⟩,
  ⟨49605,59049,82,3967111087997241134770,4722366482869645213696,false,100⟩,
  ⟨16800,177147,42,458606644247777437182147,4835703278458516698824704,true,107⟩,
  ⟨75849,4782969,15,9815740383133786090461084,618970019642690137449562112,false,121⟩,
  ⟨1670172,4782969,83,52768330142585570940832,151115727451828646838272,false,111⟩,
  ⟨3264495,4782969,84,805783119478086874116,1180591620717411303424,false,102⟩,
  ⟨607290,1594323,11,235770561030298070754570623,618970019642690137449562112,true,124⟩,
  ⟨1138731,4782969,12,18862673105544310751477903040,79228162514264337593543950336,false,122⟩,
  ⟨2733054,4782969,85,2897411879059141756756858177358,5070602400912917605986812821504,false,135⟩,
  ⟨4327377,4782969,13,35000707087428647044518502,38685626227668133590597632,false,111⟩,
  ⟨252996,1594323,11,196443335552733858198236563,1237940039285380274899124224,true,125⟩,
  ⟨784437,1594323,86,4758515744644744399723525,9671406556917033397649408,true,116⟩,
  ⟨1315878,1594323,87,3991158965141877766136659,4835703278458516698824704,false,117⟩,
  ⟨430143,531441,88,122311607229003295844859,151115727451828646838272,false,106⟩,
  ⟨134898,531441,60,1227469609962262856577304,4835703278458516698824704,true,104⟩,
  ⟨312045,531441,89,22182583615482565803532,37778931862957161709568,false,109⟩,
  ⟨489192,531441,14,17805087182405095956507724,19342813113834066795298816,false,111⟩,
  ⟨36483,1594323,4,221312668560210213171943,9671406556917033397649408,false,115⟩,
  ⟨567924,4782969,70,71773226129150444702535,604462909807314587353088,false,111⟩,
  ⟨2162247,4782969,90,17078803920724290030430,37778931862957161709568,false,110⟩,
  ⟨3756570,4782969,30,474748499334026836271260,604462909807314587353088,false,106⟩,
  ⟨1099365,1594323,14,416807314989889529891972,604462909807314587353088,false,106⟩,
  ⟨213630,1594323,91,10124323414894900448087,75557863725914323419136,false,107⟩,
  ⟨745071,1594323,12,141241111960798699684528,302231454903657293676544,false,104⟩,
  ⟨1276512,1594323,31,3871758884192284761227407,4835703278458516698824704,false,114⟩,
  ⟨390777,1594323,78,2370514125652884301538478,9671406556917033397649408,false,116⟩,
  ⟨922218,1594323,92,42681246271453059647,73786976294838206464,false,104⟩,
  ⟨1453659,1594323,14,17636236993861813133276186,19342813113834066795298816,false,111⟩,
  ⟨95532,1594323,93,1131861155095682085741,18889465931478580854784,false,107⟩,
  ⟨626973,1594323,30,3803315097048000360449290,9671406556917033397649408,true,110⟩,
  ⟨1158414,1594323,94,56216938261496091943994388,77371252455336267181195264,false,104⟩,
  ⟨272679,531441,95,37859656676223593263,73786976294838206464,false,98⟩,
  ⟨449826,531441,96,62455315441169662084,73786976294838206464,false,98⟩,
  ⟨154581,531441,38,22505115702186437823058778,77371252455336267181195264,false,104⟩,
  ⟨331728,1594323,97,7860601104703536276604,37778931862957161709568,true,94⟩,
  ⟨863169,1594323,98,2618058034221558209680266,4835703278458516698824704,true,108⟩,
  ⟨1394610,1594323,99,33046555680008310749649,37778931862957161709568,true,94⟩,
  ⟨508875,531441,39,74085950672410615943855621,77371252455336267181195264,false,104⟩,
  ⟨56166,177147,100,196250543717646653614773388,618970019642690137449562112,false,120⟩,
  ⟨115215,531441,43,1048369488537873349213400,4835703278458516698824704,false,111⟩,
  ⟨292362,1594323,101,886756860452459638496100,4835703278458516698824704,false,117⟩,
  ⟨823803,1594323,102,2440095657492153520284,4722366482869645213696,false,117⟩,
  ⟨1355244,1594323,103,8028435636897403849699,9444732965739290427392,true,107⟩,
  ⟨469509,531441,104,1043010662640840937930,1180591620717411303424,false,103⟩,
  ⟨174264,1594323,42,264278308801840311884123,2417851639229258349412352,true,106⟩,
  ⟨705705,1594323,43,133778606901449136877700,302231454903657293676544,false,107⟩,
  ⟨1237146,1594323,42,3752358803242691756318147,4835703278458516698824704,true,107⟩,
  ⟨351411,1594323,105,1040875958864110494003,4722366482869645213696,false,118⟩,
  ⟨882852,1594323,106,167359879668522169508429,302231454903657293676544,false,105⟩,
  ⟨1414293,1594323,107,268103697969741267400611,302231454903657293676544,false,105⟩,
  ⟨528558,1594323,108,3206314692300035335903241,9671406556917033397649408,false,117⟩,
  ⟨1059999,1594323,109,200941152435595202139157,302231454903657293676544,false,105⟩,
  ⟨1591440,1594323,110,301684970736814300031338,302231454903657293676544,false,105⟩,
  ⟨5865,19683,59,90059873554009645261322,302231454903657293676544,false,105⟩,
  ⟨12426,19683,42,381607383710457486307011,604462909807314587353088,true,104⟩,
  ⟨18987,59049,62,388730013541930454727552,1208925819614629174706176,false,115⟩,
  ⟨38670,4782969,31,5004359343387223522266042,618970019642690137449562112,false,121⟩,
  ⟨1632993,4782969,111,412749412547429562510654,1208925819614629174706176,false,106⟩,
  ⟨3227316,4782969,112,25491396429759561064980,37778931862957161709568,false,106⟩,
  ⟨570111,1594323,113,3458381529860287235156093,9671406556917033397649408,false,108⟩,
  ⟨1101552,4782969,18,71276626298659182588863117,309485009821345068724781056,false,122⟩,
  ⟨2695875,4782969,43,697753184956430155321827293,1237940039285380274899124224,false,119⟩,
  ⟨4290198,4782969,114,17766397835491577284611224040,19807040628566084398385987584,true,126⟩,
  ⟨215817,531441,14,15710160873211357761474975,38685626227668133590597632,false,112⟩,
  ⟨392964,531441,115,446958900246365660807408,604462909807314587353088,false,108⟩,
  ⟨97719,531441,12,1736658946494302101564,9444732965739290427392,false,99⟩,
  ⟨274866,1594323,42,1667380315616392161517338,9671406556917033397649408,true,108⟩,
  ⟨806307,1594323,14,19564730005021613176267746,38685626227668133590597632,false,112⟩,
  ⟨1337748,1594323,90,129839754990310630825870881,154742504910672534362390528,true,122⟩,
  ⟨452013,1594323,116,21421726907521321919535,75557863725914323419136,false,105⟩,
  ⟨983454,1594323,117,364122511584578878067,590295810358705651712,false,106⟩,
  ⟨1514895,1594323,38,9189585415440751470800208,9671406556917033397649408,false,101⟩,
  ⟨156768,531441,41,93485121200341070518205623070,316912650057057350374175801344,true,123⟩,
  ⟨333915,4782969,15,2700774077953561568326519,38685626227668133590597632,false,117⟩,
  ⟨1928238,4782969,118,7615225986576956102795,18889465931478580854784,false,106⟩,
  ⟨3522561,4782969,119,1780699472691603164295326,2417851639229258349412352,false,113⟩,
  ⟨865356,1594323,30,335960495622667667762873562,618970019642690137449562112,false,116⟩,
  ⟨1396797,1594323,120,66196757263618698760505,75557863725914323419136,false,106⟩,
  ⟨511062,4782969,51,258348440584292351702363,2417851639229258349412352,false,116⟩,
  ⟨2105385,4782969,18,544921081340951109037984717,1237940039285380274899124224,false,124⟩,
  ⟨3699708,4782969,14,3830271044410978136017438012,4951760157141521099596496896,false,119⟩,
  ⟨1042503,1594323,121,3087882555005136402821,4722366482869645213696,false,107⟩,
  ⟨1573944,4782969,14,26071820037569277912481103186,79228162514264337593543950336,false,123⟩,
  ⟨3168267,4782969,18,205004716962203348087225221,309485009821345068724781056,false,122⟩,
  ⟨4762590,4782969,31,4930662190442427269261100222,4951760157141521099596496896,false,124⟩,
  ⟨58353,1594323,122,5530928518294829804928,151115727451828646838272,false,108⟩,
  ⟨589794,1594323,123,55902837668904378751019,151115727451828646838272,false,108⟩,
  ⟨1121235,1594323,124,106274746819513927697110,151115727451828646838272,false,108⟩,
  ⟨235500,4782969,13,476193384572402050566246,9671406556917033397649408,false,109⟩,
  ⟨1829823,43046721,30,13471272760520843020482815598,316912650057057350374175801344,false,125⟩,
  ⟨16178730,43046721,30,3722150711860623744121092008,9903520314283042199192993792,false,120⟩,
  ⟨30527637,43046721,51,877915518744371392981511471,1237940039285380274899124224,false,125⟩,
  ⟨6612792,14348907,34,139285438824254651882973,302231454903657293676544,false,117⟩,
  ⟨11395761,14348907,13,3840468114007579996402482,4835703278458516698824704,false,108⟩,
  ⟨3424146,4782969,42,226879004863706703975737256787,316912650057057350374175801344,true,123⟩,
  ⟨766941,1594323,125,72693474052440895066383,151115727451828646838272,false,105⟩,
  ⟨1298382,1594323,76,123065383203050444012475,151115727451828646838272,false,103⟩,
  ⟨412647,531441,126,3666768870503237103342,4722366482869645213696,false,110⟩,
  ⟨117402,4782969,11,3798291562771456651964235,154742504910672534362390528,true,122⟩,
  ⟨1711725,4782969,127,6760147281859818697846,18889465931478580854784,false,99⟩,
  ⟨3306048,4782969,44,6684997593951238305847360,9671406556917033397649408,false,111⟩,
  ⟨648843,1594323,128,122999432926833101712284,302231454903657293676544,false,109⟩,
  ⟨1180284,4782969,14,152742059505016968263315183,618970019642690137449562112,false,116⟩,
  ⟨2774607,4782969,31,359065399385913680746502553,618970019642690137449562112,false,121⟩,
  ⟨4368930,4782969,129,17254295021570141394949,18889465931478580854784,false,99⟩,
  ⟨294549,1594323,130,6979610924085879556353,37778931862957161709568,true,113⟩,
  ⟨825990,4782969,71,437831386809848849932954959539,2535301200456458802993406410752,false,128⟩,
  ⟨2420313,4782969,72,305874773731708952013035,604462909807314587353088,false,106⟩,
  ⟨4014636,4782969,14,2128032187114154718595225879938,2535301200456458802993406410752,false,128⟩,
  ⟨1357431,1594323,131,16082782749695327014699,18889465931478580854784,false,105⟩,
  ⟨471696,531441,34,274692588010782932218546174,309485009821345068724781056,false,127⟩,
  ⟨176451,1594323,20,535189955434213568485534,4835703278458516698824704,false,107⟩,
  ⟨707892,1594323,132,2147091048253719134760435,4835703278458516698824704,false,107⟩,
  ⟨1239333,1594323,70,30071937128585797608282728,38685626227668133590597632,false,117⟩,
  ⟨353598,1594323,133,67030644981711380661073,302231454903657293676544,false,107⟩,
  ⟨885039,1594323,134,1310737994397894363697,2361183241434822606848,false,97⟩,
  ⟨1416480,1594323,23,4296292505346393223126970,4835703278458516698824704,false,107⟩,
  ⟨530745,1594323,41,3219581367961101225337613,9671406556917033397649408,true,108⟩,
  ⟨1062186,1594323,42,51547068428800898863097563,77371252455336267181195264,true,111⟩,
  ⟨1593627,1594323,135,302099554351222609076163,302231454903657293676544,false,107⟩,
  ⟨330,6561,56,3802674450229718304318,75557863725914323419136,false,105⟩,
  ⟨2517,6561,55,28988629025534492777363,75557863725914323419136,false,105⟩,
  ⟨4704,6561,80,54174583600839267250408,75557863725914323419136,false,105⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1491_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.split (.split (.split (.leaf 1) (.split (.leaf 2) (.leaf 3) (.leaf 4)) (.leaf 5)) (.leaf 6) (.split (.leaf 7) (.leaf 8) (.leaf 9))) (.leaf 10) (.leaf 11)) (.split (.leaf 12) (.split (.leaf 13) (.split (.leaf 14) (.leaf 15) (.split (.leaf 16) (.leaf 17) (.leaf 18))) (.split (.leaf 19) (.leaf 20) (.leaf 21))) (.split (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.split (.leaf 25) (.leaf 26) (.leaf 27)) (.leaf 28)))) (.split (.split (.leaf 29) (.leaf 30) (.split (.leaf 31) (.split (.leaf 32) (.split (.leaf 33) (.leaf 34) (.leaf 35)) (.leaf 36)) (.split (.leaf 37) (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.leaf 41)))) (.split (.leaf 42) (.leaf 43) (.split (.leaf 44) (.leaf 45) (.leaf 46))) (.split (.leaf 47) (.split (.leaf 48) (.leaf 49) (.leaf 50)) (.split (.leaf 51) (.leaf 52) (.leaf 53)))) (.split (.split (.leaf 54) (.leaf 55) (.split (.leaf 56) (.leaf 57) (.leaf 58))) (.split (.split (.leaf 59) (.leaf 60) (.leaf 61)) (.leaf 62) (.split (.split (.leaf 63) (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.leaf 67)) (.leaf 68) (.leaf 69))) (.split (.split (.split (.split (.leaf 70) (.leaf 71) (.leaf 72)) (.split (.leaf 73) (.leaf 74) (.leaf 75)) (.leaf 76)) (.split (.split (.split (.split (.split (.leaf 77) (.leaf 78) (.leaf 79)) (.leaf 80) (.leaf 81)) (.leaf 82) (.split (.leaf 83) (.leaf 84) (.split (.leaf 85) (.leaf 86) (.leaf 87)))) (.leaf 88) (.leaf 89)) (.split (.leaf 90) (.leaf 91) (.leaf 92)) (.leaf 93)) (.leaf 94)) (.leaf 95) (.split (.leaf 96) (.leaf 97) (.leaf 98))))) (.split (.split (.leaf 99) (.leaf 100) (.leaf 101)) (.split (.split (.leaf 102) (.split (.leaf 103) (.leaf 104) (.split (.leaf 105) (.leaf 106) (.leaf 107))) (.split (.leaf 108) (.leaf 109) (.split (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.leaf 113) (.leaf 114)))) (.split (.split (.split (.leaf 115) (.leaf 116) (.leaf 117)) (.split (.leaf 118) (.leaf 119) (.leaf 120)) (.leaf 121)) (.split (.split (.split (.leaf 122) (.leaf 123) (.leaf 124)) (.split (.leaf 125) (.leaf 126) (.leaf 127)) (.split (.leaf 128) (.leaf 129) (.leaf 130))) (.leaf 131) (.leaf 132)) (.leaf 133)) (.leaf 134)) (.split (.split (.leaf 135) (.split (.split (.split (.leaf 136) (.leaf 137) (.leaf 138)) (.leaf 139) (.split (.leaf 140) (.leaf 141) (.leaf 142))) (.split (.leaf 143) (.leaf 144) (.leaf 145)) (.leaf 146)) (.split (.leaf 147) (.leaf 148) (.leaf 149))) (.split (.split (.split (.leaf 150) (.split (.leaf 151) (.leaf 152) (.leaf 153)) (.leaf 154)) (.split (.leaf 155) (.leaf 156) (.leaf 157)) (.split (.leaf 158) (.leaf 159) (.leaf 160))) (.split (.split (.leaf 161) (.leaf 162) (.leaf 163)) (.leaf 164) (.leaf 165)) (.split (.leaf 166) (.split (.leaf 167) (.leaf 168) (.leaf 169)) (.leaf 170))) (.split (.leaf 171) (.split (.leaf 172) (.split (.leaf 173) (.leaf 174) (.leaf 175)) (.leaf 176)) (.split (.split (.leaf 177) (.leaf 178) (.leaf 179)) (.split (.leaf 180) (.leaf 181) (.leaf 182)) (.split (.leaf 183) (.leaf 184) (.leaf 185)))))) (.split (.leaf 186) (.leaf 187) (.split (.leaf 188) (.split (.split (.split (.split (.leaf 189) (.leaf 190) (.leaf 191)) (.leaf 192) (.split (.leaf 193) (.leaf 194) (.leaf 195))) (.leaf 196) (.leaf 197)) (.split (.leaf 198) (.split (.leaf 199) (.leaf 200) (.leaf 201)) (.split (.leaf 202) (.leaf 203) (.leaf 204))) (.split (.leaf 205) (.split (.split (.leaf 206) (.leaf 207) (.leaf 208)) (.leaf 209) (.leaf 210)) (.split (.split (.leaf 211) (.leaf 212) (.leaf 213)) (.leaf 214) (.split (.leaf 215) (.leaf 216) (.leaf 217))))) (.split (.split (.split (.leaf 218) (.leaf 219) (.leaf 220)) (.split (.split (.leaf 221) (.split (.split (.leaf 222) (.leaf 223) (.leaf 224)) (.leaf 225) (.leaf 226)) (.leaf 227)) (.leaf 228) (.leaf 229)) (.leaf 230)) (.split (.split (.split (.leaf 231) (.leaf 232) (.leaf 233)) (.leaf 234) (.split (.leaf 235) (.leaf 236) (.leaf 237))) (.split (.leaf 238) (.split (.leaf 239) (.leaf 240) (.leaf 241)) (.leaf 242)) (.leaf 243)) (.split (.split (.leaf 244) (.leaf 245) (.leaf 246)) (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.split (.leaf 250) (.leaf 251) (.leaf 252)))))))
theorem sector1491_2187 : Span 1491 2187 := section_paid cover1491_2187 paths (by decide +kernel)
private def cover330_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 253) (.leaf 254) (.leaf 255))
theorem sector330_2187 : Span 330 2187 := section_paid cover330_2187 paths (by decide +kernel)
#print axioms sector1491_2187
end CollatzConjecture.Row314Shared32DirectPage0014
