import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13CarryCompact11
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C2
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C50
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C77
import Collatz.Community.Ledger.Row314Common34C78
import Collatz.Community.Ledger.Row314Common34C79
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F17
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F28
import Collatz.Community.Ledger.Row314Common34F30
import Collatz.Community.Ledger.Row314Common34F31
import Collatz.Community.Ledger.Row314Common34F35
import Collatz.Community.Ledger.Row314Exact30ComplementWallet017
import Collatz.Community.Ledger.Row314Exact30ComplementWallet044
import Collatz.Community.Ledger.Row314Exact30ComplementWallet193
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor019
import Collatz.Community.Ledger.Row314Shared54Floor025

namespace CollatzConjecture.Row314Shared32DirectPage1036
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p1 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p2 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p3 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p4 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p5 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p6 : Price := ⟨(36541304722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 k⟩
private def p7 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p8 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p9 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p10 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p11 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p12 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p13 : Price := ⟨(2340899412274,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet48 k⟩
private def p14 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p15 : Price := ⟨(83338642,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry350 k⟩
private def p16 : Price := ⟨(1442293138,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry355 k⟩
private def p17 : Price := ⟨(536323474,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1055 k⟩
private def p18 : Price := ⟨(37503477010,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry442 k⟩
private def p19 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p20 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p21 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p22 : Price := ⟨(41507407844146,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet898 k⟩
private def p23 : Price := ⟨(75374160274,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry243 k⟩
private def p24 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p25 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p26 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p27 : Price := ⟨(4051743634,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1336 k⟩
private def p28 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p29 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p30 : Price := ⟨(196875703090,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet258 k⟩
private def p31 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p32 : Price := ⟨(1420138842418,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet727 k⟩
private def p33 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p34 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p35 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p36 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p37 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p38 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p39 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p40 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p41 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p42 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p43 : Price := ⟨(50004054802,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry308 k⟩
private def p44 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p45 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p46 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p47 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p48 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p49 : Price := ⟨(134030199250,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry266 k⟩
private def p50 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p51 : Price := ⟨(197903241010,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1015 k⟩
private def p52 : Price := ⟨(4109163452722,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet899 k⟩
private def p53 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p54 : Price := ⟨(76492630738,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry95 k⟩
private def p55 : Price := ⟨(72730243090,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2253 k⟩
private def p56 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p57 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p58 : Price := ⟨(34278843688498,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet900 k⟩
private def p59 : Price := ⟨(524068498,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry209 k⟩
private def p60 : Price := ⟨(297576082,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry206 k⟩
private def p61 : Price := ⟨(10521216658,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry193 k⟩
private def p62 : Price := ⟨(25016731282,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry648 k⟩
private def p63 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p64 : Price := ⟨(4362825106,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry76 k⟩
private def p65 : Price := ⟨(10979576722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry332 k⟩
private def p66 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p67 : Price := ⟨(1073268370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry169 k⟩
private def p68 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p69 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p70 : Price := ⟨(4643622802,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry253 k⟩
private def p71 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p72 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p73 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p74 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p75 : Price := ⟨(13684737682,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry890 k⟩
private def p76 : Price := ⟨(6436980370,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry889 k⟩
private def p77 : Price := ⟨(64419038866,65229815808),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2510 k⟩
private def p78 : Price := ⟨(5675886226,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry283 k⟩
private def p79 : Price := ⟨(18516575890,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1031 k⟩
private def p80 : Price := ⟨(8229752722,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1478 k⟩
private def p81 : Price := ⟨(859970962,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry337 k⟩
private def p82 : Price := ⟨(477765010,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry215 k⟩
private def p83 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p84 : Price := ⟨(74429641234,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1602 k⟩
private def p85 : Price := ⟨(64611458866,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet101 k⟩
private def p86 : Price := ⟨(4021061266,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1030 k⟩
private def p87 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p88 : Price := ⟨(9181132673842,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1066 k⟩
private def p89 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p90 : Price := ⟨(246761837362,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet378 k⟩
private def p91 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p92 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p93 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p94 : Price := ⟨(254299852594,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet968 k⟩
private def p95 : Price := ⟨(12797789842,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry150 k⟩
private def p96 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p97 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p98 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p99 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p100 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p101 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p102 : Price := ⟨(3134113426,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1006 k⟩
private def p103 : Price := ⟨(10381870738,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1603 k⟩
private def p104 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p105 : Price := ⟨(71303171986,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2536 k⟩
private def p106 : Price := ⟨(8464316050,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2472 k⟩
private def p107 : Price := ⟨(152455474,339738624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet401 k⟩
private def p108 : Price := ⟨(36168500530,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet716 k⟩
private def p109 : Price := ⟨(8920282834,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry58 k⟩
private def p110 : Price := ⟨(378947890,1019215872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet546 k⟩
private def p111 : Price := ⟨(278866070578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet191 k⟩
private def p112 : Price := ⟨(14112444432178,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1136 k⟩
private def p113 : Price := ⟨(6883845778,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry217 k⟩
private def p114 : Price := ⟨(104076250930,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet337 k⟩
private def p115 : Price := ⟨(42287183506,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry656 k⟩
private def p116 : Price := ⟨(602978291506,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet600 k⟩
private def p117 : Price := ⟨(293740646194,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet123 k⟩
private def p118 : Price := ⟨(912215936818,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet125 k⟩
private def p119 : Price := ⟨(10802120338,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2452 k⟩
private def p120 : Price := ⟨(7178241682,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry138 k⟩
private def p121 : Price := ⟨(57028249234,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13CarryCompact11.carry542 k⟩
private def p122 : Price := ⟨(5970282130,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry367 k⟩
private def p123 : Price := ⟨(74608747536178,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet477 k⟩
private def p124 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p125 : Price := ⟨(23007217531186,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4652 k⟩
private def p126 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p127 : Price := ⟨(32997606706,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet262 k⟩
private def p128 : Price := ⟨(13759942546,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry942 k⟩
private def p129 : Price := ⟨(172920604978,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet61 k⟩
private def p130 : Price := ⟨(48279242386,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1232 k⟩
private def p131 : Price := ⟨(77270271634,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1233 k⟩
private def p132 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p133 : Price := ⟨(1080073442098,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray418 k⟩
private def p134 : Price := ⟨(25571048338,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry49 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134]
private def entries : Array Entry := #[
  ⟨1778,177147,0,12135199240683149890713,1208925819614629174706176,false,98⟩,
  ⟨60827,177147,1,415110472445559541459423,1208925819614629174706176,false,107⟩,
  ⟨119876,177147,2,204521436412608983257042,302231454903657293676544,false,105⟩,
  ⟨21461,59049,3,112481502957293015357655045,309485009821345068724781056,false,120⟩,
  ⟨41144,59049,4,26323629504118819775278,37778931862957161709568,true,110⟩,
  ⟨8339,59049,2,41682297067954487352,295147905179352825856,false,95⟩,
  ⟨28022,59049,5,17928311312350561617596,37778931862957161709568,false,110⟩,
  ⟨47705,59049,6,3815161075000368606767,4722366482869645213696,true,105⟩,
  ⟨14900,59049,7,9532993120582303459914,37778931862957161709568,false,107⟩,
  ⟨34583,177147,8,460957716838222722842,2361183241434822606848,true,96⟩,
  ⟨93632,177147,3,163580319801867884970057470,309485009821345068724781056,false,120⟩,
  ⟨152681,531441,9,5426879674119389673088,18889465931478580854784,false,100⟩,
  ⟨329828,531441,10,750295572348517330646392,1208925819614629174706176,false,109⟩,
  ⟨506975,531441,2,73809334115417198221767812,77371252455336267181195264,false,113⟩,
  ⟨54266,177147,11,706358799151348427,2305843009213693952,false,90⟩,
  ⟨113315,177147,12,773310715294338556187178,1208925819614629174706176,false,103⟩,
  ⟨172364,177147,13,287179196410941149354,295147905179352825856,true,107⟩,
  ⟨3965,1594323,14,24053519430562022670539,9671406556917033397649408,false,109⟩,
  ⟨535406,1594323,15,811963926267393288805085,2417851639229258349412352,false,104⟩,
  ⟨1066847,1594323,16,1617914472677146071942535,2417851639229258349412352,false,104⟩,
  ⟨181112,531441,17,823990685982674300140353,2417851639229258349412352,false,104⟩,
  ⟨358259,531441,18,3183478969516459147026,4722366482869645213696,false,104⟩,
  ⟨63014,531441,7,139985508647219618187,1180591620717411303424,true,102⟩,
  ⟨240161,531441,19,8741126944954068489489451,19342813113834066795298816,false,113⟩,
  ⟨417308,531441,20,28970205910171681889,36893488147419103232,false,88⟩,
  ⟨122063,177147,20,1666021511538270117283610,2417851639229258349412352,false,104⟩,
  ⟨23648,59049,21,15129871915094475565057,37778931862957161709568,true,108⟩,
  ⟨43331,531441,22,98570130498655512183390,1208925819614629174706176,true,123⟩,
  ⟨220478,1594323,23,40815869442019197896,295147905179352825856,false,102⟩,
  ⟨751919,1594323,3,1140314148878774052305531,2417851639229258349412352,false,113⟩,
  ⟨1283360,4782969,24,1297509796859017890295319,4835703278458516698824704,false,111⟩,
  ⟨2877683,4782969,25,2909410889678523456570220,4835703278458516698824704,false,111⟩,
  ⟨4472006,4782969,26,1130327995624507255711281,1208925819614629174706176,false,107⟩,
  ⟨397625,1594323,27,18844180768925172819182,75557863725914323419136,false,102⟩,
  ⟨929066,4782969,28,480926491653242304290590364,2475880078570760549798248448,false,118⟩,
  ⟨2523389,4782969,29,39862666356714756903788,75557863725914323419136,false,103⟩,
  ⟨4117712,4782969,30,33304893917194000064938934,38685626227668133590597632,false,118⟩,
  ⟨1460507,1594323,9,4429829754850222192977496,4835703278458516698824704,false,108⟩,
  ⟨102380,177147,31,22357941270426973699804783,38685626227668133590597632,true,120⟩,
  ⟨161429,531441,9,45902539079404971653651,151115727451828646838272,false,103⟩,
  ⟨338576,531441,32,1469031497650368051,2305843009213693952,false,101⟩,
  ⟨515723,1594323,33,12513822496479920601244362,38685626227668133590597632,true,117⟩,
  ⟨1047164,1594323,34,775422095917845615583,1180591620717411303424,false,102⟩,
  ⟨1578605,1594323,35,73059539759811419795,73786976294838206464,true,98⟩,
  ⟨10526,59049,36,6734553723326217407354,37778931862957161709568,false,108⟩,
  ⟨30209,1594323,31,46912928605018290146019731,2475880078570760549798248448,true,126⟩,
  ⟨561650,1594323,37,851763953250590957108170,2417851639229258349412352,false,113⟩,
  ⟨1093091,1594323,2,3315428999320687480491247,4835703278458516698824704,false,109⟩,
  ⟨207356,1594323,38,5031417423638758960264573,38685626227668133590597632,false,117⟩,
  ⟨738797,4782969,39,2987771027699133915077289,19342813113834066795298816,false,116⟩,
  ⟨2333120,4782969,40,9435375398977156180176912,19342813113834066795298816,true,114⟩,
  ⟨3927443,4782969,9,7755361215944911350232,9444732965739290427392,false,99⟩,
  ⟨1270238,1594323,41,1972597434160054273322434968,2475880078570760549798248448,false,125⟩,
  ⟨384503,531441,2,27333458020969063877920,37778931862957161709568,false,102⟩,
  ⟨89258,177147,42,76141950498581021804620,151115727451828646838272,true,105⟩,
  ⟨148307,531441,39,21085643274865095125113,75557863725914323419136,false,108⟩,
  ⟨325454,531441,2,46271597850169869598159,75557863725914323419136,false,103⟩,
  ⟨502601,531441,43,1116524256648041313612,1180591620717411303424,false,103⟩,
  ⟨49892,177147,28,332505294777406165420,1180591620717411303424,false,97⟩,
  ⟨108941,4782969,2,28873149695556527304207896214,1267650600228229401496703205376,false,127⟩,
  ⟨1703264,4782969,3,6888173672052505408779518,19342813113834066795298816,false,116⟩,
  ⟨3297587,4782969,2,27311673432740920676104449942,39614081257132168796771975168,false,122⟩,
  ⟨640382,1594323,1,971164034200183962017424,2417851639229258349412352,false,108⟩,
  ⟨1171823,4782969,31,4738972214959831320412967,19342813113834066795298816,true,119⟩,
  ⟨2766146,4782969,44,2863763606076890517891227763,4951760157141521099596496896,false,126⟩,
  ⟨4360469,4782969,2,2204272619689484481326526,2417851639229258349412352,false,108⟩,
  ⟨286088,1594323,2,55534549750657976310501215,309485009821345068724781056,false,115⟩,
  ⟨817529,4782969,19,12914731420174668990242,75557863725914323419136,false,105⟩,
  ⟨2411852,4782969,24,38100685995479443463287,75557863725914323419136,false,105⟩,
  ⟨4006175,4782969,25,63286640570784217936332,75557863725914323419136,false,105⟩,
  ⟨1348970,4782969,10,5455372700657389349868376,19342813113834066795298816,false,113⟩,
  ⟨2943293,4782969,31,3047162130415465373431838759,4951760157141521099596496896,true,127⟩,
  ⟨4537616,4782969,45,36701162886426867760135444,38685626227668133590597632,false,120⟩,
  ⟨463235,4782969,37,239791394837708697931637898,2475880078570760549798248448,false,123⟩,
  ⟨2057558,4782969,31,520060915215476341730659,1208925819614629174706176,true,115⟩,
  ⟨3651881,4782969,14,1890378113884882397797141424,2475880078570760549798248448,false,117⟩,
  ⟨994676,1594323,2,48270860751147279491489866,77371252455336267181195264,false,113⟩,
  ⟨1526117,1594323,46,4739921807120599587320852372,4951760157141521099596496896,false,123⟩,
  ⟨167990,177147,3,1119566375255680367703,1180591620717411303424,false,102⟩,
  ⟨17087,19683,47,32796638457631039458650,37778931862957161709568,false,107⟩,
  ⟨6152,19683,8,47233371912841576257765,151115727451828646838272,true,102⟩,
  ⟨12713,531441,48,115680333112238370611981,4835703278458516698824704,false,113⟩,
  ⟨189860,531441,49,6748364945045874753462,18889465931478580854784,false,105⟩,
  ⟨367007,531441,31,417435314843906187895219,604462909807314587353088,true,114⟩,
  ⟨71762,177147,50,250744587795996246798194270,618970019642690137449562112,false,116⟩,
  ⟨130811,177147,51,6974303095655715321066,9444732965739290427392,false,116⟩,
  ⟨32396,177147,52,221085340902470908481889,1208925819614629174706176,false,122⟩,
  ⟨91445,177147,53,156015153526836825012657,302231454903657293676544,false,109⟩,
  ⟨150494,531441,2,43820197858654877509091828,154742504910672534362390528,false,114⟩,
  ⟨327641,1594323,54,7763755926829350230296,37778931862957161709568,false,108⟩,
  ⟨859082,1594323,55,19879622279767321744,36893488147419103232,false,98⟩,
  ⟨1390523,1594323,17,4118713812766765587917,4722366482869645213696,false,95⟩,
  ⟨504788,531441,20,4485530633517554740926,4722366482869645213696,false,95⟩,
  ⟨52079,177147,31,177705215985381519502375,604462909807314587353088,true,114⟩,
  ⟨111128,531441,2,3949925547789788700903,18889465931478580854784,false,101⟩,
  ⟨288275,1594323,56,874360677684563824568715,4835703278458516698824704,false,116⟩,
  ⟨819716,1594323,45,310782721313008673855456,604462909807314587353088,false,114⟩,
  ⟨1351157,4782969,34,170756785971815623213273,604462909807314587353088,false,111⟩,
  ⟨2945480,4782969,10,381178288716035910653579485,618970019642690137449562112,false,118⟩,
  ⟨4539803,4782969,2,146875407149233155784191634,154742504910672534362390528,false,114⟩,
  ⟨465422,531441,39,16542902835442175937425,18889465931478580854784,false,106⟩,
  ⟨170177,177147,50,594616820930824100936817643,618970019642690137449562112,false,116⟩,
  ⟨19274,177147,57,134692126914842782515155811,1237940039285380274899124224,true,115⟩,
  ⟨78323,531441,10,1425361475720406790316509,9671406556917033397649408,false,112⟩,
  ⟨255470,1594323,58,47293738417149026721,295147905179352825856,true,110⟩,
  ⟨786911,1594323,59,298345212880759402510740,604462909807314587353088,false,102⟩,
  ⟨1318352,1594323,60,499832849483197598295103,604462909807314587353088,false,102⟩,
  ⟨432617,1594323,61,320351800414975140601,1180591620717411303424,false,99⟩,
  ⟨964058,1594323,62,713882340654112241742,1180591620717411303424,false,99⟩,
  ⟨1495499,1594323,46,36287705281109994467619540,38685626227668133590597632,false,116⟩,
  ⟨137372,531441,63,9999848817066975337999166,38685626227668133590597632,false,124⟩,
  ⟨314519,531441,64,44716909296138710680074,75557863725914323419136,true,105⟩,
  ⟨491666,531441,65,4368928991965217822069,4722366482869645213696,false,99⟩,
  ⟨38957,177147,3,132930185629284142661432,604462909807314587353088,false,111⟩,
  ⟨98006,531441,2,57073974994213945761416502,309485009821345068724781056,false,115⟩,
  ⟨275153,531441,2,160235644934662302003009395,309485009821345068724781056,false,115⟩,
  ⟨452300,4782969,66,28580437811969472465776,302231454903657293676544,false,113⟩,
  ⟨2046623,4782969,10,66214019129952548023274338,154742504910672534362390528,false,116⟩,
  ⟨3640946,4782969,31,1884717665602827618305146881,2475880078570760549798248448,true,126⟩,
  ⟨983741,1594323,8,11935048431176160978528854,19342813113834066795298816,true,109⟩,
  ⟨1515182,1594323,39,2352979558714135455184442910,2475880078570760549798248448,false,123⟩,
  ⟨157055,177147,2,34297949365386274190729488,38685626227668133590597632,false,112⟩,
  ⟨58640,531441,67,33348788527238367987147,302231454903657293676544,false,102⟩,
  ⟨235787,531441,68,4290963418510638908138560,9671406556917033397649408,false,103⟩,
  ⟨412934,531441,3,123121919658387866266638037447,158456325028528675187087900672,false,129⟩,
  ⟨117689,531441,24,8567047845671859279088143,38685626227668133590597632,false,114⟩,
  ⟨294836,531441,19,21462256588227903809287354,38685626227668133590597632,false,114⟩,
  ⟨471983,531441,25,34357465330783948339486564,38685626227668133590597632,false,114⟩,
  ⟨176738,531441,69,3216362689964301863955124,9671406556917033397649408,false,103⟩,
  ⟨353885,531441,70,402510304725207062281568,604462909807314587353088,false,109⟩,
  ⟨531032,531441,31,1179683479155557144659,1180591620717411303424,true,105⟩,
  ⟨1783,6561,71,20054423609579614287,73786976294838206464,false,99⟩,
  ⟨3970,177147,45,13872297711392783019628075,618970019642690137449562112,false,124⟩,
  ⟨63019,531441,72,71678267445406736817322,604462909807314587353088,false,106⟩,
  ⟨240166,531441,73,273165904047844932601685,604462909807314587353088,false,106⟩,
  ⟨417313,531441,74,29665846290642695524128,37778931862957161709568,false,99⟩,
  ⟨122068,531441,2,17771624061382758666083442,77371252455336267181195264,false,113⟩,
  ⟨299215,531441,38,680656899163981995726279,1208925819614629174706176,false,112⟩,
  ⟨476362,531441,28,270908043092214596823749,302231454903657293676544,false,105⟩,
  ⟨23653,177147,75,1261089238561376248891,9444732965739290427392,false,101⟩,
  ⟨82702,177147,76,4409333560474473058022,9444732965739290427392,false,101⟩,
  ⟨141751,531441,77,2519192627462523289050,9444732965739290427392,false,101⟩,
  ⟨318898,1594323,69,60452660793339947713936,302231454903657293676544,false,98⟩,
  ⟨850339,1594323,78,80598239547279522803059,151115727451828646838272,false,104⟩,
  ⟨1381780,1594323,2,4191044758332450295972690,4835703278458516698824704,true,109⟩,
  ⟨496045,531441,19,1155488975590354702475241022,1237940039285380274899124224,false,119⟩,
  ⟨43336,177147,79,2310504012532408518601,9444732965739290427392,false,101⟩,
  ⟨102385,531441,80,1819582778148501775910,9444732965739290427392,false,103⟩,
  ⟨279532,1594323,31,868190711545698466317976479,4951760157141521099596496896,true,127⟩,
  ⟨810973,1594323,81,4919487169126703449577303,9671406556917033397649408,true,102⟩,
  ⟨1342414,1594323,82,8143289354765714582127106,9671406556917033397649408,true,102⟩,
  ⟨456679,1594323,83,2770285712034029361210768,9671406556917033397649408,true,113⟩,
  ⟨988120,1594323,84,46828811700570628857504,75557863725914323419136,false,110⟩,
  ⟨1519561,1594323,85,576118130207003226644397,604462909807314587353088,true,112⟩,
  ⟨161434,177147,86,8606992656358602136863,9444732965739290427392,false,101⟩,
  ⟨10531,531441,57,766606526119054999212692,38685626227668133590597632,true,110⟩,
  ⟨187678,531441,87,6830907634337549764705949,19342813113834066795298816,true,102⟩,
  ⟨364825,531441,0,13278512005615572029805554,19342813113834066795298816,true,102⟩,
  ⟨69580,177147,37,7779854500307563278252683988,19807040628566084398385987584,false,126⟩,
  ⟨128629,177147,88,3348617203649193532,4611686018427387904,false,104⟩,
  ⟨30214,4782969,2,15273663177181743459188,2417851639229258349412352,false,108⟩,
  ⟨1624537,4782969,9,410612104793467263298321,1208925819614629174706176,false,106⟩,
  ⟨3218860,4782969,89,208278368767575975645964048,309485009821345068724781056,false,114⟩,
  ⟨561655,1594323,90,53235720996331125844688,151115727451828646838272,false,113⟩,
  ⟨1093096,4782969,34,138143506862587566387706,604462909807314587353088,false,111⟩,
  ⟨2687419,4782969,2,5434098295440412194753034,9671406556917033397649408,false,110⟩,
  ⟨4281742,4782969,2,277052815394541546473693130,309485009821345068724781056,false,115⟩,
  ⟨207361,531441,91,943413515004388474270186,2417851639229258349412352,false,107⟩,
  ⟨384508,1594323,92,569454447074915773895,2361183241434822606848,false,98⟩,
  ⟨915949,4782969,2,237068270969935622076870319,1237940039285380274899124224,false,117⟩,
  ⟨2510272,4782969,10,162428737682932261760811165,309485009821345068724781056,false,117⟩,
  ⟨4104595,4782969,2,129682816222353817383986,151115727451828646838272,false,104⟩,
  ⟨1447390,1594323,87,1097511223312109659372044,1208925819614629174706176,false,98⟩,
  ⟨89263,177147,93,18590384707544858650,36893488147419103232,false,103⟩,
  ⟨148312,531441,94,1317897134507430103953,4722366482869645213696,false,107⟩,
  ⟨325459,531441,57,370178469819389249090452,604462909807314587353088,true,104⟩,
  ⟨502606,531441,87,4573328851374619558998533,4835703278458516698824704,false,100⟩,
  ⟨49897,177147,9,2789536104122332505882600913,9903520314283042199192993792,false,119⟩,
  ⟨108946,1594323,95,322697403283473115794,4722366482869645213696,false,100⟩,
  ⟨640387,1594323,10,30349113027840344325757,75557863725914323419136,true,105⟩,
  ⟨1171828,1594323,41,28433954612810300824987656,38685626227668133590597632,false,119⟩,
  ⟨286093,1594323,93,3554273301444382689957020458,19807040628566084398385987584,false,132⟩,
  ⟨817534,14348907,96,2204127642715511607946840,38685626227668133590597632,false,113⟩,
  ⟨5600503,14348907,97,3774834096317889034536512,9671406556917033397649408,true,116⟩,
  ⟨10383472,43046721,98,18663030085218400445563490,77371252455336267181195264,false,115⟩,
  ⟨24732379,43046721,8,355627580562643916047695206,618970019642690137449562112,true,114⟩,
  ⟨39081286,43046721,89,140487730110885157132720699,154742504910672534362390528,false,113⟩,
  ⟨2411857,4782969,99,1190648905682530478151,2361183241434822606848,false,96⟩,
  ⟨4006180,4782969,100,2025175025828663992764933,2417851639229258349412352,false,116⟩,
  ⟨1348975,4782969,31,21821571684663766001147027,77371252455336267181195264,true,121⟩,
  ⟨2943298,4782969,8,3047167306865654723938914262,4951760157141521099596496896,true,117⟩,
  ⟨4537621,4782969,101,2240063679653562747862,2361183241434822606848,false,96⟩,
  ⟨463240,1594323,2,11510111187014561912888705117,39614081257132168796771975168,false,122⟩,
  ⟨994681,1594323,102,2946234338211053790070,4722366482869645213696,false,100⟩,
  ⟨1526122,1594323,103,4520356499167602194635,4722366482869645213696,false,100⟩,
  ⟨167995,177147,2,143308761296249806294932,151115727451828646838272,false,104⟩,
  ⟨17092,19683,10,537497359164328472143027421,618970019642690137449562112,false,118⟩,
  ⟨6157,531441,104,3501611798855262912394,302231454903657293676544,false,102⟩,
  ⟨183304,531441,105,203604355664207735946,590295810358705651712,true,103⟩,
  ⟨360451,531441,106,12811828025080841168548,18889465931478580854784,true,103⟩,
  ⟨65206,531441,107,579420071342629617861,4722366482869645213696,false,94⟩,
  ⟨242353,4782969,57,3920403992665525857715563,77371252455336267181195264,true,111⟩,
  ⟨1836676,4782969,2,29710821477777614918113906,77371252455336267181195264,false,113⟩,
  ⟨3430999,4782969,8,111002477925779407957024950,154742504910672534362390528,true,112⟩,
  ⟨773794,1594323,108,2403304285638954664546898567,4951760157141521099596496896,false,124⟩,
  ⟨1305235,1594323,109,30928733861435915866183,37778931862957161709568,false,106⟩,
  ⟨419500,1594323,110,1242554797751908808997,4722366482869645213696,false,94⟩,
  ⟨950941,4782969,1,492249976442446538528103359,2475880078570760549798248448,false,118⟩,
  ⟨2545264,4782969,2,1317543335966033388460852842,2475880078570760549798248448,false,118⟩,
  ⟨4139587,4782969,111,130788372527442641503516,151115727451828646838272,false,112⟩,
  ⟨1482382,1594323,112,4390799119665005618128,4722366482869645213696,false,117⟩,
  ⟨124255,177147,113,52998117999750996130394,75557863725914323419136,false,103⟩,
  ⟨25840,177147,114,1410755461236442283774205,9671406556917033397649408,true,116⟩,
  ⟨84889,177147,115,9051870404053619953757,18889465931478580854784,true,103⟩,
  ⟨143938,177147,37,982294979064308068609226,1208925819614629174706176,false,112⟩,
  ⟨45523,59049,10,477188388438293630967835341,618970019642690137449562112,false,118⟩,
  ⟨12718,59049,9,16664519412933222103651360,77371252455336267181195264,false,112⟩,
  ⟨32401,177147,8,1768955704085221298502038,9671406556917033397649408,true,108⟩,
  ⟨91450,531441,116,6500986835578427644598,37778931862957161709568,false,110⟩,
  ⟨268597,531441,117,19093964123230814881121,37778931862957161709568,false,110⟩,
  ⟨445744,531441,118,31686941410883202117643,37778931862957161709568,false,110⟩,
  ⟨150499,4782969,2,4869072637252292482134306,154742504910672534362390528,false,114⟩,
  ⟨1744822,4782969,2,7056238450934558825366258,19342813113834066795298816,false,111⟩,
  ⟨3339145,4782969,2,13503842822212581090465914,19342813113834066795298816,false,111⟩,
  ⟨681940,1594323,119,1009949537383744134020,2361183241434822606848,false,98⟩,
  ⟨1213381,1594323,120,1797010617862018336303,2361183241434822606848,false,98⟩,
  ⟨327646,1594323,121,970484300796455998331,4722366482869645213696,false,102⟩,
  ⟨859087,1594323,122,1272303230876502201448,2361183241434822606848,false,98⟩,
  ⟨1390528,1594323,57,69100799748580672714203597914,79228162514264337593543950336,true,121⟩,
  ⟨504793,531441,123,2242787531672958199780,2361183241434822606848,false,114⟩,
  ⟨52084,531441,50,118481518026314930945137,1208925819614629174706176,false,107⟩,
  ⟨229231,531441,124,2036940590746841103570,4722366482869645213696,false,106⟩,
  ⟨406378,1594323,125,2407375167802259672090,9444732965739290427392,false,116⟩,
  ⟨937819,1594323,126,364093078877985602353296137,618970019642690137449562112,false,123⟩,
  ⟨1469260,1594323,127,139261820986055252645625,151115727451828646838272,false,109⟩,
  ⟨111133,531441,89,252806609094607061468046,1208925819614629174706176,false,106⟩,
  ⟨288280,531441,128,20493183821858857907401,37778931862957161709568,false,106⟩,
  ⟨465427,531441,129,33086161109511245143924,37778931862957161709568,false,111⟩,
  ⟨170182,177147,9,1189268582900426317796454913,1237940039285380274899124224,false,116⟩,
  ⟨19279,531441,88,1370514607275603214904,37778931862957161709568,false,117⟩,
  ⟨196426,531441,10,14298615700406262222261256,38685626227668133590597632,false,114⟩,
  ⟨373573,1594323,130,8852156394193459229316,37778931862957161709568,false,105⟩,
  ⟨905014,1594323,39,87839267560840587124077465,154742504910672534362390528,false,119⟩,
  ⟨1436455,1594323,131,34038110969498233702361,37778931862957161709568,false,105⟩,
  ⟨78328,531441,132,91228957952569053900720106,618970019642690137449562112,false,123⟩,
  ⟨255475,531441,69,1135071936925757470640,2361183241434822606848,false,91⟩,
  ⟨432622,4782969,2,6998272746032812206487450,77371252455336267181195264,false,113⟩,
  ⟨2026945,4782969,2,2049293139446556329180367,4835703278458516698824704,false,109⟩,
  ⟨3621268,4782969,133,228824639516628868465954,302231454903657293676544,false,115⟩,
  ⟨964063,1594323,68,1427772086279618093256,2361183241434822606848,false,91⟩,
  ⟨1495504,1594323,87,2267989162760081710633099,2417851639229258349412352,false,99⟩,
  ⟨137377,531441,19,625013299138807127845416,2417851639229258349412352,false,110⟩,
  ⟨314524,531441,134,174678203802314442258,295147905179352825856,false,100⟩,
  ⟨491671,531441,24,2236914391958312694120317,2417851639229258349412352,false,110⟩,
  ⟨38962,59049,2,25525871363208003758756612,38685626227668133590597632,false,112⟩,
  ⟨58645,59049,31,614737281692224772623293588,618970019642690137449562112,true,124⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1778_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.leaf 3) (.leaf 4)) (.split (.leaf 5) (.leaf 6) (.leaf 7)) (.split (.leaf 8) (.split (.leaf 9) (.leaf 10) (.split (.leaf 11) (.leaf 12) (.leaf 13))) (.split (.leaf 14) (.leaf 15) (.leaf 16)))) (.split (.split (.split (.split (.split (.leaf 17) (.leaf 18) (.leaf 19)) (.leaf 20) (.leaf 21)) (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.leaf 25)) (.leaf 26) (.split (.split (.leaf 27) (.split (.leaf 28) (.leaf 29) (.split (.leaf 30) (.leaf 31) (.leaf 32))) (.split (.leaf 33) (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.leaf 37))) (.leaf 38) (.split (.leaf 39) (.leaf 40) (.split (.leaf 41) (.leaf 42) (.leaf 43))))) (.split (.leaf 44) (.split (.split (.split (.leaf 45) (.leaf 46) (.leaf 47)) (.split (.leaf 48) (.split (.leaf 49) (.leaf 50) (.leaf 51)) (.leaf 52)) (.leaf 53)) (.leaf 54) (.split (.leaf 55) (.leaf 56) (.leaf 57))) (.split (.leaf 58) (.split (.split (.split (.leaf 59) (.leaf 60) (.leaf 61)) (.leaf 62) (.split (.leaf 63) (.leaf 64) (.leaf 65))) (.split (.leaf 66) (.split (.leaf 67) (.leaf 68) (.leaf 69)) (.split (.leaf 70) (.leaf 71) (.leaf 72))) (.split (.split (.leaf 73) (.leaf 74) (.leaf 75)) (.leaf 76) (.leaf 77))) (.leaf 78))) (.leaf 79)) (.split (.leaf 80) (.split (.split (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.leaf 84) (.leaf 85)) (.split (.leaf 86) (.leaf 87) (.split (.leaf 88) (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.leaf 92))) (.split (.leaf 93) (.split (.leaf 94) (.split (.leaf 95) (.leaf 96) (.split (.leaf 97) (.leaf 98) (.leaf 99))) (.leaf 100)) (.leaf 101))) (.split (.split (.leaf 102) (.split (.leaf 103) (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.split (.leaf 107) (.leaf 108) (.leaf 109))) (.split (.leaf 110) (.leaf 111) (.leaf 112))) (.split (.leaf 113) (.split (.leaf 114) (.leaf 115) (.split (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.leaf 119) (.leaf 120))) (.leaf 121)) (.split (.split (.leaf 122) (.leaf 123) (.leaf 124)) (.split (.leaf 125) (.leaf 126) (.leaf 127)) (.split (.leaf 128) (.leaf 129) (.leaf 130))))))
theorem sector1778_2187 : Span 1778 2187 := section_paid cover1778_2187 paths (by decide +kernel)
private def cover1783_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 131) (.split (.split (.split (.leaf 132) (.split (.leaf 133) (.leaf 134) (.leaf 135)) (.split (.leaf 136) (.leaf 137) (.leaf 138))) (.split (.leaf 139) (.leaf 140) (.split (.leaf 141) (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.leaf 145))) (.split (.leaf 146) (.split (.leaf 147) (.split (.leaf 148) (.leaf 149) (.leaf 150)) (.split (.leaf 151) (.leaf 152) (.leaf 153))) (.leaf 154))) (.split (.split (.split (.leaf 155) (.leaf 156) (.leaf 157)) (.leaf 158) (.leaf 159)) (.split (.split (.split (.split (.leaf 160) (.leaf 161) (.leaf 162)) (.leaf 163) (.split (.leaf 164) (.leaf 165) (.leaf 166))) (.leaf 167) (.split (.leaf 168) (.split (.leaf 169) (.leaf 170) (.leaf 171)) (.leaf 172))) (.leaf 173) (.split (.leaf 174) (.leaf 175) (.leaf 176))) (.split (.leaf 177) (.split (.split (.leaf 178) (.leaf 179) (.leaf 180)) (.split (.leaf 181) (.split (.split (.leaf 182) (.leaf 183) (.split (.leaf 184) (.leaf 185) (.leaf 186))) (.leaf 187) (.leaf 188)) (.split (.leaf 189) (.leaf 190) (.leaf 191))) (.split (.leaf 192) (.leaf 193) (.leaf 194))) (.leaf 195))) (.leaf 196)) (.split (.split (.split (.split (.leaf 197) (.leaf 198) (.leaf 199)) (.split (.leaf 200) (.split (.split (.leaf 201) (.leaf 202) (.leaf 203)) (.leaf 204) (.leaf 205)) (.split (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.leaf 210))) (.leaf 211)) (.split (.leaf 212) (.leaf 213) (.leaf 214)) (.leaf 215)) (.split (.leaf 216) (.split (.leaf 217) (.split (.leaf 218) (.leaf 219) (.leaf 220)) (.split (.split (.split (.leaf 221) (.leaf 222) (.leaf 223)) (.leaf 224) (.leaf 225)) (.split (.leaf 226) (.leaf 227) (.leaf 228)) (.leaf 229))) (.split (.split (.leaf 230) (.leaf 231) (.split (.leaf 232) (.leaf 233) (.leaf 234))) (.split (.leaf 235) (.leaf 236) (.leaf 237)) (.leaf 238))) (.split (.split (.split (.leaf 239) (.leaf 240) (.split (.leaf 241) (.leaf 242) (.leaf 243))) (.split (.leaf 244) (.leaf 245) (.split (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.leaf 249) (.leaf 250))) (.split (.leaf 251) (.leaf 252) (.leaf 253))) (.leaf 254) (.leaf 255))))
theorem sector1783_2187 : Span 1783 2187 := section_paid cover1783_2187 paths (by decide +kernel)
#print axioms sector1778_2187
end CollatzConjecture.Row314Shared32DirectPage1036
