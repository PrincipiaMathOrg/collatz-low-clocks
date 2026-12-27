import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C0
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C67
import Collatz.Community.Ledger.Row314Common34C69
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C75
import Collatz.Community.Ledger.Row314Common34C80
import Collatz.Community.Ledger.Row314Common34C86
import Collatz.Community.Ledger.Row314Common34F12
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F35
import Collatz.Community.Ledger.Row314Common34F36
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet015
import Collatz.Community.Ledger.Row314Exact30ComplementWallet020
import Collatz.Community.Ledger.Row314Exact30ComplementWallet030
import Collatz.Community.Ledger.Row314Exact30ComplementWallet034
import Collatz.Community.Ledger.Row314Exact30ComplementWallet045
import Collatz.Community.Ledger.Row314Exact30ComplementWallet110
import Collatz.Community.Ledger.Row314Exact30PositiveWallet007
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0643
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p1 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p2 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p3 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p4 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p5 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p6 : Price := ⟨(5695480018,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry153 k⟩
private def p7 : Price := ⟨(8885118610,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1893 k⟩
private def p8 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p9 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p10 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p11 : Price := ⟨(13759942546,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry942 k⟩
private def p12 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p13 : Price := ⟨(33694294834,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet402 k⟩
private def p14 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p15 : Price := ⟨(3365065522,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1159 k⟩
private def p16 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p17 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p18 : Price := ⟨(26846026850098,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet717 k⟩
private def p19 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p20 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p21 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p22 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p23 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p24 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p25 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p26 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p27 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p28 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p29 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p30 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p31 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p32 : Price := ⟨(31754953522,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet79 k⟩
private def p33 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p34 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p35 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p36 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p37 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p38 : Price := ⟨(278866070578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet191 k⟩
private def p39 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p40 : Price := ⟨(55751129468722,89060441849856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def p41 : Price := ⟨(951670001458,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1140 k⟩
private def p42 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p43 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p44 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p45 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p46 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p47 : Price := ⟨(257504875570,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 k⟩
private def p48 : Price := ⟨(446905810,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry475 k⟩
private def p49 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p50 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p51 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p52 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p53 : Price := ⟨(54779877010,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2560 k⟩
private def p54 : Price := ⟨(130735163026,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry9 k⟩
private def p55 : Price := ⟨(72753104530,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry204 k⟩
private def p56 : Price := ⟨(183695067442,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet163 k⟩
private def p57 : Price := ⟨(36541304722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 k⟩
private def p58 : Price := ⟨(27663236146,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet846 k⟩
private def p59 : Price := ⟨(28394210962,12230590464),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry389 k⟩
private def p60 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p61 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p62 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p63 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p64 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p65 : Price := ⟨(30095672626,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet418 k⟩
private def p66 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p67 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p68 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p69 : Price := ⟨(8256179602,82556485632),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry752 k⟩
private def p70 : Price := ⟨(4515112594,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry467 k⟩
private def p71 : Price := ⟨(85268089234,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 k⟩
private def p72 : Price := ⟨(1276604434,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry679 k⟩
private def p73 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p74 : Price := ⟨(5018447890,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2780 k⟩
private def p75 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p76 : Price := ⟨(7930263250,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry83 k⟩
private def p77 : Price := ⟨(891233938,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1060 k⟩
private def p78 : Price := ⟨(2703173266,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry468 k⟩
private def p79 : Price := ⟨(15990728338,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1027 k⟩
private def p80 : Price := ⟨(25915270546,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1324 k⟩
private def p81 : Price := ⟨(392316562,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry227 k⟩
private def p82 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p83 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p84 : Price := ⟨(33684735250,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry339 k⟩
private def p85 : Price := ⟨(19664855506,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray2656 k⟩
private def p86 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p87 : Price := ⟨(114206746258,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2229 k⟩
private def p88 : Price := ⟨(4057777810,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry218 k⟩
private def p89 : Price := ⟨(135013846834,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet98 k⟩
private def p90 : Price := ⟨(21139435666,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray822 k⟩
private def p91 : Price := ⟨(100706354428978,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray185 k⟩
private def p92 : Price := ⟨(39270972466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet267 k⟩
private def p93 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p94 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p95 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p96 : Price := ⟨(47851162642,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2565 k⟩
private def p97 : Price := ⟨(13496057385778,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray374 k⟩
private def p98 : Price := ⟨(3600452735794,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray483 k⟩
private def p99 : Price := ⟨(8548255060786,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray741 k⟩
private def p100 : Price := ⟨(421141906,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry341 k⟩
private def p101 : Price := ⟨(5327818642,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry62 k⟩
private def p102 : Price := ⟨(51101107858,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1271 k⟩
private def p103 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p104 : Price := ⟨(1716766354,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2413 k⟩
private def p105 : Price := ⟨(30707795602,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2144 k⟩
private def p106 : Price := ⟨(19139868370,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry199 k⟩
private def p107 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p108 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p109 : Price := ⟨(4704077458,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry30 k⟩
private def p110 : Price := ⟨(1080198802,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry29 k⟩
private def p111 : Price := ⟨(3496117906,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry236 k⟩
private def p112 : Price := ⟨(30486242962,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2387 k⟩
private def p113 : Price := ⟨(226698193810,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry78 k⟩
private def p114 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p115 : Price := ⟨(5308057234,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry237 k⟩
private def p116 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p117 : Price := ⟨(23821246162,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry505 k⟩
private def p118 : Price := ⟨(211915262098,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry164 k⟩
private def p119 : Price := ⟨(2257630930,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry31 k⟩
private def p120 : Price := ⟨(5912037010,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry32 k⟩
private def p121 : Price := ⟨(67715090578,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry162 k⟩
private def p122 : Price := ⟨(17019455122,48922361856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1090 k⟩
private def p123 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123]
private def entries : Array Entry := #[
  ⟨1124,19683,0,263398160608626324,4611686018427387904,false,89⟩,
  ⟨7685,59049,1,20139670213097136252112780,154742504910672534362390528,false,119⟩,
  ⟨27368,59049,2,573764041466570514983227514,1237940039285380274899124224,false,117⟩,
  ⟨47051,59049,3,30825335038386373123426616,38685626227668133590597632,false,117⟩,
  ⟨14246,19683,4,111999845609515586877135183,154742504910672534362390528,true,122⟩,
  ⟨3311,59049,5,4236944551726663955469,75557863725914323419136,true,106⟩,
  ⟨22994,59049,6,1795831245546352443,4611686018427387904,false,94⟩,
  ⟨42677,531441,7,6067650411370690322396,75557863725914323419136,false,103⟩,
  ⟨219824,1594323,4,174782827213377131591174425764,1267650600228229401496703205376,true,135⟩,
  ⟨751265,4782969,8,12152771551299104792414166,77371252455336267181195264,true,111⟩,
  ⟨2345588,4782969,9,1185724657387849807900376,2417851639229258349412352,false,107⟩,
  ⟨3939911,4782969,10,7966700815190410364151352,9671406556917033397649408,false,110⟩,
  ⟨1282706,1594323,11,3799361092468835659035,4722366482869645213696,false,103⟩,
  ⟨396971,531441,8,28897054495733882505465589,38685626227668133590597632,true,110⟩,
  ⟨101726,177147,2,355441916390742797846380154,618970019642690137449562112,false,116⟩,
  ⟨160775,177147,10,140441314067909877582399916,154742504910672534362390528,false,114⟩,
  ⟨9872,177147,4,2155906174889800040644431,38685626227668133590597632,true,120⟩,
  ⟨68921,1594323,2,1672346101938427174538206,38685626227668133590597632,false,112⟩,
  ⟨600362,1594323,12,14226127777826632524157,37778931862957161709568,false,104⟩,
  ⟨1131803,1594323,13,1716422724190657264683547,2417851639229258349412352,false,113⟩,
  ⟨246068,1594323,14,2985374508061887675635660,19342813113834066795298816,false,115⟩,
  ⟨777509,1594323,9,37731915517359639762939608,77371252455336267181195264,false,112⟩,
  ⟨1308950,1594323,2,1985072906327241525729368,2417851639229258349412352,false,108⟩,
  ⟨423215,531441,3,15403727895463685292006654,19342813113834066795298816,false,116⟩,
  ⟨127970,177147,15,3493290457500236137630539,4835703278458516698824704,false,116⟩,
  ⟨29555,59049,2,4840731816806361163034607,9671406556917033397649408,false,110⟩,
  ⟨49238,59049,16,8064534002445372295584409,9671406556917033397649408,false,115⟩,
  ⟨16433,59049,2,86128971510837986389371092,309485009821345068724781056,true,115⟩,
  ⟨36116,531441,1,10516146747293685701720666,154742504910672534362390528,false,119⟩,
  ⟨213263,531441,17,62096981717517863822517545,154742504910672534362390528,false,121⟩,
  ⟨390410,531441,10,888107942872984702682122,1208925819614629174706176,false,107⟩,
  ⟨95165,1594323,18,591141512619415006051266860,9903520314283042199192993792,false,134⟩,
  ⟨626606,1594323,12,121634842209805075180695773,309485009821345068724781056,false,117⟩,
  ⟨1158047,4782969,19,76730542813953171258808101821,316912650057057350374175801344,false,133⟩,
  ⟨2752370,4782969,20,695679065067185547066496,1208925819614629174706176,false,114⟩,
  ⟨4346693,4782969,1,137331792284007742329402,151115727451828646838272,false,109⟩,
  ⟨272312,531441,3,604939219469141056285,1180591620717411303424,false,102⟩,
  ⟨449459,4782969,21,113603670437919648133892,1208925819614629174706176,false,113⟩,
  ⟨2043782,4782969,2,132244209572555786163870622,309485009821345068724781056,false,115⟩,
  ⟨3638105,4782969,22,114944277105959053908917,151115727451828646838272,false,104⟩,
  ⟨980900,1594323,23,23801161104596330751052877,38685626227668133590597632,true,117⟩,
  ⟨1512341,4782969,4,47781731571812988647463,151115727451828646838272,true,112⟩,
  ⟨3106664,4782969,24,196307281444845075187108,302231454903657293676544,false,105⟩,
  ⟨4700987,4782969,25,9505635191874053538537230,9671406556917033397649408,false,117⟩,
  ⟨154214,531441,26,44903370060776471115585415,154742504910672534362390528,false,113⟩,
  ⟨331361,1594323,9,125630475300782095359872,604462909807314587353088,false,105⟩,
  ⟨862802,1594323,27,5111220498487817049128,9444732965739290427392,true,101⟩,
  ⟨1394243,4782969,28,11276922634787381054476463,38685626227668133590597632,false,112⟩,
  ⟨2988566,4782969,29,6043032844335856396168991,9671406556917033397649408,false,112⟩,
  ⟨4582889,4782969,30,72397148671678652568115,75557863725914323419136,false,108⟩,
  ⟨508508,531441,31,37016260000306206839294722,38685626227668133590597632,true,110⟩,
  ⟨55799,59049,2,2284783682747927334941838,2417851639229258349412352,false,108⟩,
  ⟨5498,4782969,32,2714268498835937503,2361183241434822606848,false,106⟩,
  ⟨1599821,4782969,2,3392059295043675102969866459614,10141204801825835211973625643008,false,130⟩,
  ⟨3194144,4782969,33,51669776120394034120898506,77371252455336267181195264,false,125⟩,
  ⟨536939,1594323,2,833831709939893025942509170,2475880078570760549798248448,false,118⟩,
  ⟨1068380,4782969,34,540079775215976522094802,2417851639229258349412352,false,116⟩,
  ⟨2662703,4782969,35,1346030321625729305232260,2417851639229258349412352,false,108⟩,
  ⟨4257026,4782969,36,134498804252217630523105,151115727451828646838272,false,112⟩,
  ⟨182645,531441,31,103870655611878097895743,302231454903657293676544,true,103⟩,
  ⟨359792,531441,1,104762610643505764243423539,154742504910672534362390528,false,119⟩,
  ⟨64547,531441,34,573564219964563009910,4722366482869645213696,true,107⟩,
  ⟨241694,1594323,2,23458462443340992943186325,154742504910672534362390528,true,114⟩,
  ⟨773135,4782969,16,1600838344822723649364969369,9903520314283042199192993792,false,125⟩,
  ⟨2367458,4782969,37,76593934108079235142124519,154742504910672534362390528,true,116⟩,
  ⟨3961781,4782969,31,525003854144730780724925898522,633825300114114700748351602688,true,124⟩,
  ⟨1304576,4782969,3,84413421589192899456520007,309485009821345068724781056,false,120⟩,
  ⟨2898899,4782969,31,1500600732237130045584909539,2475880078570760549798248448,true,116⟩,
  ⟨4493222,4782969,19,19053724399703792808080663410591,20282409603651670423947251286016,false,139⟩,
  ⟨418841,531441,2,60978111150123578475177930,77371252455336267181195264,false,113⟩,
  ⟨123596,531441,38,562315062758440522120224,2417851639229258349412352,false,116⟩,
  ⟨300743,531441,23,2672393767906627549331,4722366482869645213696,false,104⟩,
  ⟨477890,531441,39,16587952847121781069,18446744073709551616,true,96⟩,
  ⟨25181,59049,40,1966634431414033476,4611686018427387904,false,102⟩,
  ⟨44864,531441,41,778636245382925061,9223372036854775808,false,100⟩,
  ⟨222011,1594323,4,21548061148147504864638355,154742504910672534362390528,true,122⟩,
  ⟨753452,1594323,1,9141112014796460373179292,19342813113834066795298816,false,116⟩,
  ⟨1284893,4782969,31,649529849419770109928291,2417851639229258349412352,true,106⟩,
  ⟨2879216,4782969,35,46575372666544732578103753,77371252455336267181195264,false,113⟩,
  ⟨4473539,4782969,9,35334858472488682440674,37778931862957161709568,false,101⟩,
  ⟨399158,1594323,3,19370836402444448785785287,77371252455336267181195264,false,118⟩,
  ⟨930599,1594323,2,22580626943778268923091806,38685626227668133590597632,false,112⟩,
  ⟨1462040,1594323,12,554309932598973647707672,604462909807314587353088,false,108⟩,
  ⟨103913,1594323,12,315176668030830512292184,4835703278458516698824704,false,111⟩,
  ⟨635354,4782969,2,2631103502814325525936936434,19807040628566084398385987584,false,121⟩,
  ⟨2229677,4782969,4,2308362594750755081349731103,4951760157141521099596496896,true,127⟩,
  ⟨3824000,4782969,42,3866161439255789825405496,4835703278458516698824704,true,114⟩,
  ⟨1166795,1594323,8,3538978853669841644841882,4835703278458516698824704,true,107⟩,
  ⟨281060,1594323,20,6659976814874992456122,37778931862957161709568,false,109⟩,
  ⟨812501,4782969,43,410729687520584100109787,2417851639229258349412352,false,115⟩,
  ⟨2406824,4782969,2,4866720935721347532988948,9671406556917033397649408,false,110⟩,
  ⟨4001147,4782969,24,31603605942813901037260,37778931862957161709568,false,102⟩,
  ⟨1343942,1594323,2,2087054959586821205470013338,2475880078570760549798248448,false,118⟩,
  ⟨458207,1594323,25,694888698288583778237729,2417851639229258349412352,false,115⟩,
  ⟨989648,1594323,44,96053711660693539928011514,154742504910672534362390528,false,113⟩,
  ⟨1521089,1594323,1,2306789791108089344512630,2417851639229258349412352,false,113⟩,
  ⟨162962,1594323,45,1977107157820880078624175,19342813113834066795298816,false,118⟩,
  ⟨694403,1594323,35,1053088941137362792965485,2417851639229258349412352,false,108⟩,
  ⟨1225844,4782969,21,1239359658364743717401920,4835703278458516698824704,false,115⟩,
  ⟨2820167,4782969,2,45620172018947988538829738,77371252455336267181195264,false,113⟩,
  ⟨4414490,4782969,46,4570277728259844966350602701,4951760157141521099596496896,false,123⟩,
  ⟨340109,4782969,47,1375436204971184722330236,19342813113834066795298816,false,119⟩,
  ⟨1934432,4782969,31,1001349193759898494391023971,2475880078570760549798248448,true,116⟩,
  ⟨3528755,4782969,8,28541289895054458505058690,38685626227668133590597632,true,110⟩,
  ⟨871550,1594323,3,165217390409243381751412,302231454903657293676544,false,110⟩,
  ⟨1402991,1594323,10,265961208710462479643593,302231454903657293676544,false,105⟩,
  ⟨517256,1594323,3,100408161152099652085710566,309485009821345068724781056,false,120⟩,
  ⟨1048697,1594323,10,203569831092548008327304251,309485009821345068724781056,false,115⟩,
  ⟨1580138,1594323,38,9585359407281136392778277,9671406556917033397649408,false,118⟩,
  ⟨12059,59049,48,941815316207947275,4611686018427387904,false,88⟩,
  ⟨31742,1594323,2,3080848627943786772007326,154742504910672534362390528,false,114⟩,
  ⟨563183,4782969,49,145764489595114573047477972,1237940039285380274899124224,false,117⟩,
  ⟨2157506,4782969,28,69801396169613499751731427,154742504910672534362390528,false,114⟩,
  ⟨3751829,4782969,2,30345557784959419468131806,38685626227668133590597632,false,112⟩,
  ⟨1094624,4782969,50,17707086428065357168932917,77371252455336267181195264,false,115⟩,
  ⟨2688947,4782969,37,43497503913177446229331339,77371252455336267181195264,false,115⟩,
  ⟨4283270,4782969,51,69287921398289535289729760,77371252455336267181195264,false,115⟩,
  ⟨208889,1594323,44,2534307535585647434867450,19342813113834066795298816,false,110⟩,
  ⟨740330,4782969,52,191614120679758286932630721,1237940039285380274899124224,true,123⟩,
  ⟨2334653,4782969,46,37766300027596981993687728,77371252455336267181195264,false,117⟩,
  ⟨3928976,4782969,27,4067629920813380547461520816,4951760157141521099596496896,false,120⟩,
  ⟨1271771,1594323,53,120543095922981968477083,151115727451828646838272,false,111⟩,
  ⟨386036,531441,24,1756315872254370571212592,2417851639229258349412352,false,108⟩,
  ⟨90791,1594323,54,8403828156971217162,147573952589676412928,false,98⟩,
  ⟨622232,1594323,55,57595145686863354805,147573952589676412928,false,98⟩,
  ⟨1153673,1594323,4,13996715306746575906155635,19342813113834066795298816,true,119⟩,
  ⟨267938,531441,10,38094234624412564035034,75557863725914323419136,false,103⟩,
  ⟨445085,531441,56,123594119530697926773,147573952589676412928,false,102⟩,
  ⟨149840,531441,57,41608590314211030702,147573952589676412928,true,100⟩,
  ⟨326987,531441,58,1487665690117786310166921,2417851639229258349412352,false,114⟩,
  ⟨504134,531441,59,286702029565942386663045,302231454903657293676544,false,102⟩,
  ⟨51425,177147,60,21420120863073098017,73786976294838206464,false,84⟩,
  ⟨110474,4782969,37,28593210156580637563198614,1237940039285380274899124224,false,119⟩,
  ⟨1704797,4782969,51,441239889918374062529573355,1237940039285380274899124224,false,119⟩,
  ⟨3299120,4782969,50,853886569680167487495948096,1237940039285380274899124224,false,119⟩,
  ⟨641915,1594323,61,1901345482755795813201,4722366482869645213696,false,106⟩,
  ⟨1173356,1594323,62,7117757734322880957987070,9671406556917033397649408,false,117⟩,
  ⟨287621,4782969,63,9305355155153043931043864,154742504910672534362390528,true,109⟩,
  ⟨1881944,4782969,27,974179042006035552829451314,2475880078570760549798248448,false,119⟩,
  ⟨3476267,4782969,17,28791558424473958444195223900,39614081257132168796771975168,false,129⟩,
  ⟨819062,1594323,4,635975203485466479311428447,1237940039285380274899124224,true,125⟩,
  ⟨1350503,1594323,4,16777950131956158468444829479,19807040628566084398385987584,true,129⟩,
  ⟨464768,4782969,26,60146236162934032666751760,618970019642690137449562112,false,115⟩,
  ⟨2059091,4782969,3,8527026433402583844797974983,19807040628566084398385987584,false,126⟩,
  ⟨3653414,4782969,10,15129373309591278644259970844,19807040628566084398385987584,false,121⟩,
  ⟨996209,1594323,2,198022168765285790967522307990,316912650057057350374175801344,false,125⟩,
  ⟨1527650,1594323,64,9266959191415555046353605,9671406556917033397649408,false,118⟩,
  ⟨169523,1594323,8,131629261554385626574748566,1237940039285380274899124224,true,115⟩,
  ⟨700964,1594323,65,2126077895766324420082507,4835703278458516698824704,true,114⟩,
  ⟨1232405,1594323,66,29903831908686639890859309,38685626227668133590597632,false,116⟩,
  ⟨346670,1594323,67,131434645902498421987405,604462909807314587353088,false,105⟩,
  ⟨878111,1594323,68,5326756520078985884348291,9671406556917033397649408,false,116⟩,
  ⟨1409552,4782969,2,1425093117619666169483014,4835703278458516698824704,false,109⟩,
  ⟨3003875,4782969,8,407618462874299512575243667227990,649037107316853453566312041152512,true,134⟩,
  ⟨4598198,4782969,9,2380234395268442778640802274,2475880078570760549798248448,false,117⟩,
  ⟨523817,4782969,3,8473480167963498122617423,77371252455336267181195264,false,118⟩,
  ⟨2118140,4782969,12,35086231196749401275408838877,79228162514264337593543950336,false,125⟩,
  ⟨3712463,4782969,68,7871439193792535100576869665946,10141204801825835211973625643008,false,136⟩,
  ⟨1055258,1594323,69,95387656221171065,144115188075855872,false,79⟩,
  ⟨1586699,1594323,8,19712326521373356157094604758,19807040628566084398385987584,true,119⟩,
  ⟨18620,19683,2,9149191807687398268187546,9671406556917033397649408,false,110⟩,
  ⟨1554,19683,70,5826340279984448511,73786976294838206464,false,92⟩,
  ⟨8115,59049,71,81125330786481379554,590295810358705651712,false,102⟩,
  ⟨27798,531441,72,494027734944088764668,9444732965739290427392,false,105⟩,
  ⟨204945,14348907,73,565807268783863736330600781,39614081257132168796771975168,false,130⟩,
  ⟨4987914,14348907,46,26895509806955572920419116,77371252455336267181195264,false,117⟩,
  ⟨9770883,43046721,10,561983224448721727795386907,2475880078570760549798248448,false,118⟩,
  ⟨24119790,43046721,3,1387276583972308577728136390,2475880078570760549798248448,false,123⟩,
  ⟨38468697,43046721,19,69142810734246732114402688,77371252455336267181195264,false,121⟩,
  ⟨1799268,4782969,31,1862764444841122600989473883,4951760157141521099596496896,true,117⟩,
  ⟨3393591,4782969,31,878337790972074075213743303,1237940039285380274899124224,true,115⟩,
  ⟨736386,1594323,31,71472496763406887601167507,154742504910672534362390528,true,112⟩,
  ⟨1267827,1594323,24,120169269271124087619106,151115727451828646838272,false,104⟩,
  ⟨382092,531441,30,434593048241298072507441,604462909807314587353088,false,111⟩,
  ⟨86847,531441,74,1543442508915121034378,9444732965739290427392,false,104⟩,
  ⟨263994,1594323,75,390973902569018153625,2361183241434822606848,false,109⟩,
  ⟨795435,1594323,76,294508745761823088977,590295810358705651712,false,102⟩,
  ⟨1326876,1594323,29,7860384254102266232764,9444732965739290427392,false,102⟩,
  ⟨441141,531441,8,15679862305482629305277,18889465931478580854784,true,99⟩,
  ⟨145896,177147,52,7965257573026262950159613,9671406556917033397649408,true,116⟩,
  ⟨47481,59049,77,59331983878202310087,73786976294838206464,false,92⟩,
  ⟨14676,19683,78,55017657809876586154,73786976294838206464,false,92⟩,
  ⟨3741,59049,79,4674964400544379372,73786976294838206464,false,92⟩,
  ⟨23424,531441,80,52036663405316352345,1180591620717411303424,false,101⟩,
  ⟨200571,1594323,8,38021734710993361364198,302231454903657293676544,true,103⟩,
  ⟨732012,1594323,81,8672847063263278703524,18889465931478580854784,false,99⟩,
  ⟨1263453,1594323,68,3742333926772368080446,4722366482869645213696,false,105⟩,
  ⟨377718,531441,82,26851127804274897748097,37778931862957161709568,false,101⟩,
  ⟨82473,1594323,83,125073756263557383549764,2417851639229258349412352,true,113⟩,
  ⟨613914,1594323,84,7273627364635235677243,18889465931478580854784,true,107⟩,
  ⟨1145355,1594323,85,848132250528839330969,1180591620717411303424,false,100⟩,
  ⟨259620,531441,3,18455809612506639590415,37778931862957161709568,false,107⟩,
  ⟨436767,531441,14,15524393450079513413470,18889465931478580854784,false,105⟩,
  ⟨141522,177147,1,7726457411127076940341304,9671406556917033397649408,false,115⟩,
  ⟨43107,1594323,57,1021464309199388767111,37778931862957161709568,true,108⟩,
  ⟨574548,1594323,86,13614441596851776003633,37778931862957161709568,false,100⟩,
  ⟨1105989,1594323,87,104829675538016652960626,151115727451828646838272,false,108⟩,
  ⟨220254,531441,88,1002071693776035426422864,2417851639229258349412352,false,106⟩,
  ⟨397401,4782969,16,205712752661138569621084057,2475880078570760549798248448,false,123⟩,
  ⟨1991724,4782969,4,32218941005772669361057289,77371252455336267181195264,true,121⟩,
  ⟨3586047,4782969,89,3540610259453415430997,4722366482869645213696,false,110⟩,
  ⟨928842,1594323,90,22009759788620034161315,37778931862957161709568,true,103⟩,
  ⟨1460283,1594323,8,17301368538136210698918,18889465931478580854784,true,99⟩,
  ⟨102156,531441,31,7436341272045870469299683,38685626227668133590597632,true,110⟩,
  ⟨279303,531441,91,1240939331945917663543,2361183241434822606848,false,115⟩,
  ⟨456450,531441,60,259584052790296558825763,302231454903657293676544,false,96⟩,
  ⟨161205,1594323,92,238743981653467176229,2361183241434822606848,false,104⟩,
  ⟨692646,1594323,93,1050424383622903171596466,2417851639229258349412352,false,108⟩,
  ⟨1224087,1594323,94,1856374930032655954733917,2417851639229258349412352,false,108⟩,
  ⟨338352,531441,95,1539372058049203948514492,2417851639229258349412352,true,114⟩,
  ⟨515499,1594323,96,381725684319491655542,1180591620717411303424,false,104⟩,
  ⟨1046940,4782969,97,16151171344971432430,73786976294838206464,false,105⟩,
  ⟨2641263,4782969,98,40746830109917501252,73786976294838206464,false,105⟩,
  ⟨4235586,4782969,99,65342488874863570073,73786976294838206464,false,105⟩,
  ⟨1578381,1594323,31,299209411788228059603187,302231454903657293676544,true,103⟩,
  ⟨10302,59049,100,51494069288772275920,295147905179352825856,true,87⟩,
  ⟨29985,177147,101,12789478771076825702885,75557863725914323419136,true,106⟩,
  ⟨89034,531441,8,1620285156112281607506422,9671406556917033397649408,true,108⟩,
  ⟨266181,531441,24,37844432357431974531684,75557863725914323419136,false,103⟩,
  ⟨443328,531441,102,31515193466368374502367,37778931862957161709568,false,106⟩,
  ⟨148083,177147,52,31580693960843187324488,37778931862957161709568,true,108⟩,
  ⟨49668,177147,103,5296199240711270965142,18889465931478580854784,false,99⟩,
  ⟨108717,531441,50,494621349740265155558543,2417851639229258349412352,false,110⟩,
  ⟨285864,531441,17,20321435877344030292124,37778931862957161709568,false,109⟩,
  ⟨463011,1594323,104,171429235234356341295,590295810358705651712,false,98⟩,
  ⟨994452,1594323,105,368194505353924891865,590295810358705651712,false,98⟩,
  ⟨1525893,1594323,106,18078712815151790157963,18889465931478580854784,false,102⟩,
  ⟨167766,177147,107,17889176528363658201664,18889465931478580854784,false,99⟩,
  ⟨16863,59049,2,707061348096211707274718289,2475880078570760549798248448,false,118⟩,
  ⟨36546,531441,16,20783890891110549007257,302231454903657293676544,false,110⟩,
  ⟨213693,1594323,5,162036945589772862532592,1208925819614629174706176,true,110⟩,
  ⟨745134,4782969,4,6026797000476258710414031,38685626227668133590597632,true,120⟩,
  ⟨2339457,4782969,16,151376045944258425924905204,309485009821345068724781056,false,120⟩,
  ⟨3933780,4782969,35,124285994084329483479735,151115727451828646838272,false,104⟩,
  ⟨1276575,1594323,108,1935974983999051291340079,2417851639229258349412352,true,109⟩,
  ⟨390840,1594323,31,4741792586529039888887962,19342813113834066795298816,true,109⟩,
  ⟨922281,1594323,44,179030351324912994463798010,309485009821345068724781056,false,114⟩,
  ⟨1453722,1594323,24,70548005316340337676348866,77371252455336267181195264,false,113⟩,
  ⟨95595,177147,109,163095490974550744913966,302231454903657293676544,false,104⟩,
  ⟨154644,177147,110,263839309275769842806148,302231454903657293676544,false,104⟩,
  ⟨56229,177147,111,95932945440404679652512,302231454903657293676544,false,104⟩,
  ⟨115278,177147,112,48016788022857367564,73786976294838206464,false,92⟩,
  ⟨174327,177147,113,36306223393901718192,36893488147419103232,false,98⟩,
  ⟨5928,19683,114,22223446123281827726,73786976294838206464,false,92⟩,
  ⟨12489,59049,2,16364463242426151616690641,77371252455336267181195264,false,113⟩,
  ⟨32172,177147,115,3430572975873880263434,18889465931478580854784,false,100⟩,
  ⟨91221,177147,44,75992668903906827200,147573952589676412928,false,93⟩,
  ⟨150270,177147,116,32047100527052534999915,37778931862957161709568,false,110⟩,
  ⟨51855,177147,117,86396914434624137544,295147905179352825856,false,100⟩,
  ⟨110904,177147,118,11825891167642138421115,18889465931478580854784,true,108⟩,
  ⟨169953,531441,119,6040793270489444013126,18889465931478580854784,false,107⟩,
  ⟨347100,531441,120,12337281914315637631387,18889465931478580854784,false,100⟩,
  ⟨524247,1594323,121,12422513705427887499765,37778931862957161709568,true,109⟩,
  ⟨1055688,1594323,24,3201982847114275166244923,4835703278458516698824704,false,109⟩,
  ⟨1587129,1594323,122,1175264633772895686650,1180591620717411303424,false,96⟩,
  ⟨19050,19683,123,71414763653173965368,73786976294838206464,false,92⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1124_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 0) (.split (.leaf 1) (.leaf 2) (.leaf 3)) (.leaf 4)) (.split (.split (.leaf 5) (.leaf 6) (.split (.split (.leaf 7) (.split (.leaf 8) (.split (.leaf 9) (.leaf 10) (.leaf 11)) (.leaf 12)) (.leaf 13)) (.leaf 14) (.leaf 15))) (.split (.split (.leaf 16) (.split (.split (.leaf 17) (.leaf 18) (.leaf 19)) (.split (.leaf 20) (.leaf 21) (.leaf 22)) (.leaf 23)) (.leaf 24)) (.leaf 25) (.leaf 26)) (.split (.leaf 27) (.split (.split (.leaf 28) (.leaf 29) (.leaf 30)) (.split (.split (.leaf 31) (.leaf 32) (.split (.leaf 33) (.leaf 34) (.leaf 35))) (.leaf 36) (.split (.split (.leaf 37) (.leaf 38) (.leaf 39)) (.leaf 40) (.split (.leaf 41) (.leaf 42) (.leaf 43)))) (.split (.leaf 44) (.split (.leaf 45) (.leaf 46) (.split (.leaf 47) (.leaf 48) (.leaf 49))) (.leaf 50))) (.leaf 51))) (.split (.split (.split (.split (.split (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55) (.split (.leaf 56) (.leaf 57) (.leaf 58))) (.leaf 59) (.leaf 60)) (.split (.leaf 61) (.split (.leaf 62) (.split (.leaf 63) (.leaf 64) (.leaf 65)) (.split (.leaf 66) (.leaf 67) (.leaf 68))) (.leaf 69)) (.split (.leaf 70) (.leaf 71) (.leaf 72))) (.leaf 73) (.split (.split (.leaf 74) (.split (.leaf 75) (.leaf 76) (.split (.leaf 77) (.leaf 78) (.leaf 79))) (.split (.leaf 80) (.leaf 81) (.leaf 82))) (.split (.split (.leaf 83) (.split (.leaf 84) (.leaf 85) (.leaf 86)) (.leaf 87)) (.split (.leaf 88) (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.leaf 92)) (.split (.leaf 93) (.leaf 94) (.leaf 95))) (.split (.split (.leaf 96) (.leaf 97) (.split (.leaf 98) (.leaf 99) (.leaf 100))) (.split (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.leaf 104) (.leaf 105)) (.split (.leaf 106) (.leaf 107) (.leaf 108))))) (.split (.leaf 109) (.split (.split (.split (.leaf 110) (.split (.leaf 111) (.leaf 112) (.leaf 113)) (.split (.leaf 114) (.leaf 115) (.leaf 116))) (.split (.leaf 117) (.split (.leaf 118) (.leaf 119) (.leaf 120)) (.leaf 121)) (.leaf 122)) (.split (.split (.leaf 123) (.leaf 124) (.leaf 125)) (.leaf 126) (.leaf 127)) (.split (.leaf 128) (.leaf 129) (.leaf 130))) (.split (.leaf 131) (.split (.split (.split (.leaf 132) (.leaf 133) (.leaf 134)) (.leaf 135) (.leaf 136)) (.split (.split (.leaf 137) (.leaf 138) (.leaf 139)) (.leaf 140) (.leaf 141)) (.split (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.leaf 145) (.leaf 146))) (.split (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.split (.leaf 150) (.leaf 151) (.split (.leaf 152) (.leaf 153) (.leaf 154))) (.split (.split (.leaf 155) (.leaf 156) (.leaf 157)) (.leaf 158) (.leaf 159))))) (.leaf 160)))
theorem sector1124_2187 : Span 1124 2187 := section_paid cover1124_2187 paths (by decide +kernel)
private def cover1554_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 161) (.split (.leaf 162) (.split (.split (.leaf 163) (.split (.split (.split (.leaf 164) (.leaf 165) (.split (.leaf 166) (.leaf 167) (.leaf 168))) (.leaf 169) (.leaf 170)) (.leaf 171) (.leaf 172)) (.leaf 173)) (.split (.leaf 174) (.split (.leaf 175) (.leaf 176) (.leaf 177)) (.leaf 178)) (.leaf 179)) (.leaf 180)) (.leaf 181)) (.split (.split (.leaf 182) (.split (.split (.leaf 183) (.split (.leaf 184) (.leaf 185) (.leaf 186)) (.leaf 187)) (.split (.split (.leaf 188) (.leaf 189) (.leaf 190)) (.leaf 191) (.leaf 192)) (.leaf 193)) (.split (.split (.split (.leaf 194) (.leaf 195) (.leaf 196)) (.leaf 197) (.split (.split (.leaf 198) (.leaf 199) (.leaf 200)) (.leaf 201) (.leaf 202))) (.split (.leaf 203) (.leaf 204) (.leaf 205)) (.split (.split (.leaf 206) (.leaf 207) (.leaf 208)) (.leaf 209) (.split (.leaf 210) (.split (.leaf 211) (.leaf 212) (.leaf 213)) (.leaf 214))))) (.split (.leaf 215) (.split (.leaf 216) (.split (.leaf 217) (.leaf 218) (.leaf 219)) (.leaf 220)) (.split (.leaf 221) (.split (.leaf 222) (.leaf 223) (.split (.leaf 224) (.leaf 225) (.leaf 226))) (.leaf 227))) (.split (.leaf 228) (.split (.split (.leaf 229) (.split (.leaf 230) (.split (.leaf 231) (.leaf 232) (.leaf 233)) (.leaf 234)) (.split (.leaf 235) (.leaf 236) (.leaf 237))) (.leaf 238) (.leaf 239)) (.split (.leaf 240) (.leaf 241) (.leaf 242)))) (.split (.leaf 243) (.split (.leaf 244) (.split (.leaf 245) (.leaf 246) (.leaf 247)) (.split (.leaf 248) (.leaf 249) (.split (.leaf 250) (.leaf 251) (.split (.leaf 252) (.leaf 253) (.leaf 254))))) (.leaf 255)))
theorem sector1554_2187 : Span 1554 2187 := section_paid cover1554_2187 paths (by decide +kernel)
#print axioms sector1124_2187
end CollatzConjecture.Row314Shared32DirectPage0643
