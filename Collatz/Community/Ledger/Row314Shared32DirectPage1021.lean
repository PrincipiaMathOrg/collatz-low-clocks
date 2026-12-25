import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry1
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C15
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C48
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C68
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C80
import Collatz.Community.Ledger.Row314Common34F20
import Collatz.Community.Ledger.Row314Common34F23
import Collatz.Community.Ledger.Row314Common34F36
import Collatz.Community.Ledger.Row314Exact30ComplementWallet182
import Collatz.Community.Ledger.Row314Exact30PositiveWallet004
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry014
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
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage1021
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p1 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p2 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p3 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p4 : Price := ⟨(15467923090,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry228 k⟩
private def p5 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p6 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p7 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p8 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p9 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p10 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p11 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p12 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p13 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p14 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p15 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p16 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p17 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p18 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p19 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p20 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p21 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p22 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p23 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p24 : Price := ⟨(23906129554,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2199 k⟩
private def p25 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p26 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p27 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p28 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p29 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p30 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p31 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p32 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p33 : Price := ⟨(2908704816946,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet108 k⟩
private def p34 : Price := ⟨(7677159058,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry610 k⟩
private def p35 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p36 : Price := ⟨(4053280402,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry611 k⟩
private def p37 : Price := ⟨(7536119698,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry143 k⟩
private def p38 : Price := ⟨(16607916946,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry1.carry182 k⟩
private def p39 : Price := ⟨(5569128082,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1536 k⟩
private def p40 : Price := ⟨(20064642706,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1663 k⟩
private def p41 : Price := ⟨(895361842,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet254 k⟩
private def p42 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p43 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p44 : Price := ⟨(52042125106,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet659 k⟩
private def p45 : Price := ⟨(15317075602,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2438 k⟩
private def p46 : Price := ⟨(6391318834,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet392 k⟩
private def p47 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p48 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p49 : Price := ⟨(8069318290,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1732 k⟩
private def p50 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p51 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p52 : Price := ⟨(23623395922,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry69 k⟩
private def p53 : Price := ⟨(4407660329266,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1183 k⟩
private def p54 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p55 : Price := ⟨(369337618,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry481 k⟩
private def p56 : Price := ⟨(43220873746,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry288 k⟩
private def p57 : Price := ⟨(446905810,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry475 k⟩
private def p58 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p59 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p60 : Price := ⟨(5539488300082,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet739 k⟩
private def p61 : Price := ⟨(67715090578,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry162 k⟩
private def p62 : Price := ⟨(924444531154738,7599824371187712),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray4373 k⟩
private def p63 : Price := ⟨(22884277517362,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray112 k⟩
private def p64 : Price := ⟨(6204261394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry864 k⟩
private def p65 : Price := ⟨(10802599570,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry525 k⟩
private def p66 : Price := ⟨(9878928274,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry404 k⟩
private def p67 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p68 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p69 : Price := ⟨(4679452306,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry329 k⟩
private def p70 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p71 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p72 : Price := ⟨(113479359634,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1968 k⟩
private def p73 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p74 : Price := ⟨(22181406418,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2573 k⟩
private def p75 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p76 : Price := ⟨(205663380274,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet668 k⟩
private def p77 : Price := ⟨(2854053586,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2572 k⟩
private def p78 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78]
private def entries : Array Entry := #[
  ⟨136,177147,0,116187364224398979959,151115727451828646838272,false,109⟩,
  ⟨59185,177147,1,25849905415594981338136986,77371252455336267181195264,false,125⟩,
  ⟨118234,531441,2,1075840060431397299969501,4835703278458516698824704,false,116⟩,
  ⟨295381,531441,3,10498988879886339321266,18889465931478580854784,false,100⟩,
  ⟨472528,531441,4,262429336308008327180,295147905179352825856,false,100⟩,
  ⟨19819,59049,5,25968881276560765893614074,77371252455336267181195264,false,112⟩,
  ⟨39502,177147,6,2156637448403035623083731,9671406556917033397649408,false,110⟩,
  ⟨98551,177147,0,5380439634042046755633240,9671406556917033397649408,false,115⟩,
  ⟨157600,531441,7,91778579409931284140604899,309485009821345068724781056,true,113⟩,
  ⟨334747,531441,8,95185668628115058780369,151115727451828646838272,false,103⟩,
  ⟨511894,531441,9,36389394444681151931617,37778931862957161709568,false,112⟩,
  ⟨6697,19683,10,1606799857144660617678,4722366482869645213696,true,97⟩,
  ⟨13258,177147,8,706871559578046449387,9444732965739290427392,true,99⟩,
  ⟨72307,531441,11,328969888553910891393562,2417851639229258349412352,false,110⟩,
  ⟨249454,531441,12,1134920434963663674531012,2417851639229258349412352,false,110⟩,
  ⟨426601,531441,13,1940870981373416457668463,2417851639229258349412352,false,110⟩,
  ⟨131356,531441,2,4780960565523961219515011,19342813113834066795298816,false,118⟩,
  ⟨308503,531441,3,1403570617100247935576816,2417851639229258349412352,false,107⟩,
  ⟨485650,4782969,0,502788815874275719102982612,4951760157141521099596496896,false,124⟩,
  ⟨2079973,4782969,10,16823246366573823585690966,38685626227668133590597632,true,110⟩,
  ⟨3674296,4782969,14,14859227554564934057945234,19342813113834066795298816,false,118⟩,
  ⟨1017091,1594323,15,12339660807304690848337680,19342813113834066795298816,false,118⟩,
  ⟨1548532,1594323,16,4809539885717174557039945767,4951760157141521099596496896,true,127⟩,
  ⟨32941,177147,17,7025145334196314876391,37778931862957161709568,false,102⟩,
  ⟨91990,1594323,7,2232106396085896773735098,38685626227668133590597632,true,110⟩,
  ⟨623431,1594323,18,7563657569320970651967556,19342813113834066795298816,false,117⟩,
  ⟨1154872,4782969,16,9340841293732661944711458,38685626227668133590597632,true,120⟩,
  ⟨2749195,4782969,19,173719140908505519335237,302231454903657293676544,true,111⟩,
  ⟨4343518,4782969,8,562100140461516016081757098,618970019642690137449562112,false,115⟩,
  ⟨269137,531441,20,4897881982703433712851630,9671406556917033397649408,false,115⟩,
  ⟨446284,1594323,5,5544403058921775681127301882,19807040628566084398385987584,false,120⟩,
  ⟨977725,4782969,17,7908040322337545885800452,38685626227668133590597632,false,112⟩,
  ⟨2572048,4782969,21,20803249064893590415999662,38685626227668133590597632,false,117⟩,
  ⟨4166371,4782969,22,2156701299676776636556727552,2475880078570760549798248448,false,122⟩,
  ⟨1509166,4782969,10,48825772946091576250134022,154742504910672534362390528,true,112⟩,
  ⟨3103489,4782969,10,12852045813288416559479150806,19807040628566084398385987584,true,119⟩,
  ⟨4697812,4782969,23,303974885773079864983453343,309485009821345068724781056,true,116⟩,
  ⟨151039,177147,24,62912304510744315135,73786976294838206464,true,98⟩,
  ⟨52624,177147,25,87678159610003468400,295147905179352825856,true,98⟩,
  ⟨111673,4782969,26,57807076690864400925291002,2475880078570760549798248448,false,123⟩,
  ⟨1705996,4782969,7,226073711670899520219658352835,633825300114114700748351602688,true,124⟩,
  ⟨3300319,4782969,27,854196897869019050395392455,1237940039285380274899124224,false,122⟩,
  ⟨643114,4782969,12,20806553949920417764762944,154742504910672534362390528,false,116⟩,
  ⟨2237437,4782969,13,72387388920144595885559787,154742504910672534362390528,false,116⟩,
  ⟨3831760,4782969,11,123968223890368774006356630,154742504910672534362390528,false,116⟩,
  ⟨1174555,1594323,0,445314440703068091465178,604462909807314587353088,false,111⟩,
  ⟨288820,4782969,28,9344146178759489293474768,154742504910672534362390528,true,117⟩,
  ⟨1883143,4782969,29,60924981148983667414270938,154742504910672534362390528,false,121⟩,
  ⟨3477466,4782969,30,3515806753725245172970853,4835703278458516698824704,false,102⟩,
  ⟨820261,1594323,10,621978699269551921884538,1208925819614629174706176,true,105⟩,
  ⟨1351702,1594323,10,32798527119181706030503597,38685626227668133590597632,true,110⟩,
  ⟨465967,531441,27,1085425204632476654096557286,1237940039285380274899124224,false,122⟩,
  ⟨170722,531441,7,49710092295352618227408355,154742504910672534362390528,true,112⟩,
  ⟨347869,1594323,0,67527284843717864232136732,309485009821345068724781056,false,120⟩,
  ⟨879310,1594323,31,21848186212373276220637493654,39614081257132168796771975168,false,128⟩,
  ⟨1410751,1594323,32,35052879964750665819561483485,39614081257132168796771975168,false,124⟩,
  ⟨525016,531441,8,298577660616798778259768,302231454903657293676544,false,104⟩,
  ⟨2323,531441,33,1352918104106181756016743,309485009821345068724781056,false,127⟩,
  ⟨179470,531441,17,104514588044554537997611634,309485009821345068724781056,false,115⟩,
  ⟨356617,1594323,34,270411794251305851873963,1208925819614629174706176,false,107⟩,
  ⟨888058,1594323,35,2693548269824728973770698,4835703278458516698824704,false,116⟩,
  ⟨1419499,1594323,36,1076362340661058635011414,1208925819614629174706176,false,107⟩,
  ⟨61372,531441,37,34902481853114225751838,302231454903657293676544,false,109⟩,
  ⟨238519,531441,38,8477893759645832727751,18889465931478580854784,false,107⟩,
  ⟨415666,1594323,39,157593412303701614357467,604462909807314587353088,false,108⟩,
  ⟨947107,1594323,8,1436324195624559240567263,2417851639229258349412352,true,107⟩,
  ⟨1478548,1594323,40,560568685508578005926192,604462909807314587353088,false,108⟩,
  ⟨120421,177147,41,3210175997821277736682,4722366482869645213696,true,99⟩,
  ⟨22006,177147,42,4693112503149576499257,37778931862957161709568,false,100⟩,
  ⟨81055,177147,43,17286089790801963735780,37778931862957161709568,false,100⟩,
  ⟨140104,531441,17,2549680390694771282969814,9671406556917033397649408,false,110⟩,
  ⟨317251,531441,44,23093930305335129662078400,38685626227668133590597632,true,119⟩,
  ⟨494398,531441,45,274575340636376756227,295147905179352825856,false,96⟩,
  ⟨41689,177147,46,1138018764676314313996539,4835703278458516698824704,false,116⟩,
  ⟨100738,531441,47,114579994062325828344645,604462909807314587353088,true,106⟩,
  ⟨277885,1594323,45,52677938444127337354834,302231454903657293676544,false,106⟩,
  ⟨809326,1594323,48,306843513490692870494030,604462909807314587353088,false,106⟩,
  ⟨1340767,1594323,49,254165575046565533139197,302231454903657293676544,false,106⟩,
  ⟨455032,1594323,50,21564802802800092496390,75557863725914323419136,false,103⟩,
  ⟨986473,1594323,51,46750757378104866969435,75557863725914323419136,false,103⟩,
  ⟨1517914,1594323,5,2413795509544270981926115664634,2535301200456458802993406410752,false,127⟩,
  ⟨159787,531441,52,5679454362389746675190,18889465931478580854784,false,106⟩,
  ⟨336934,1594323,26,249498812629498756113,1180591620717411303424,false,102⟩,
  ⟨868375,1594323,0,329231028668741558914515,604462909807314587353088,false,111⟩,
  ⟨1399816,1594323,53,1061437330542359509397758,1208925819614629174706176,false,119⟩,
  ⟨514081,531441,54,4568107912510533477927,4722366482869645213696,false,99⟩,
  ⟨8884,19683,10,8730653671957203978370390,19342813113834066795298816,true,109⟩,
  ⟨15445,59049,55,19763356827129200837861,75557863725914323419136,false,103⟩,
  ⟨35128,59049,56,43895811916439429014,73786976294838206464,false,99⟩,
  ⟨54811,177147,57,374054751881273332181087,1208925819614629174706176,false,106⟩,
  ⟨113860,177147,58,1554060050172299447499625,2417851639229258349412352,false,99⟩,
  ⟨172909,177147,59,2360010596582052230637076,2417851639229258349412352,false,99⟩,
  ⟨4510,1594323,10,427493321544353375926,151115727451828646838272,true,102⟩,
  ⟨535951,4782969,10,1109729880138359380858656982,9903520314283042199192993792,true,118⟩,
  ⟨2130274,4782969,17,34460182173693021723356648,77371252455336267181195264,false,113⟩,
  ⟨3724597,4782969,29,941415619668829855996173,1208925819614629174706176,false,114⟩,
  ⟨1067392,1594323,20,50585655811381725634055,75557863725914323419136,false,108⟩,
  ⟨181657,531441,16,413235112921940872591055,1208925819614629174706176,true,115⟩,
  ⟨358804,531441,60,1632420772253634528319562,2417851639229258349412352,false,121⟩,
  ⟨63559,177147,61,423588664410224447886,1180591620717411303424,true,104⟩,
  ⟨122608,177147,62,3346920262243784904817700,4835703278458516698824704,false,130⟩,
  ⟨24193,59049,63,14761502464367649,36028797018963968,false,97⟩,
  ⟨43876,177147,64,584823635327690828345,2361183241434822606848,false,102⟩,
  ⟨102925,531441,65,14633436968596960326698,75557863725914323419136,true,107⟩,
  ⟨280072,531441,66,4977423942987716849967,9444732965739290427392,false,103⟩,
  ⟨457219,531441,47,520042768953652074182309,604462909807314587353088,false,106⟩,
  ⟨161974,177147,31,138172530962191310906281,151115727451828646838272,false,110⟩,
  ⟨11071,177147,67,1208872792116653118526325,19342813113834066795298816,true,112⟩,
  ⟨70120,177147,68,7656477163394675383625930,19342813113834066795298816,true,112⟩,
  ⟨129169,177147,23,14104081534672697648725535,19342813113834066795298816,true,112⟩,
  ⟨30754,531441,69,34979940095930491738477,604462909807314587353088,false,104⟩,
  ⟨207901,531441,17,472935153396737375045680,1208925819614629174706176,false,107⟩,
  ⟨385048,531441,2,224233069210013124253287981,309485009821345068724781056,false,122⟩,
  ⟨89803,177147,70,306427456890229670999795,604462909807314587353088,false,104⟩,
  ⟨148852,177147,71,507915093492667866784158,604462909807314587353088,false,104⟩,
  ⟨50437,177147,72,5378198931935548139902,18889465931478580854784,false,108⟩,
  ⟨109486,531441,13,1992480012930003926726639,9671406556917033397649408,false,112⟩,
  ⟨286633,531441,11,5216282198569015059276442,9671406556917033397649408,false,112⟩,
  ⟨463780,531441,73,2060567476613287644488,2361183241434822606848,false,105⟩,
  ⟨168535,1594323,13,127795030894847540454579,1208925819614629174706176,false,109⟩,
  ⟨699976,1594323,74,259165187548693326183,590295810358705651712,false,99⟩,
  ⟨1231417,1594323,11,933745577304600323592030,1208925819614629174706176,false,109⟩,
  ⟨345682,531441,75,1535860089627771509633,2361183241434822606848,false,103⟩,
  ⟨522829,1594323,76,396445213031431801500397,1208925819614629174706176,false,116⟩,
  ⟨1054270,1594323,77,390342034295072359897,590295810358705651712,false,99⟩,
  ⟨1585711,4782969,31,400798586480394861545948,1208925819614629174706176,false,113⟩,
  ⟨3180034,4782969,78,803773859685271253114674,1208925819614629174706176,false,115⟩,
  ⟨4774357,4782969,10,38615972252484724629868502,38685626227668133590597632,true,110⟩,
  ⟨17632,59049,7,88132016501505026915,295147905179352825856,true,93⟩,
  ⟨37315,59049,12,48893696818882622836189212,77371252455336267181195264,false,115⟩,
  ⟨56998,59049,11,74684114303994711896587634,77371252455336267181195264,false,115⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover136_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.split (.leaf 2) (.leaf 3) (.leaf 4))) (.leaf 5) (.split (.leaf 6) (.leaf 7) (.split (.leaf 8) (.leaf 9) (.leaf 10)))) (.leaf 11) (.split (.split (.leaf 12) (.split (.leaf 13) (.leaf 14) (.leaf 15)) (.split (.leaf 16) (.leaf 17) (.split (.split (.leaf 18) (.leaf 19) (.leaf 20)) (.leaf 21) (.leaf 22)))) (.split (.leaf 23) (.split (.split (.leaf 24) (.leaf 25) (.split (.leaf 26) (.leaf 27) (.leaf 28))) (.leaf 29) (.split (.leaf 30) (.split (.leaf 31) (.leaf 32) (.leaf 33)) (.split (.leaf 34) (.leaf 35) (.leaf 36)))) (.leaf 37)) (.split (.leaf 38) (.split (.split (.split (.leaf 39) (.leaf 40) (.leaf 41)) (.split (.leaf 42) (.leaf 43) (.leaf 44)) (.leaf 45)) (.split (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.leaf 49) (.leaf 50)) (.leaf 51)) (.split (.leaf 52) (.split (.leaf 53) (.leaf 54) (.leaf 55)) (.leaf 56))))) (.split (.split (.split (.split (.leaf 57) (.leaf 58) (.split (.leaf 59) (.leaf 60) (.leaf 61))) (.split (.leaf 62) (.leaf 63) (.split (.leaf 64) (.leaf 65) (.leaf 66))) (.leaf 67)) (.split (.leaf 68) (.leaf 69) (.split (.leaf 70) (.leaf 71) (.leaf 72))) (.split (.leaf 73) (.split (.leaf 74) (.split (.leaf 75) (.leaf 76) (.leaf 77)) (.split (.leaf 78) (.leaf 79) (.leaf 80))) (.split (.leaf 81) (.split (.leaf 82) (.leaf 83) (.leaf 84)) (.leaf 85)))) (.leaf 86) (.split (.leaf 87) (.leaf 88) (.split (.leaf 89) (.leaf 90) (.leaf 91)))) (.split (.split (.split (.split (.split (.leaf 92) (.split (.leaf 93) (.leaf 94) (.leaf 95)) (.leaf 96)) (.leaf 97) (.leaf 98)) (.leaf 99) (.leaf 100)) (.leaf 101) (.split (.leaf 102) (.split (.leaf 103) (.leaf 104) (.leaf 105)) (.leaf 106))) (.split (.split (.leaf 107) (.leaf 108) (.leaf 109)) (.split (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.leaf 113) (.leaf 114)) (.split (.leaf 115) (.split (.leaf 116) (.leaf 117) (.leaf 118)) (.split (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.leaf 122) (.split (.leaf 123) (.leaf 124) (.split (.leaf 125) (.leaf 126) (.leaf 127)))))) (.split (.leaf 128) (.leaf 129) (.leaf 130))))
theorem sector136_2187 : Span 136 2187 := section_paid cover136_2187 paths (by decide +kernel)
#print axioms sector136_2187
end CollatzConjecture.Row314Shared32DirectPage1021
