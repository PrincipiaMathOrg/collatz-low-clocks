import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C36
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C42
import Collatz.Community.Ledger.Row314Common34C49
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C50
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C74
import Collatz.Community.Ledger.Row314Common34C76
import Collatz.Community.Ledger.Row314Common34C78
import Collatz.Community.Ledger.Row314Common34C88
import Collatz.Community.Ledger.Row314Common34C91
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet081
import Collatz.Community.Ledger.Row314Exact62Wallet15
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor024

namespace CollatzConjecture.Row314Shared32DirectPage1020
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(8483964562,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1627 k⟩
private def p1 : Price := ⟨(91759883986,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2395 k⟩
private def p2 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p3 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p4 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p5 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p6 : Price := ⟨(174226448530,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1363 k⟩
private def p7 : Price := ⟨(16324521048370,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1961 k⟩
private def p8 : Price := ⟨(116244390034,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1362 k⟩
private def p9 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p10 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p11 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p12 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p13 : Price := ⟨(7831176850,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2088 k⟩
private def p14 : Price := ⟨(65813235346,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2087 k⟩
private def p15 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p16 : Price := ⟨(4745217682,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry438 k⟩
private def p17 : Price := ⟨(33736246930,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry272 k⟩
private def p18 : Price := ⟨(8839201330,173946175488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet205 k⟩
private def p19 : Price := ⟨(78971118994,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1592 k⟩
private def p20 : Price := ⟨(3119517586,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry745 k⟩
private def p21 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p22 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p23 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p24 : Price := ⟨(162449999506,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry189 k⟩
private def p25 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p26 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p27 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p28 : Price := ⟨(6499175122,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry777 k⟩
private def p29 : Price := ⟨(34894095634,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1166 k⟩
private def p30 : Price := ⟨(29385550738,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry260 k⟩
private def p31 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p32 : Price := ⟨(104467941010,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2110 k⟩
private def p33 : Price := ⟨(4362825106,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry76 k⟩
private def p34 : Price := ⟨(32857445170,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet439 k⟩
private def p35 : Price := ⟨(1269808026418,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet440 k⟩
private def p36 : Price := ⟨(651332735794,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet441 k⟩
private def p37 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p38 : Price := ⟨(9385360478002,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet368 k⟩
private def p39 : Price := ⟨(2516196754,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry443 k⟩
private def p40 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p41 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p42 : Price := ⟨(57858746770,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1334 k⟩
private def p43 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p44 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p45 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p46 : Price := ⟨(35325210322,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2831 k⟩
private def p47 : Price := ⟨(9691924114,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2940 k⟩
private def p48 : Price := ⟨(2444166802,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry416 k⟩
private def p49 : Price := ⟨(3652126354,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry993 k⟩
private def p50 : Price := ⟨(7276005010,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry992 k⟩
private def p51 : Price := ⟨(27198932626,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2497 k⟩
private def p52 : Price := ⟨(85180991122,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2444 k⟩
private def p53 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p54 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p55 : Price := ⟨(7536119698,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry143 k⟩
private def p56 : Price := ⟨(1430746619698,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet76 k⟩
private def p57 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p58 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p59 : Price := ⟨(196875703090,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet258 k⟩
private def p60 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p61 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p62 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p63 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p64 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p65 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p66 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p67 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p68 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p69 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p70 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p71 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p72 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p73 : Price := ⟨(389648443186,2087354105856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet171 k⟩
private def p74 : Price := ⟨(18650327601970,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet596 k⟩
private def p75 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75]
private def entries : Array Entry := #[
  ⟨675,19683,0,9887399573825429,288230376151711744,false,85⟩,
  ⟨7236,19683,1,105964191624396010,288230376151711744,false,92⟩,
  ⟨13797,19683,2,51722491820791447533,73786976294838206464,false,99⟩,
  ⟨2862,6561,3,32189181637643998493,73786976294838206464,false,100⟩,
  ⟨5049,6561,4,14536919143063057232489,18889465931478580854784,false,113⟩,
  ⟨1404,6561,5,63168303177386477115,295147905179352825856,true,93⟩,
  ⟨3591,1594323,6,170193581023521451088,75557863725914323419136,true,107⟩,
  ⟨535032,1594323,7,6190465858478587872,18446744073709551616,false,108⟩,
  ⟨1066473,1594323,8,50542102731633070397179,75557863725914323419136,true,107⟩,
  ⟨180738,1594323,9,274096376729336947480609,2417851639229258349412352,false,111⟩,
  ⟨712179,1594323,10,1080046923139089730618060,2417851639229258349412352,false,111⟩,
  ⟨1243620,1594323,11,1885997469548842513755510,2417851639229258349412352,false,111⟩,
  ⟨357885,531441,12,13025917412782109004635573,19342813113834066795298816,true,111⟩,
  ⟨62640,177147,13,26091500785660612825,73786976294838206464,false,97⟩,
  ⟨121689,177147,14,50687159550606681646,73786976294838206464,false,97⟩,
  ⟨23274,531441,15,52944322245226406493240,1208925819614629174706176,false,108⟩,
  ⟨200421,531441,16,3561871839453928109859,9444732965739290427392,false,102⟩,
  ⟨377568,531441,17,6710116161367024918989,9444732965739290427392,false,102⟩,
  ⟨82323,531441,18,11430017902436434144,73786976294838206464,false,97⟩,
  ⟨259470,1594323,19,96068471113020007907,590295810358705651712,true,101⟩,
  ⟨790911,1594323,12,4912934928747244484720001434,9903520314283042199192993792,false,120⟩,
  ⟨1322352,1594323,20,1958396045408628436196,2361183241434822606848,false,103⟩,
  ⟨436617,531441,21,7759530935338057188699,9444732965739290427392,false,102⟩,
  ⟨141372,531441,5,10049828261931583360595,37778931862957161709568,true,100⟩,
  ⟨318519,531441,22,724569777586687059107782,1208925819614629174706176,true,105⟩,
  ⟨495666,531441,23,4510180203166253802705703,4835703278458516698824704,false,109⟩,
  ⟨42957,177147,24,17892947864011923217,73786976294838206464,false,97⟩,
  ⟨102006,1594323,25,1267272055027662377544992665,19807040628566084398385987584,false,126⟩,
  ⟨633447,4782969,5,327900788800681549041958595,2475880078570760549798248448,true,116⟩,
  ⟨2227770,4782969,26,35192692514778698699178,75557863725914323419136,false,102⟩,
  ⟨3822093,4782969,27,61827734620245476528358060,77371252455336267181195264,false,117⟩,
  ⟨1164888,1594323,25,452248931481407874264650460,618970019642690137449562112,false,121⟩,
  ⟨279153,1594323,28,413424294840164261344,2361183241434822606848,false,99⟩,
  ⟨810594,1594323,29,150060671914804807953,295147905179352825856,true,101⟩,
  ⟨1342035,1594323,30,31800743292747402654564,37778931862957161709568,false,106⟩,
  ⟨456300,531441,31,1037994990079368696994569,1208925819614629174706176,false,112⟩,
  ⟨161055,177147,32,67084265393904060860,73786976294838206464,false,97⟩,
  ⟨10152,59049,33,202977263740677145891,1180591620717411303424,true,99⟩,
  ⟨29835,531441,34,8284830610830753431,147573952589676412928,false,103⟩,
  ⟨206982,531441,35,57476148140722891073,147573952589676412928,false,103⟩,
  ⟨384129,531441,36,106667465670615028716,147573952589676412928,false,103⟩,
  ⟨88884,177147,37,1213166540593305975778814,2417851639229258349412352,true,116⟩,
  ⟨147933,531441,38,42064939312563724144089,151115727451828646838272,true,119⟩,
  ⟨325080,4782969,39,328664350091282748765082,4835703278458516698824704,true,101⟩,
  ⟨1919403,4782969,12,970282721455394157519974,2417851639229258349412352,false,108⟩,
  ⟨3513726,4782969,40,7104933071460587762629705,9671406556917033397649408,true,118⟩,
  ⟨856521,1594323,41,81184191971667306642816,151115727451828646838272,false,109⟩,
  ⟨1387962,1594323,42,4111128160071151737153,4722366482869645213696,false,106⟩,
  ⟨502227,1594323,43,23801459602297137006045,75557863725914323419136,false,105⟩,
  ⟨1033668,1594323,44,48987414177601911479090,75557863725914323419136,false,105⟩,
  ⟨1565109,1594323,45,74173368752906685952135,75557863725914323419136,false,105⟩,
  ⟨49518,59049,46,15469349128421114815,18446744073709551616,false,98⟩,
  ⟨16713,19683,47,244741780141886850,288230376151711744,false,85⟩,
  ⟨5778,6561,48,253841380172807644,288230376151711744,false,85⟩,
  ⟨2133,6561,49,93713393421856675,288230376151711744,false,85⟩,
  ⟨4320,6561,50,189790185472427256,288230376151711744,false,85⟩,
  ⟨6507,531441,12,7401314859830987184724,604462909807314587353088,false,106⟩,
  ⟨183654,531441,51,25499139582796531124,73786976294838206464,false,97⟩,
  ⟨360801,531441,52,50094798347742599945,73786976294838206464,false,97⟩,
  ⟨65556,177147,53,111845790590965578669264,302231454903657293676544,false,104⟩,
  ⟨124605,177147,54,27211469938199638599865487,38685626227668133590597632,false,112⟩,
  ⟨26190,59049,55,65453972251200459093,147573952589676412928,true,98⟩,
  ⟨45873,59049,56,58698388367919409528908,75557863725914323419136,false,116⟩,
  ⟨13068,59049,12,535097517090499799695950,2417851639229258349412352,false,108⟩,
  ⟨32751,531441,12,74502670194458476823994,1208925819614629174706176,false,107⟩,
  ⟨209898,531441,43,14921185731229214637275,37778931862957161709568,false,104⟩,
  ⟨387045,531441,45,27514163018881601873797,37778931862957161709568,false,104⟩,
  ⟨91800,1594323,57,8701156719281275306124,151115727451828646838272,false,109⟩,
  ⟨623241,4782969,40,322617703737430421516097439,2475880078570760549798248448,true,126⟩,
  ⟨2217564,4782969,58,143488882907627158931104880,309485009821345068724781056,true,110⟩,
  ⟨3811887,4782969,59,60217420128924686321459,75557863725914323419136,false,109⟩,
  ⟨1154682,4782969,25,18678609070165397025844185,77371252455336267181195264,false,118⟩,
  ⟨2749005,4782969,12,44469026555277486086242607,77371252455336267181195264,false,113⟩,
  ⟨4343328,4782969,25,2195607626262174223332531,2417851639229258349412352,false,113⟩,
  ⟨268947,531441,40,76475379308453374864463,151115727451828646838272,true,112⟩,
  ⟨446094,1594323,5,42282429486354307936851,151115727451828646838272,true,102⟩,
  ⟨977535,4782969,5,63252028509500659632088547,309485009821345068724781056,true,113⟩,
  ⟨2571858,4782969,60,83206849224974507936840032,154742504910672534362390528,false,116⟩,
  ⟨4166181,4782969,61,131628597846873716853162,151115727451828646838272,true,109⟩,
  ⟨1508976,1594323,54,292917755468950335137859327,309485009821345068724781056,false,115⟩,
  ⟨150849,1594323,12,14641188366124490149115506,154742504910672534362390528,false,114⟩,
  ⟨682290,4782969,22,344906371543482647239126,2417851639229258349412352,true,106⟩,
  ⟨2276613,4782969,5,2356954967968226161411230691,4951760157141521099596496896,true,117⟩,
  ⟨3870936,4782969,12,62617838859615622832448862,77371252455336267181195264,false,113⟩,
  ⟨1213731,4782969,60,1256563821936777028167564729,4951760157141521099596496896,false,121⟩,
  ⟨2808054,4782969,60,44359596877806865356949,75557863725914323419136,false,105⟩,
  ⟨4402377,4782969,40,1139434315007781106974638463,1237940039285380274899124224,true,125⟩,
  ⟨327996,531441,62,93266015691989891179827,151115727451828646838272,false,104⟩,
  ⟨505143,531441,63,1149103398740795521007311,1208925819614629174706176,false,107⟩,
  ⟨52434,177147,64,91605274022826895614753932,309485009821345068724781056,false,117⟩,
  ⟨111483,1594323,61,1385009379294401790978488826,19807040628566084398385987584,true,126⟩,
  ⟨642924,1594323,61,7800152593245211514102036,19342813113834066795298816,false,116⟩,
  ⟨1174365,4782969,65,593656540188468074133383,2417851639229258349412352,false,113⟩,
  ⟨2768688,4782969,66,87475442912388803579428,151115727451828646838272,false,110⟩,
  ⟨4363011,4782969,60,9033964064800660031112409309,9903520314283042199192993792,false,122⟩,
  ⟨288630,531441,3,10259032262870693371198,18889465931478580854784,false,108⟩,
  ⟨465777,531441,67,4138880226674221747364,4722366482869645213696,false,106⟩,
  ⟨170532,531441,60,193963941343570057355432,604462909807314587353088,false,108⟩,
  ⟨347679,4782969,68,2812100109838280911216316,38685626227668133590597632,false,118⟩,
  ⟨1942002,4782969,60,2010535533106473656501187752,4951760157141521099596496896,false,121⟩,
  ⟨3536325,4782969,69,28602517594950369971614738,38685626227668133590597632,false,120⟩,
  ⟨879120,1594323,22,83326207312776903374406,151115727451828646838272,true,102⟩,
  ⟨1410561,4782969,70,11682719680725992719034711815,39614081257132168796771975168,false,122⟩,
  ⟨3004884,4782969,40,6221853358275845579489707343,9903520314283042199192993792,true,128⟩,
  ⟨4599207,4782969,40,19503158878966155221444007225459,20282409603651670423947251286016,true,139⟩,
  ⟨524826,4782969,71,16581644848567956914559,151115727451828646838272,false,111⟩,
  ⟨2119149,4782969,45,535628431993420046885204,1208925819614629174706176,false,109⟩,
  ⟨3713472,4782969,43,938603705198296438453930,1208925819614629174706176,false,109⟩,
  ⟨1056267,4782969,57,546771455706799689399065340,2475880078570760549798248448,false,123⟩,
  ⟨2650590,4782969,12,351248592698978954068944879338,633825300114114700748351602688,false,126⟩,
  ⟨4244913,4782969,40,34333721480530834207258663,38685626227668133590597632,true,120⟩,
  ⟨1587708,1594323,40,2465607726643985918129945503,2475880078570760549798248448,true,126⟩,
  ⟨19629,59049,72,803747699227084060741709,2417851639229258349412352,false,115⟩,
  ⟨39312,177147,5,16767690058717050457059,75557863725914323419136,true,101⟩,
  ⟨98361,1594323,65,1193348114034398575790077,19342813113834066795298816,false,116⟩,
  ⟨629802,4782969,3,19898313763834429273149,151115727451828646838272,false,111⟩,
  ⟨2224125,4782969,62,8994588533048829212062805,19342813113834066795298816,false,111⟩,
  ⟨3818448,4782969,12,30884385808653702954324890,38685626227668133590597632,false,112⟩,
  ⟨1161243,1594323,12,7213341110574306870266515826,9903520314283042199192993792,false,120⟩,
  ⟨275508,1594323,5,26113668524430255188723,151115727451828646838272,true,102⟩,
  ⟨806949,1594323,12,313284926156963037736199578,618970019642690137449562112,false,116⟩,
  ⟨1338390,1594323,4,259804133018929875109693438,309485009821345068724781056,false,127⟩,
  ⟨452655,4782969,12,245696781916439431286346175900062,2596148429267413814265248164610048,false,138⟩,
  ⟨2046978,4782969,22,16556376094702542365214654,38685626227668133590597632,false,110⟩,
  ⟨3641301,4782969,73,7021805009188315128,9223372036854775808,false,96⟩,
  ⟨984096,1594323,40,95514843195982152140982223,154742504910672534362390528,true,122⟩,
  ⟨1515537,1594323,54,18386959770775791282722127,19342813113834066795298816,false,111⟩,
  ⟨157410,531441,74,10927669142143001204,36893488147419103232,false,106⟩,
  ⟨334557,531441,75,5945727622301705117595,9444732965739290427392,false,99⟩,
  ⟨511704,531441,40,582014204429747323310500,604462909807314587353088,true,114⟩,
  ⟨58995,59049,12,1207824396023294813508334,1208925819614629174706176,true,107⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover675_729 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.leaf 3) (.leaf 4)) (.split (.leaf 5) (.split (.split (.split (.split (.split (.leaf 6) (.leaf 7) (.leaf 8)) (.split (.leaf 9) (.leaf 10) (.leaf 11)) (.leaf 12)) (.leaf 13) (.leaf 14)) (.split (.split (.leaf 15) (.leaf 16) (.leaf 17)) (.split (.leaf 18) (.split (.leaf 19) (.leaf 20) (.leaf 21)) (.leaf 22)) (.split (.leaf 23) (.leaf 24) (.leaf 25))) (.split (.leaf 26) (.split (.split (.leaf 27) (.split (.leaf 28) (.leaf 29) (.leaf 30)) (.leaf 31)) (.split (.leaf 32) (.leaf 33) (.leaf 34)) (.leaf 35)) (.leaf 36))) (.split (.leaf 37) (.split (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.leaf 41) (.split (.leaf 42) (.split (.split (.leaf 43) (.leaf 44) (.leaf 45)) (.leaf 46) (.leaf 47)) (.split (.leaf 48) (.leaf 49) (.leaf 50)))) (.leaf 51)) (.leaf 52)) (.leaf 53)) (.split (.leaf 54) (.leaf 55) (.split (.split (.split (.split (.leaf 56) (.leaf 57) (.leaf 58)) (.leaf 59) (.leaf 60)) (.leaf 61) (.leaf 62)) (.split (.leaf 63) (.split (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.split (.split (.leaf 67) (.split (.leaf 68) (.leaf 69) (.leaf 70)) (.split (.leaf 71) (.leaf 72) (.leaf 73))) (.leaf 74) (.split (.leaf 75) (.split (.leaf 76) (.leaf 77) (.leaf 78)) (.leaf 79))) (.split (.split (.leaf 80) (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.split (.leaf 84) (.leaf 85) (.leaf 86))) (.leaf 87) (.leaf 88))) (.split (.leaf 89) (.split (.split (.leaf 90) (.leaf 91) (.split (.leaf 92) (.leaf 93) (.leaf 94))) (.leaf 95) (.leaf 96)) (.split (.leaf 97) (.split (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.leaf 101) (.split (.leaf 102) (.leaf 103) (.leaf 104))) (.split (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.split (.leaf 108) (.leaf 109) (.leaf 110)) (.leaf 111))))) (.split (.leaf 112) (.split (.leaf 113) (.split (.split (.leaf 114) (.split (.leaf 115) (.leaf 116) (.leaf 117)) (.leaf 118)) (.split (.leaf 119) (.leaf 120) (.leaf 121)) (.split (.split (.leaf 122) (.leaf 123) (.leaf 124)) (.leaf 125) (.leaf 126))) (.split (.leaf 127) (.leaf 128) (.leaf 129))) (.leaf 130)))))
theorem sector675_729 : Span 675 729 := section_paid cover675_729 paths (by decide +kernel)
#print axioms sector675_729
end CollatzConjecture.Row314Shared32DirectPage1020
