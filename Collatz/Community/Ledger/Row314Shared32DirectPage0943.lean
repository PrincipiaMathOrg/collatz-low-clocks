import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C49
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F14
import Collatz.Community.Ledger.Row314Common34F24
import Collatz.Community.Ledger.Row314Common34F46
import Collatz.Community.Ledger.Row314Exact30ComplementWallet022
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Carry025
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0943
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p1 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p2 : Price := ⟨(287254162,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry420 k⟩
private def p3 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p4 : Price := ⟨(3911132818,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry146 k⟩
private def p5 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p6 : Price := ⟨(103556773522,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry286 k⟩
private def p7 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p8 : Price := ⟨(343846881586,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet432 k⟩
private def p9 : Price := ⟨(555746770,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry125 k⟩
private def p10 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p11 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p12 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p13 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p14 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p15 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p16 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p17 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p18 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p19 : Price := ⟨(4324814866,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1413 k⟩
private def p20 : Price := ⟨(1310721490,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2248 k⟩
private def p21 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p22 : Price := ⟨(1203619474,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry184 k⟩
private def p23 : Price := ⟨(4827498130,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry120 k⟩
private def p24 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p25 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p26 : Price := ⟨(102729144259378,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet784 k⟩
private def p27 : Price := ⟨(11984080690,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet144 k⟩
private def p28 : Price := ⟨(21647757106,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def p29 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p30 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p31 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p32 : Price := ⟨(121839899410,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1748 k⟩
private def p33 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p34 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p35 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p36 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p37 : Price := ⟨(6703467922,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1584 k⟩
private def p38 : Price := ⟨(1871629714,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1057 k⟩
private def p39 : Price := ⟨(421141906,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry341 k⟩
private def p40 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p41 : Price := ⟨(33135783634,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1203 k⟩
private def p42 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p43 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p44 : Price := ⟨(38137804498,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry510 k⟩
private def p45 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p46 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p47 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p48 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p49 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p50 : Price := ⟨(729231922,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet109 k⟩
private def p51 : Price := ⟨(66895971634,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet527 k⟩
private def p52 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p53 : Price := ⟨(215515944082,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry320 k⟩
private def p54 : Price := ⟨(17597563282,57982058496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry258 k⟩
private def p55 : Price := ⟨(138206532754,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry18 k⟩
private def p56 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p57 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p58 : Price := ⟨(1073268370,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry169 k⟩
private def p59 : Price := ⟨(4067509906,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry589 k⟩
private def p60 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p61 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p62 : Price := ⟨(299600925490,146767085568),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray551 k⟩
private def p63 : Price := ⟨(1132920276274,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet459 k⟩
private def p64 : Price := ⟨(15731157394,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry499 k⟩
private def p65 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p66 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p67 : Price := ⟨(2255570578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry588 k⟩
private def p68 : Price := ⟨(9660442258,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1423 k⟩
private def p69 : Price := ⟨(8859264274,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry959 k⟩
private def p70 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p71 : Price := ⟨(61941834802,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet431 k⟩
private def p72 : Price := ⟨(4671489682,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1432 k⟩
private def p73 : Price := ⟨(2859550354,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry36 k⟩
private def p74 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p75 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p76 : Price := ⟨(18246664594,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry378 k⟩
private def p77 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p78 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p79 : Price := ⟨(6860145682,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry247 k⟩
private def p80 : Price := ⟨(41780242,150994944),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry158 k⟩
private def p81 : Price := ⟨(1568218258,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry93 k⟩
private def p82 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p83 : Price := ⟨(129300599093554,158329674399744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1475 k⟩
private def p84 : Price := ⟨(25375900690,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry102 k⟩
private def p85 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p86 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p87 : Price := ⟨(3619538578,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry4 k⟩
private def p88 : Price := ⟨(10867295890,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry123 k⟩
private def p89 : Price := ⟨(1018488466,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry310 k⟩
private def p90 : Price := ⟨(565503634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry281 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90]
private def entries : Array Entry := #[
  ⟨139,59049,0,91197329155607437242209,38685626227668133590597632,false,103⟩,
  ⟨19822,59049,1,6341018589702955062238,18889465931478580854784,false,106⟩,
  ⟨39505,177147,2,16850009644705531574000,75557863725914323419136,false,102⟩,
  ⟨98554,177147,3,672575427520164896752716,1208925819614629174706176,false,105⟩,
  ⟨157603,177147,4,67221918795315080520090,75557863725914323419136,false,102⟩,
  ⟨6700,59049,5,2143359493818825983397,18889465931478580854784,false,108⟩,
  ⟨26383,59049,6,527490508602813725103,1180591620717411303424,false,104⟩,
  ⟨46066,59049,7,30180017728453044674397183,38685626227668133590597632,true,120⟩,
  ⟨13261,19683,8,24856576416567717907,36893488147419103232,false,103⟩,
  ⟨2326,59049,9,46508737199423934819,1180591620717411303424,false,93⟩,
  ⟨22009,59049,10,3520314219508488287687,9444732965739290427392,false,99⟩,
  ⟨41692,177147,11,277856605892566045700,1180591620717411303424,false,93⟩,
  ⟨100741,1594323,12,1193577148678583372163,18889465931478580854784,false,106⟩,
  ⟨632182,1594323,13,958728421440611454774401,2417851639229258349412352,false,107⟩,
  ⟨1163623,1594323,14,14117431742802913903295002,19342813113834066795298816,true,109⟩,
  ⟨277888,531441,15,10114273372018630384387008,19342813113834066795298816,true,114⟩,
  ⟨455035,531441,16,16173708733688137353014,18889465931478580854784,false,98⟩,
  ⟨159790,177147,17,545237855421870206967502,604462909807314587353088,false,106⟩,
  ⟨8887,59049,18,1421484671566423748266,9444732965739290427392,false,100⟩,
  ⟨28570,177147,19,5950167960259792392,36893488147419103232,false,95⟩,
  ⟨87619,177147,20,583935914967450457699,1180591620717411303424,false,93⟩,
  ⟨146668,531441,21,5338270134034910188016852,19342813113834066795298816,true,116⟩,
  ⟨323815,1594323,7,15714499340417243270820223,77371252455336267181195264,true,121⟩,
  ⟨855256,1594323,22,162128581349723954418829,302231454903657293676544,false,105⟩,
  ⟨1386697,1594323,23,262872399650943052311010,302231454903657293676544,false,105⟩,
  ⟨500962,531441,24,36466957753181909436432222,38685626227668133590597632,true,110⟩,
  ⟨48253,59049,25,15435946630785234733055,18889465931478580854784,false,92⟩,
  ⟨15448,1594323,26,366059177116660150811,37778931862957161709568,false,119⟩,
  ⟨546889,4782969,11,138229722290869838798232,1208925819614629174706176,false,103⟩,
  ⟨2141212,4782969,27,135301248873936557591737,302231454903657293676544,true,108⟩,
  ⟨3735535,4782969,28,236045067175155655483918,302231454903657293676544,true,108⟩,
  ⟨1078330,1594323,29,6541315520619887263707186,9671406556917033397649408,false,110⟩,
  ⟨192595,531441,30,109529238552018941511661,302231454903657293676544,false,110⟩,
  ⟨369742,1594323,31,35045509475539673233972,151115727451828646838272,false,106⟩,
  ⟨901183,1594323,32,2606732746159339055,4611686018427387904,false,96⟩,
  ⟨1432624,4782969,33,11587355970283415136098595,38685626227668133590597632,true,113⟩,
  ⟨3026947,4782969,12,1530160294552466229143608,2417851639229258349412352,false,113⟩,
  ⟨4621270,4782969,34,146006927560138688267566,151115727451828646838272,false,111⟩,
  ⟨74497,177147,35,1016800632428949030004991,2417851639229258349412352,false,108⟩,
  ⟨133546,177147,36,113921948677418863321390,151115727451828646838272,false,106⟩,
  ⟨35131,59049,37,1404785941862638206777,2361183241434822606848,false,100⟩,
  ⟨54814,59049,38,2191847022340912409060,2361183241434822606848,false,100⟩,
  ⟨4513,531441,39,1283333017337603973562,151115727451828646838272,true,96⟩,
  ⟨181660,531441,40,51655242167947152919642,151115727451828646838272,true,103⟩,
  ⟨358807,4782969,24,5804211275011225706140086,77371252455336267181195264,false,111⟩,
  ⟨1953130,4782969,41,470796656014372628,1152921504606846976,false,93⟩,
  ⟨3547453,4782969,42,448320673790901592397943,604462909807314587353088,false,113⟩,
  ⟨890248,1594323,43,22119962270794632283555181780,39614081257132168796771975168,false,126⟩,
  ⟨1421689,1594323,33,137986937590515710478432223,154742504910672534362390528,false,115⟩,
  ⟨63562,177147,44,13237770557280849820,36893488147419103232,true,97⟩,
  ⟨122611,177147,45,1673501077651710557005894,2417851639229258349412352,false,108⟩,
  ⟨24196,531441,46,220166777979192834517877,4835703278458516698824704,false,104⟩,
  ⟨201343,531441,47,7328271483194793603171107,19342813113834066795298816,false,118⟩,
  ⟨378490,531441,7,13775875854472815868270707,19342813113834066795298816,true,119⟩,
  ⟨83245,177147,29,138696376144841556996,295147905179352825856,false,95⟩,
  ⟨142294,4782969,48,294631539262698354619993515,9903520314283042199192993792,false,127⟩,
  ⟨1736617,4782969,29,28092226385601919955866522,77371252455336267181195264,false,113⟩,
  ⟨3330940,4782969,29,107765287741428018032531082,154742504910672534362390528,false,114⟩,
  ⟨673735,4782969,49,681163420553782953058427,4835703278458516698824704,false,117⟩,
  ⟨2268058,4782969,12,18344516106986308154666460,38685626227668133590597632,false,117⟩,
  ⟨3862381,4782969,50,30507543798381203793814,37778931862957161709568,true,103⟩,
  ⟨1205176,1594323,51,3655391354480854425450155,4835703278458516698824704,false,115⟩,
  ⟨319441,531441,52,2906668599345035444976045,4835703278458516698824704,false,104⟩,
  ⟨496588,531441,45,141205302880141906601591,151115727451828646838272,true,104⟩,
  ⟨43879,531441,53,97477270362202720185,1180591620717411303424,false,103⟩,
  ⟨221026,531441,54,3928062484810718570618,9444732965739290427392,true,104⟩,
  ⟨398173,531441,55,884538350840476922468,1180591620717411303424,false,103⟩,
  ⟨102928,177147,29,21950795242423848374374,37778931862957161709568,false,102⟩,
  ⟨161977,177147,24,552700360481219769774382,604462909807314587353088,true,104⟩,
  ⟨11074,19683,29,680175204949798849858114,1208925819614629174706176,false,107⟩,
  ⟨17635,59049,56,361050159384891747142311,1208925819614629174706176,false,112⟩,
  ⟨37318,59049,29,2984474346053781791838,4722366482869645213696,false,99⟩,
  ⟨57001,177147,49,12448007528476208322984100,38685626227668133590597632,false,120⟩,
  ⟨116050,177147,57,25343216271032252853183310,38685626227668133590597632,false,117⟩,
  ⟨175099,1594323,29,4248713890398699709264724,38685626227668133590597632,false,112⟩,
  ⟨706540,1594323,12,1071495164559671514966490,2417851639229258349412352,false,113⟩,
  ⟨1237981,1594323,29,7509782843877697192415566,9671406556917033397649408,false,110⟩,
  ⟨352246,531441,18,1602584400859508978624577,2417851639229258349412352,false,108⟩,
  ⟨529393,1594323,29,50177811401442953370042,151115727451828646838272,false,104⟩,
  ⟨1060834,1594323,58,785544691812910174344,1180591620717411303424,false,94⟩,
  ⟨1592275,4782969,17,25757291469254323415418983,77371252455336267181195264,false,113⟩,
  ⟨3186598,4782969,24,51547708954366412475817942,77371252455336267181195264,true,111⟩,
  ⟨4780921,4782969,42,2416816451233703173006759,2417851639229258349412352,false,115⟩,
  ⟨868,6561,29,19996792486663340281750,151115727451828646838272,false,104⟩,
  ⟨3055,6561,36,274877740770597223544,590295810358705651712,false,98⟩,
  ⟨5242,6561,12,1886572043560663096467,2361183241434822606848,false,103⟩,
  ⟨1597,59049,59,127734128021527279850,4722366482869645213696,false,98⟩,
  ⟨21280,1594323,13,8068059444044210652046,604462909807314587353088,false,105⟩,
  ⟨552721,1594323,60,838222784185929625745641,2417851639229258349412352,false,112⟩,
  ⟨1084162,1594323,56,822086665297841204441543,1208925819614629174706176,false,112⟩,
  ⟨198427,531441,61,1805534519476566621924052,4835703278458516698824704,false,109⟩,
  ⟨375574,531441,62,3337339465132882996286,4722366482869645213696,false,98⟩,
  ⟨80329,177147,63,4282815181231813932074,9444732965739290427392,false,110⟩,
  ⟨139378,531441,64,39632317350106190619762,151115727451828646838272,false,106⟩,
  ⟨316525,531441,65,23041081984183229328858610,38685626227668133590597632,true,120⟩,
  ⟨493672,1594323,33,3066563475348418035972934701,9903520314283042199192993792,false,121⟩,
  ⟨1025113,4782969,14,129551939156957304600091,604462909807314587353088,true,104⟩,
  ⟨2619436,4782969,29,2648316606075164003075634,4835703278458516698824704,false,109⟩,
  ⟨4213759,4782969,66,545307865458517704876873338,618970019642690137449562112,false,121⟩,
  ⟨1556554,1594323,7,2417227587884278208858731623,2475880078570760549798248448,true,126⟩,
  ⟨40963,59049,67,3275978449934624088981,4722366482869645213696,false,98⟩,
  ⟨8158,531441,68,2319792053358376585619,151115727451828646838272,false,104⟩,
  ⟨185305,531441,69,823307831311998836432,2361183241434822606848,false,101⟩,
  ⟨362452,1594323,21,137418147139436632637063,604462909807314587353088,true,111⟩,
  ⟨893893,4782969,70,7229990053159996339656979,38685626227668133590597632,false,112⟩,
  ⟨2488216,4782969,56,157228115591531569295753,302231454903657293676544,false,110⟩,
  ⟨4082539,4782969,70,257971933892750667187934,302231454903657293676544,false,105⟩,
  ⟨1425334,1594323,71,540393420344313024205788,604462909807314587353088,false,113⟩,
  ⟨67207,177147,72,1791602665958896209467,4722366482869645213696,false,98⟩,
  ⟨126256,177147,42,1723251111380707642384759,2417851639229258349412352,false,115⟩,
  ⟨27841,59049,7,18240009633493744183472403,38685626227668133590597632,true,120⟩,
  ⟨47524,59049,73,3800685836920140223836,4722366482869645213696,false,98⟩,
  ⟨14719,19683,74,27589427390450614442,36893488147419103232,false,91⟩,
  ⟨3784,531441,7,8608329681067595609203,1208925819614629174706176,true,115⟩,
  ⟨180931,531441,29,12861987590185749599310,37778931862957161709568,false,102⟩,
  ⟨358078,531441,75,26065884034906252119892993,38685626227668133590597632,false,117⟩,
  ⟨62833,177147,76,6542972751588122228,18446744073709551616,false,95⟩,
  ⟨121882,531441,77,8872272378164859412960712,38685626227668133590597632,false,118⟩,
  ⟨299029,531441,29,1360467570045056496447492,2417851639229258349412352,false,108⟩,
  ⟨476176,531441,78,277301518906215587786871546,309485009821345068724781056,false,114⟩,
  ⟨23467,59049,79,14662177744582664552,36893488147419103232,false,96⟩,
  ⟨43150,59049,80,862720228065782366816,1180591620717411303424,false,94⟩,
  ⟨10345,19683,81,9695437234400962417,18446744073709551616,true,90⟩,
  ⟨16906,59049,82,169006420540133115980,590295810358705651712,false,104⟩,
  ⟨36589,59049,0,187275105617767253274345,302231454903657293676544,false,96⟩,
  ⟨56272,59049,83,1098705001522012142,1152921504606846976,false,104⟩,
  ⟨5971,59049,29,3911999919542583594360831,38685626227668133590597632,true,112⟩,
  ⟨25654,59049,0,65653158836322766111565,151115727451828646838272,false,95⟩,
  ⟨45337,59049,25,116025067986932315057656,151115727451828646838272,false,95⟩,
  ⟨12532,19683,84,375842414874020314227,590295810358705651712,false,100⟩,
  ⟨19093,59049,85,190869228331196288266,590295810358705651712,false,102⟩,
  ⟨38776,59049,86,24227156153172802427,36893488147419103232,true,91⟩,
  ⟨58459,531441,25,2127734624056964944900908,19342813113834066795298816,false,102⟩,
  ⟨235606,531441,87,4187177243815911723633,9444732965739290427392,false,100⟩,
  ⟨412753,531441,88,7335421565729008532763,9444732965739290427392,false,100⟩,
  ⟨117508,177147,89,100240689401944664842218,151115727451828646838272,true,101⟩,
  ⟨176557,177147,90,150612598552554213788309,151115727451828646838272,true,101⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover139_729 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.split (.leaf 2) (.leaf 3) (.leaf 4))) (.split (.leaf 5) (.leaf 6) (.leaf 7)) (.leaf 8)) (.split (.split (.leaf 9) (.leaf 10) (.split (.leaf 11) (.split (.split (.leaf 12) (.leaf 13) (.leaf 14)) (.leaf 15) (.leaf 16)) (.leaf 17))) (.split (.leaf 18) (.split (.leaf 19) (.leaf 20) (.split (.leaf 21) (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.leaf 25))) (.leaf 26)) (.split (.split (.split (.split (.leaf 27) (.split (.leaf 28) (.leaf 29) (.leaf 30)) (.leaf 31)) (.leaf 32) (.split (.leaf 33) (.leaf 34) (.split (.leaf 35) (.leaf 36) (.leaf 37)))) (.leaf 38) (.leaf 39)) (.leaf 40) (.leaf 41))) (.split (.split (.split (.split (.leaf 42) (.leaf 43) (.split (.split (.leaf 44) (.leaf 45) (.leaf 46)) (.leaf 47) (.leaf 48))) (.leaf 49) (.leaf 50)) (.split (.split (.leaf 51) (.leaf 52) (.leaf 53)) (.leaf 54) (.split (.split (.split (.leaf 55) (.leaf 56) (.leaf 57)) (.split (.leaf 58) (.leaf 59) (.leaf 60)) (.leaf 61)) (.leaf 62) (.leaf 63))) (.split (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.leaf 67) (.leaf 68))) (.leaf 69) (.split (.leaf 70) (.leaf 71) (.split (.leaf 72) (.leaf 73) (.split (.split (.leaf 74) (.leaf 75) (.leaf 76)) (.leaf 77) (.split (.leaf 78) (.leaf 79) (.split (.leaf 80) (.leaf 81) (.leaf 82)))))))) (.split (.leaf 83) (.leaf 84) (.leaf 85)) (.split (.split (.split (.leaf 86) (.split (.split (.split (.leaf 87) (.leaf 88) (.leaf 89)) (.leaf 90) (.leaf 91)) (.leaf 92) (.split (.leaf 93) (.leaf 94) (.split (.leaf 95) (.split (.leaf 96) (.leaf 97) (.leaf 98)) (.leaf 99)))) (.leaf 100)) (.split (.split (.split (.leaf 101) (.leaf 102) (.split (.leaf 103) (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.leaf 107))) (.leaf 108) (.leaf 109)) (.leaf 110) (.leaf 111)) (.leaf 112)) (.split (.split (.split (.split (.leaf 113) (.leaf 114) (.leaf 115)) (.leaf 116) (.split (.leaf 117) (.leaf 118) (.leaf 119))) (.leaf 120) (.leaf 121)) (.leaf 122) (.split (.leaf 123) (.leaf 124) (.leaf 125))) (.split (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.leaf 129) (.split (.leaf 130) (.leaf 131) (.split (.split (.leaf 132) (.leaf 133) (.leaf 134)) (.leaf 135) (.leaf 136))))))
theorem sector139_729 : Span 139 729 := section_paid cover139_729 paths (by decide +kernel)
#print axioms sector139_729
end CollatzConjecture.Row314Shared32DirectPage0943
