import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C3
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C35
import Collatz.Community.Ledger.Row314Common34C45
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C60
import Collatz.Community.Ledger.Row314Common34C61
import Collatz.Community.Ledger.Row314Common34C65
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C91
import Collatz.Community.Ledger.Row314Common34F20
import Collatz.Community.Ledger.Row314Common34F23
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet011
import Collatz.Community.Ledger.Row314Exact30ComplementWallet012
import Collatz.Community.Ledger.Row314Exact30ComplementWallet016
import Collatz.Community.Ledger.Row314Exact62Wallet05
import Collatz.Community.Ledger.Row314Exact62Wallet10
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314Shared32DirectPage0201
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p1 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p2 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p3 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p4 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p5 : Price := ⟨(22979479186,97844723712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1127 k⟩
private def p6 : Price := ⟨(673662610,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry43 k⟩
private def p7 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p8 : Price := ⟨(3240576658,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry280 k⟩
private def p9 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p10 : Price := ⟨(485159042098,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet248 k⟩
private def p11 : Price := ⟨(6068045458,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry443 k⟩
private def p12 : Price := ⟨(9691924114,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2940 k⟩
private def p13 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p14 : Price := ⟨(2444166802,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry416 k⟩
private def p15 : Price := ⟨(7276005010,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry992 k⟩
private def p16 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p17 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p18 : Price := ⟨(33684735250,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry339 k⟩
private def p19 : Price := ⟨(3652126354,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry993 k⟩
private def p20 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p21 : Price := ⟨(55578919474,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet645 k⟩
private def p22 : Price := ⟨(524068498,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry209 k⟩
private def p23 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p24 : Price := ⟨(60597498898,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1123 k⟩
private def p25 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p26 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p27 : Price := ⟨(316830610,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry238 k⟩
private def p28 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p29 : Price := ⟨(1016603460658,2087354105856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet166 k⟩
private def p30 : Price := ⟨(826058386,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry256 k⟩
private def p31 : Price := ⟨(1277642386,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry13 k⟩
private def p32 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p33 : Price := ⟨(485957209906,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet657 k⟩
private def p34 : Price := ⟨(5433759534898,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet652 k⟩
private def p35 : Price := ⟨(2959858372402,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet651 k⟩
private def p36 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p37 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p38 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p39 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p40 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p41 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p42 : Price := ⟨(70761121426,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1450 k⟩
private def p43 : Price := ⟨(41770092178,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry290 k⟩
private def p44 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p45 : Price := ⟨(9578456722,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray275 k⟩
private def p46 : Price := ⟨(109415827090,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1938 k⟩
private def p47 : Price := ⟨(3236669074,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray289 k⟩
private def p48 : Price := ⟨(51433768594,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1939 k⟩
private def p49 : Price := ⟨(14046385618,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1974 k⟩
private def p50 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p51 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p52 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p53 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p54 : Price := ⟨(28976902930,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry982 k⟩
private def p55 : Price := ⟨(19313226514,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry981 k⟩
private def p56 : Price := ⟨(36541304722,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 k⟩
private def p57 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p58 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p59 : Price := ⟨(16775592850,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry321 k⟩
private def p60 : Price := ⟨(1297148626,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry114 k⟩
private def p61 : Price := ⟨(4989020050,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry316 k⟩
private def p62 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p63 : Price := ⟨(192956050,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry149 k⟩
private def p64 : Price := ⟨(2004895378,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry117 k⟩
private def p65 : Price := ⟨(18108213778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry313 k⟩
private def p66 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p67 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p68 : Price := ⟨(97337259730,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1090 k⟩
private def p69 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p70 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p71 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p72 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p73 : Price := ⟨(2666778418,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet225 k⟩
private def p74 : Price := ⟨(1568218258,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry93 k⟩
private def p75 : Price := ⟨(15073767442,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry402 k⟩
private def p76 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p77 : Price := ⟨(4525026706,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry234 k⟩
private def p78 : Price := ⟨(33455322514,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry399 k⟩
private def p79 : Price := ⟨(52042125106,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet659 k⟩
private def p80 : Price := ⟨(120843154,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry8 k⟩
private def p81 : Price := ⟨(12980743570,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry250 k⟩
private def p82 : Price := ⟨(8054210962,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry479 k⟩
private def p83 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p84 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p85 : Price := ⟨(102876374674,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2107 k⟩
private def p86 : Price := ⟨(160858433170,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2090 k⟩
private def p87 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p88 : Price := ⟨(3259967122,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry123 k⟩
private def p89 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p90 : Price := ⟨(20486955826,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet958 k⟩
private def p91 : Price := ⟨(3959426962,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry170 k⟩
private def p92 : Price := ⟨(217411015474,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet753 k⟩
private def p93 : Price := ⟨(140101604146,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet752 k⟩
private def p94 : Price := ⟨(62792192818,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet751 k⟩
private def p95 : Price := ⟨(311912146,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry963 k⟩
private def p96 : Price := ⟨(31718860498,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry960 k⟩
private def p97 : Price := ⟨(6351709906,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry962 k⟩
private def p98 : Price := ⟨(1519871698,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2106 k⟩
private def p99 : Price := ⟨(8767629010,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1135 k⟩
private def p100 : Price := ⟨(4653352594,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1134 k⟩
private def p101 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p102 : Price := ⟨(8246118034,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1086 k⟩
private def p103 : Price := ⟨(37237147282,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry107 k⟩
private def p104 : Price := ⟨(15958903186,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry233 k⟩
private def p105 : Price := ⟨(278866070578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet191 k⟩
private def p106 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p107 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p108 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p109 : Price := ⟨(589262690098,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet11 k⟩
private def p110 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p111 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p112 : Price := ⟨(12243140775730,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet550 k⟩
private def p113 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p114 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p115 : Price := ⟨(214237057330,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet190 k⟩
private def p116 : Price := ⟨(2035227769138,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray394 k⟩
private def p117 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p118 : Price := ⟨(35092661554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet174 k⟩
private def p119 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p120 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p121 : Price := ⟨(32186581714,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry229 k⟩
private def p122 : Price := ⟨(10323136306,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet261 k⟩
private def p123 : Price := ⟨(628798426930,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet123 k⟩
private def p124 : Price := ⟨(319560781618,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet262 k⟩
private def p125 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p126 : Price := ⟨(98610095379250,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet837 k⟩
private def p127 : Price := ⟨(177774932579122,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet835 k⟩
private def p128 : Price := ⟨(31095170933554,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet658 k⟩
private def p129 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p130 : Price := ⟨(43766498962,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry400 k⟩
private def p131 : Price := ⟨(2930773906,1811939328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry325 k⟩
private def p132 : Price := ⟨(129750746770,130459631616),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1129 k⟩
private def p133 : Price := ⟨(18618467986,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2252 k⟩
private def p134 : Price := ⟨(4122953362,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2251 k⟩
private def p135 : Price := ⟨(9113725522,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry373 k⟩
private def p136 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p137 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p138 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p139 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p140 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p141 : Price := ⟨(3029483314,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 k⟩
private def p142 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p143 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p144 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p145 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p146 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141, p142, p143, p144, p145, p146]
private def entries : Array Entry := #[
  ⟨449,59049,0,287394645559967029768,37778931862957161709568,false,101⟩,
  ⟨20132,531441,1,93792006112778316577296293,2475880078570760549798248448,false,117⟩,
  ⟨197279,531441,2,1795088604758525715839934,4835703278458516698824704,false,109⟩,
  ⟨374426,4782969,3,189277205421001737895268,2417851639229258349412352,false,113⟩,
  ⟨1968749,4782969,4,3980911007323018084130869,9671406556917033397649408,false,107⟩,
  ⟨3563072,4782969,5,225147287280063413021271,302231454903657293676544,false,105⟩,
  ⟨905867,4782969,6,1831709550230343995764334,9671406556917033397649408,false,107⟩,
  ⟨2500190,4782969,7,40444093886954841026513158,77371252455336267181195264,false,117⟩,
  ⟨4094513,4782969,8,2069828480377091565215986,2417851639229258349412352,false,105⟩,
  ⟨1437308,4782969,1,726577569694170259986902,2417851639229258349412352,false,107⟩,
  ⟨3031631,4782969,9,784654395445208598079668378,1237940039285380274899124224,false,119⟩,
  ⟨4625954,4782969,10,4676957325027351652523570,4835703278458516698824704,false,118⟩,
  ⟨79181,531441,11,45030492263261791978541,302231454903657293676544,false,105⟩,
  ⟨256328,1594323,0,48591436854826963290240,302231454903657293676544,false,104⟩,
  ⟨787769,1594323,12,149335255156046061182422,302231454903657293676544,false,105⟩,
  ⟨1319210,1594323,13,62519768364316289768650,75557863725914323419136,false,102⟩,
  ⟨433475,531441,14,246518128865699987762904,302231454903657293676544,false,105⟩,
  ⟨138230,531441,15,78611765030334824609268,302231454903657293676544,false,105⟩,
  ⟨315377,4782969,16,1275417481468827893343644,19342813113834066795298816,false,113⟩,
  ⟨1909700,4782969,9,7723021852746850158443250,19342813113834066795298816,false,113⟩,
  ⟨3504023,4782969,17,14170626224024872423542857,19342813113834066795298816,false,118⟩,
  ⟨846818,1594323,2,328763418101904190244176351,618970019642690137449562112,false,116⟩,
  ⟨1378259,1594323,18,65318207761572375821211,75557863725914323419136,false,109⟩,
  ⟨492524,531441,19,280099401632773020393631,302231454903657293676544,false,105⟩,
  ⟨39815,59049,20,3338842829077183398256634368,4951760157141521099596496896,false,120⟩,
  ⟨7010,177147,21,382724585936562867934686,9671406556917033397649408,false,117⟩,
  ⟨66059,177147,22,429931494185396909,1152921504606846976,true,83⟩,
  ⟨125108,531441,23,142298519941970523604880,604462909807314587353088,false,113⟩,
  ⟨302255,531441,24,20983041781274946251,36893488147419103232,false,98⟩,
  ⟨479402,531441,25,2181095172587387660694427,2417851639229258349412352,false,115⟩,
  ⟨26693,531441,26,497433707343496503336215183,9903520314283042199192993792,false,120⟩,
  ⟨203840,531441,27,14150914346567704912,36893488147419103232,false,91⟩,
  ⟨380987,531441,28,56798244668257530422386040274,79228162514264337593543950336,true,121⟩,
  ⟨85742,177147,29,35714168549514091832,73786976294838206464,false,99⟩,
  ⟨144791,177147,30,942341051788440009,1152921504606846976,true,83⟩,
  ⟨46376,531441,31,1648389350930492810091,18889465931478580854784,false,98⟩,
  ⟨223523,531441,32,127118047916106982853652,302231454903657293676544,false,103⟩,
  ⟨400670,531441,4,14241366638582880046614,18889465931478580854784,false,98⟩,
  ⟨105425,531441,33,29275147647441854293,147573952589676412928,false,105⟩,
  ⟨282572,531441,34,78466465177333991935,147573952589676412928,false,105⟩,
  ⟨459719,531441,35,127657782707226129578,147573952589676412928,false,105⟩,
  ⟨164474,531441,36,5846048446814621888932,18889465931478580854784,false,98⟩,
  ⟨341621,4782969,2,5526203547029420035273554,77371252455336267181195264,false,113⟩,
  ⟨1935944,4782969,37,4008527492114113164246088765,9903520314283042199192993792,false,127⟩,
  ⟨3530267,4782969,38,913712616276057570497135375,1237940039285380274899124224,false,124⟩,
  ⟨873062,1594323,2,169476112504801396664883382,309485009821345068724781056,true,115⟩,
  ⟨1404503,1594323,39,66561958604797302955681,75557863725914323419136,true,108⟩,
  ⟨518768,531441,6,18439025734467009125455,18889465931478580854784,false,98⟩,
  ⟨13571,59049,40,33916847020813379638,147573952589676412928,false,94⟩,
  ⟨33254,531441,41,37823449111076644309267,604462909807314587353088,true,114⟩,
  ⟨210401,531441,42,934808928568417344115,2361183241434822606848,false,101⟩,
  ⟨387548,531441,43,1721870009046691546398,2361183241434822606848,false,101⟩,
  ⟨92303,177147,41,39369747991958516089011,75557863725914323419136,false,111⟩,
  ⟨151352,1594323,44,7345004380986401059506940,77371252455336267181195264,false,118⟩,
  ⟨682793,1594323,45,64717620832223613515439,151115727451828646838272,false,102⟩,
  ⟨1214234,1594323,46,1798273905981768163461,2361183241434822606848,false,101⟩,
  ⟨328499,531441,47,93409044195451742654138,151115727451828646838272,false,102⟩,
  ⟨505646,531441,48,2246577396032207681253,2361183241434822606848,false,101⟩,
  ⟨52937,531441,49,14699942453399739435,147573952589676412928,true,96⟩,
  ⟨230084,1594323,41,1395725871421672152075303,9671406556917033397649408,true,118⟩,
  ⟨761525,4782969,50,3153597820286759788970787855,19807040628566084398385987584,false,123⟩,
  ⟨2355848,4782969,16,9755944696475454588432783716,19807040628566084398385987584,false,123⟩,
  ⟨3950171,4782969,9,16358291572664149387894779578,19807040628566084398385987584,false,123⟩,
  ⟨1292966,1594323,40,125493283883195110674799553,154742504910672534362390528,false,114⟩,
  ⟨407231,4782969,51,421602406394540236161474971,4951760157141521099596496896,true,117⟩,
  ⟨2001554,4782969,52,32377955085026780250421445,77371252455336267181195264,false,121⟩,
  ⟨3595877,4782969,53,29084186285069434655409648,38685626227668133590597632,true,115⟩,
  ⟨938672,1594323,54,1390168160548588947462,2361183241434822606848,false,101⟩,
  ⟨1470113,1594323,55,2177229241026863149745,2361183241434822606848,false,101⟩,
  ⟨111986,531441,56,3980422181977231187224,18889465931478580854784,true,107⟩,
  ⟨289133,1594323,41,54810191070951598962593,302231454903657293676544,true,113⟩,
  ⟨820574,1594323,57,311108018744341393709558,604462909807314587353088,false,108⟩,
  ⟨1352015,1594323,58,64074456918347448686738,75557863725914323419136,false,111⟩,
  ⟨466280,531441,59,16573399469629618423748,18889465931478580854784,false,106⟩,
  ⟨171035,177147,60,583608166072252389757969,604462909807314587353088,true,107⟩,
  ⟨2636,19683,61,5059843032564030168143,37778931862957161709568,false,104⟩,
  ⟨9197,531441,62,163452040002003864857,9444732965739290427392,false,105⟩,
  ⟨186344,531441,63,52987141790641610783819,151115727451828646838272,true,102⟩,
  ⟨363491,531441,64,103359050941251159729909,151115727451828646838272,true,102⟩,
  ⟨68246,177147,65,29108803535352867229637,75557863725914323419136,false,107⟩,
  ⟨127295,531441,66,36196505407105094468455,151115727451828646838272,true,102⟩,
  ⟨304442,531441,67,86568414557714643414546,151115727451828646838272,true,102⟩,
  ⟨481589,1594323,68,713230852647521835211,2361183241434822606848,false,105⟩,
  ⟨1013030,4782969,69,131097509505776225484303627,618970019642690137449562112,false,124⟩,
  ⟨2607353,4782969,70,40223699735006444211,73786976294838206464,false,103⟩,
  ⟨4201676,4782969,71,135936047316892412612669518,154742504910672534362390528,false,119⟩,
  ⟨1544471,1594323,2,18737995887444543404253066,19342813113834066795298816,false,111⟩,
  ⟨28880,177147,72,394181348858123229256808,2417851639229258349412352,false,116⟩,
  ⟨87929,531441,73,200021982544646002065708,1208925819614629174706176,true,109⟩,
  ⟨265076,1594323,74,200999085249840797878144,1208925819614629174706176,false,106⟩,
  ⟨796517,1594323,0,75496794806839648680858,151115727451828646838272,false,103⟩,
  ⟨1327958,1594323,75,62934351978724598813473,75557863725914323419136,false,107⟩,
  ⟨442223,1594323,28,85842989137442029670669198,309485009821345068724781056,true,113⟩,
  ⟨973664,4782969,51,1968798532061358186586075,9671406556917033397649408,true,108⟩,
  ⟨2567987,4782969,53,10385201435400738638271757,19342813113834066795298816,true,114⟩,
  ⟨4162310,4782969,28,134662446453430087226970893,154742504910672534362390528,true,112⟩,
  ⟨1505105,1594323,76,1114526096413950890174,1180591620717411303424,true,102⟩,
  ⟨146978,531441,77,40813851759391861887,147573952589676412928,false,94⟩,
  ⟨324125,1594323,2,125836347190240345456186446,618970019642690137449562112,false,116⟩,
  ⟨855566,1594323,78,2534177300042244399561,4722366482869645213696,false,104⟩,
  ⟨1387007,1594323,79,2153932107808135081690244544,2475880078570760549798248448,true,125⟩,
  ⟨501272,1594323,2,6081587306787684883872361,19342813113834066795298816,false,111⟩,
  ⟨1032713,1594323,80,12529191678065707148971973,19342813113834066795298816,false,109⟩,
  ⟨1564154,1594323,81,144781463999509654342,147573952589676412928,false,94⟩,
  ⟨48563,59049,82,31070228015376913607925,37778931862957161709568,false,106⟩,
  ⟨15758,531441,83,73414392297381110406117916,2475880078570760549798248448,false,122⟩,
  ⟨192905,531441,84,14042308622202624380294792,38685626227668133590597632,false,114⟩,
  ⟨370052,531441,51,107750069459034675641975603,154742504910672534362390528,true,112⟩,
  ⟨74807,177147,85,124637667705503723758,295147905179352825856,false,99⟩,
  ⟨133856,177147,86,223020302765287999043,295147905179352825856,false,99⟩,
  ⟨35441,1594323,2,1719933900694463939336724,77371252455336267181195264,false,113⟩,
  ⟨566882,1594323,87,214924620201613695310431,604462909807314587353088,false,99⟩,
  ⟨1098323,1594323,88,13012883025126621596712,18889465931478580854784,false,101⟩,
  ⟨212588,531441,41,123800876748781923513634377,309485009821345068724781056,true,123⟩,
  ⟨389735,4782969,89,98508049778311753365988,1208925819614629174706176,false,109⟩,
  ⟨1984058,4782969,2,513518922734784660413139508,1237940039285380274899124224,false,117⟩,
  ⟨3578381,4782969,2,118549197119561994928578792938,158456325028528675187087900672,false,124⟩,
  ⟨921176,1594323,90,1430526817361534262613390059,2475880078570760549798248448,true,123⟩,
  ⟨1452617,1594323,41,8811797565957504345883137,9671406556917033397649408,true,118⟩,
  ⟨94490,531441,91,13434187041459070479960,75557863725914323419136,true,108⟩,
  ⟨271637,531441,70,38620141616763844953000,75557863725914323419136,false,113⟩,
  ⟨448784,1594323,92,696932720007234840450946074,2475880078570760549798248448,true,124⟩,
  ⟨980225,1594323,93,1522226079530821690383695557,2475880078570760549798248448,true,124⟩,
  ⟨1511666,1594323,94,2347519439054408540316445040,2475880078570760549798248448,true,124⟩,
  ⟨153539,1594323,62,1862784446568732043745049,19342813113834066795298816,false,116⟩,
  ⟨684980,1594323,95,16231228159856942009463,37778931862957161709568,true,102⟩,
  ⟨1216421,1594323,83,225189105058666634734,295147905179352825856,false,99⟩,
  ⟨330686,4782969,28,10955396174264746344753814870,158456325028528675187087900672,true,122⟩,
  ⟨1925009,4782969,26,1946233251457956077284234,4835703278458516698824704,false,109⟩,
  ⟨3519332,4782969,41,58296473096641931568072851017,79228162514264337593543950336,true,131⟩,
  ⟨862127,4782969,84,13946120366585904529614869,77371252455336267181195264,false,115⟩,
  ⟨2456450,4782969,96,19402606372899410932623,37778931862957161709568,true,102⟩,
  ⟨4050773,4782969,51,127982334642207192676586,151115727451828646838272,true,102⟩,
  ⟨1393568,1594323,97,33021864543393458324826,37778931862957161709568,true,102⟩,
  ⟨507833,4782969,2,2103018619137392715256670954,19807040628566084398385987584,false,121⟩,
  ⟨2102156,4782969,44,66416667902573299520252,151115727451828646838272,false,109⟩,
  ⟨3696479,4782969,98,29197144263295712116586,37778931862957161709568,true,102⟩,
  ⟨1039274,1594323,99,24626546351625200167144,37778931862957161709568,true,102⟩,
  ⟨1570715,1594323,100,2326220227454849212729,2361183241434822606848,false,99⟩,
  ⟨55124,59049,101,1155658124861801846760277094,1237940039285380274899124224,false,116⟩,
  ⟨4823,177147,102,64288209225334439215,2361183241434822606848,false,100⟩,
  ⟨63872,177147,103,851349289703608641497,2361183241434822606848,false,100⟩,
  ⟨122921,177147,104,13107282961455062750244,18889465931478580854784,false,107⟩,
  ⟨24506,59049,51,64220411209598731546019011,154742504910672534362390528,true,112⟩,
  ⟨44189,59049,2,452348617889933240885978,604462909807314587353088,false,106⟩,
  ⟨11384,1594323,83,2209865770082662676455828,309485009821345068724781056,false,119⟩,
  ⟨542825,1594323,105,26342883927632754729512357,77371252455336267181195264,false,121⟩,
  ⟨1074266,4782969,28,543055223049425456144903,2417851639229258349412352,true,106⟩,
  ⟨2668589,4782969,101,345345476981549629256282768,618970019642690137449562112,false,115⟩,
  ⟨4262912,4782969,26,2206675267449785366957880852,2475880078570760549798248448,false,118⟩,
  ⟨188531,4782969,106,3122951601797584903707301385,79228162514264337593543950336,false,123⟩,
  ⟨1782854,4782969,107,56328466618637779429541,151115727451828646838272,false,103⟩,
  ⟨3377177,14348907,108,18210197464618210709440983,77371252455336267181195264,false,121⟩,
  ⟨8160146,43046721,2,7333435824955049961639933,38685626227668133590597632,false,112⟩,
  ⟨22509053,129140163,83,13485763045007396327892761,77371252455336267181195264,false,117⟩,
  ⟨65555774,129140163,76,2513675553927647064850635193,4951760157141521099596496896,true,124⟩,
  ⟨108602495,129140163,109,33314098183798566117729066852,39614081257132168796771975168,false,130⟩,
  ⟨36857960,43046721,83,529981652961074224352613677,618970019642690137449562112,false,120⟩,
  ⟨12943115,14348907,37,69791032434842388830238021,77371252455336267181195264,false,120⟩,
  ⟨719972,1594323,2,139758759024013804331914132,309485009821345068724781056,false,115⟩,
  ⟨1251413,1594323,110,1897815851284860629480526,2417851639229258349412352,false,108⟩,
  ⟨365678,1594323,71,17746078099262058376045822,77371252455336267181195264,false,118⟩,
  ⟨897119,4782969,89,907010324674461404925928,4835703278458516698824704,false,111⟩,
  ⟨2491442,4782969,111,644841322878455544627413001,1237940039285380274899124224,false,124⟩,
  ⟨4085765,4782969,112,66093000165015560599611685,77371252455336267181195264,false,126⟩,
  ⟨1428560,4782969,53,722155344473814963508781,2417851639229258349412352,true,111⟩,
  ⟨3022883,4782969,113,1528105890883567746646231,2417851639229258349412352,false,113⟩,
  ⟨4617206,4782969,2,2334056437293320529783666,2417851639229258349412352,false,108⟩,
  ⟨70433,177147,26,7510404166942890645122,18889465931478580854784,false,101⟩,
  ⟨129482,1594323,16,3068198402393129836306,37778931862957161709568,false,104⟩,
  ⟨660923,1594323,50,15661175690045517072829,37778931862957161709568,false,104⟩,
  ⟨1192364,1594323,9,28254152977697904309352,37778931862957161709568,false,104⟩,
  ⟨306629,531441,84,1395044639669233711708509,2417851639229258349412352,false,110⟩,
  ⟨483776,531441,114,563454767636220542680562639,618970019642690137449562112,false,116⟩,
  ⟨31067,59049,41,1272094107286564441452363,2417851639229258349412352,true,116⟩,
  ⟨50750,177147,115,10569481677735988487,36893488147419103232,false,100⟩,
  ⟨109799,531441,116,30489748080278697197,147573952589676412928,false,105⟩,
  ⟨286946,1594323,28,27197803728271644958886,151115727451828646838272,true,102⟩,
  ⟨818387,1594323,117,77569712878881193904977,151115727451828646838272,true,110⟩,
  ⟨1349828,1594323,118,511766488117962971404272,604462909807314587353088,false,111⟩,
  ⟨464093,1594323,119,43988440111808161274250,151115727451828646838272,false,111⟩,
  ⟨995534,4782969,41,16104166274119289210938239,77371252455336267181195264,true,121⟩,
  ⟨2589857,4782969,84,10725013442363232837462187992,19807040628566084398385987584,false,123⟩,
  ⟨4184180,4782969,84,541480009954747738653880477,618970019642690137449562112,false,118⟩,
  ⟨1526975,4782969,120,1580862214559359076121878316,4951760157141521099596496896,false,118⟩,
  ⟨3121298,4782969,51,50491389587602074624802191,77371252455336267181195264,true,111⟩,
  ⟨4715621,14348907,9,50854538048476109123467318,154742504910672534362390528,false,116⟩,
  ⟨9498590,14348907,16,102435373018700287244264160,154742504910672534362390528,false,116⟩,
  ⟨14281559,14348907,50,154016207988924465365061003,154742504910672534362390528,false,116⟩,
  ⟨168848,177147,2,36873322304825780924877434,38685626227668133590597632,false,112⟩,
  ⟨17945,177147,121,1913525372430718540001,18889465931478580854784,false,106⟩,
  ⟨76994,1594323,122,1781687069500197951,36893488147419103232,false,100⟩,
  ⟨608435,1594323,123,14079516451973232361,36893488147419103232,false,100⟩,
  ⟨1139876,1594323,124,26377345834446266772,36893488147419103232,false,100⟩,
  ⟨254141,1594323,40,6166637214773587743412588,38685626227668133590597632,false,112⟩,
  ⟨785582,4782969,28,832824757773036520455641111254,5070602400912917605986812821504,true,127⟩,
  ⟨2379905,4782969,2,300768084296863363876090,604462909807314587353088,false,106⟩,
  ⟨3974228,4782969,70,1004511441798603119320906,1208925819614629174706176,false,117⟩,
  ⟨1317023,1594323,51,63914109399771353607623647,77371252455336267181195264,false,111⟩,
  ⟨431288,1594323,125,654065008059933495009154,2417851639229258349412352,false,107⟩,
  ⟨962729,1594323,126,45625486077177696192081,75557863725914323419136,false,119⟩,
  ⟨1494170,1594323,127,70811440652482470665126,75557863725914323419136,false,119⟩,
  ⟨136043,1594323,83,825258817995838906397838,9671406556917033397649408,false,114⟩,
  ⟨667484,1594323,44,64784976058157600623162252,154742504910672534362390528,false,119⟩,
  ⟨1198925,1594323,128,56819243666202040402323,75557863725914323419136,false,118⟩,
  ⟨313190,4782969,0,10132584248224938403098569,154742504910672534362390528,false,113⟩,
  ⟨1907513,4782969,129,964272175288267445685876,2417851639229258349412352,false,105⟩,
  ⟨3501836,4782969,26,7080890886792080915293307,9671406556917033397649408,false,110⟩,
  ⟨844631,4782969,130,1667858636777730170289,9444732965739290427392,false,102⟩,
  ⟨2438954,4782969,131,2465844714849703413463383,4835703278458516698824704,false,108⟩,
  ⟨4033277,4782969,72,8155491615338417959476500,9671406556917033397649408,false,118⟩,
  ⟨1376072,1594323,0,521716494863762388480038,604462909807314587353088,false,105⟩,
  ⟨490337,531441,132,34856956348693511657394,37778931862957161709568,false,104⟩,
  ⟨37628,59049,28,770372144711574351249078,1208925819614629174706176,true,105⟩,
  ⟨57311,177147,133,12222368936629695237685,37778931862957161709568,false,104⟩,
  ⟨116360,177147,134,24815346224282082474208,37778931862957161709568,false,104⟩,
  ⟨175409,177147,135,18704161755967234855365,18889465931478580854784,true,106⟩,
  ⟨1159,19683,72,8899742528754778835451,151115727451828646838272,false,112⟩,
  ⟨7720,177147,114,823217384435615663631,18889465931478580854784,false,101⟩,
  ⟨66769,531441,114,74163604461060513353,590295810358705651712,false,96⟩,
  ⟨243916,1594323,62,378786020789676935110515609,2475880078570760549798248448,false,123⟩,
  ⟨775357,1594323,23,1175858769837171665081264,2417851639229258349412352,false,115⟩,
  ⟨1306798,1594323,136,495452329061731112054691,604462909807314587353088,true,109⟩,
  ⟨421063,531441,50,7846605687570470621057168157,9903520314283042199192993792,false,122⟩,
  ⟨125818,177147,137,13416194672088002900153,18889465931478580854784,false,106⟩,
  ⟨27403,531441,138,62337001224057177665130,1208925819614629174706176,true,112⟩,
  ⟨204550,531441,139,116328068607233392308456,302231454903657293676544,false,110⟩,
  ⟨381697,531441,140,54267971727113122550161,75557863725914323419136,false,103⟩,
  ⟨86452,177147,51,589986276877047924564115,1208925819614629174706176,true,105⟩,
  ⟨145501,531441,106,161614835625313202495,590295810358705651712,false,96⟩,
  ⟨322648,4782969,2,334034469121373448091727892,4951760157141521099596496896,false,119⟩,
  ⟨1916971,4782969,120,992310594084273573978613584,2475880078570760549798248448,false,117⟩,
  ⟨3511294,4782969,2,1861226448494449074085234867887,2535301200456458802993406410752,false,128⟩,
  ⟨854089,4782969,106,442115021068549007356780595,2475880078570760549798248448,false,118⟩,
  ⟨2448412,4782969,2,1267408380592135857289529182,2475880078570760549798248448,false,118⟩,
  ⟨4042735,4782969,110,16741613920925781657778235245,19807040628566084398385987584,false,121⟩,
  ⟨1385530,1594323,37,262651174649564681640999,302231454903657293676544,false,112⟩,
  ⟨499795,531441,141,71058608110649638865525,75557863725914323419136,false,108⟩,
  ⟨47086,59049,41,964008284221390990554895,1208925819614629174706176,true,115⟩,
  ⟨14281,531441,142,519791695786542823005073,19342813113834066795298816,false,118⟩,
  ⟨191428,531441,58,435462254191535318006542,1208925819614629174706176,true,115⟩,
  ⟨368575,1594323,143,2235833406390431225533963,9671406556917033397649408,false,117⟩,
  ⟨900016,4782969,144,909939265338240393013976,4835703278458516698824704,false,117⟩,
  ⟨2494339,4782969,41,630460089539436489822209,1208925819614629174706176,true,115⟩,
  ⟨4088662,4782969,145,2066870725488625762781888,2417851639229258349412352,false,115⟩,
  ⟨1431457,1594323,37,67839357638034792895575,75557863725914323419136,false,110⟩,
  ⟨73330,1594323,41,466440360712246292009745771727,10141204801825835211973625643008,true,138⟩,
  ⟨604771,4782969,146,1222878125928515761481688,9671406556917033397649408,true,116⟩,
  ⟨2199094,4782969,3,542807655220645372806,1180591620717411303424,false,102⟩,
  ⟨3793417,4782969,0,1917620624301634506645324,2417851639229258349412352,false,107⟩,
  ⟨1136212,1594323,0,27569746253698233667979526,38685626227668133590597632,false,111⟩,
  ⟨250477,531441,40,71223418157478431066171,151115727451828646838272,false,104⟩,
  ⟨427624,531441,53,972762618464703840098176,1208925819614629174706176,true,110⟩,
  ⟨132379,177147,0,1850186730229206143899447937,2475880078570760549798248448,false,117⟩,
  ⟨33964,59049,41,11125729633356907672145267,19342813113834066795298816,true,119⟩,
  ⟨53647,59049,26,17573334004634929937245340,19342813113834066795298816,false,111⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover449_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.split (.split (.leaf 1) (.leaf 2) (.split (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.split (.leaf 6) (.leaf 7) (.leaf 8)) (.split (.leaf 9) (.leaf 10) (.leaf 11)))) (.split (.leaf 12) (.split (.leaf 13) (.leaf 14) (.leaf 15)) (.leaf 16)) (.split (.leaf 17) (.split (.split (.leaf 18) (.leaf 19) (.leaf 20)) (.leaf 21) (.leaf 22)) (.leaf 23))) (.leaf 24)) (.split (.split (.leaf 25) (.leaf 26) (.split (.leaf 27) (.leaf 28) (.leaf 29))) (.split (.split (.leaf 30) (.leaf 31) (.leaf 32)) (.leaf 33) (.leaf 34)) (.split (.split (.leaf 35) (.leaf 36) (.leaf 37)) (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.split (.leaf 41) (.split (.split (.leaf 42) (.leaf 43) (.leaf 44)) (.leaf 45) (.leaf 46)) (.leaf 47)))) (.split (.leaf 48) (.split (.split (.leaf 49) (.leaf 50) (.leaf 51)) (.leaf 52) (.split (.split (.leaf 53) (.leaf 54) (.leaf 55)) (.leaf 56) (.leaf 57))) (.split (.split (.leaf 58) (.split (.leaf 59) (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.leaf 63)) (.split (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.leaf 67) (.leaf 68))) (.split (.leaf 69) (.split (.leaf 70) (.leaf 71) (.leaf 72)) (.leaf 73)) (.leaf 74)))) (.split (.leaf 75) (.split (.split (.split (.leaf 76) (.leaf 77) (.leaf 78)) (.leaf 79) (.split (.leaf 80) (.leaf 81) (.split (.leaf 82) (.split (.leaf 83) (.leaf 84) (.leaf 85)) (.leaf 86)))) (.split (.leaf 87) (.split (.leaf 88) (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.split (.leaf 92) (.split (.leaf 93) (.leaf 94) (.leaf 95)) (.leaf 96))) (.split (.leaf 97) (.split (.leaf 98) (.leaf 99) (.leaf 100)) (.split (.leaf 101) (.leaf 102) (.leaf 103)))) (.leaf 104)) (.split (.split (.split (.leaf 105) (.leaf 106) (.leaf 107)) (.leaf 108) (.leaf 109)) (.split (.split (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.leaf 113) (.split (.split (.leaf 114) (.leaf 115) (.leaf 116)) (.leaf 117) (.leaf 118))) (.split (.leaf 119) (.leaf 120) (.split (.leaf 121) (.leaf 122) (.leaf 123))) (.split (.split (.leaf 124) (.leaf 125) (.leaf 126)) (.split (.split (.leaf 127) (.leaf 128) (.leaf 129)) (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133)) (.split (.split (.leaf 134) (.leaf 135) (.leaf 136)) (.leaf 137) (.leaf 138)))) (.leaf 139))) (.split (.split (.split (.leaf 140) (.leaf 141) (.leaf 142)) (.leaf 143) (.leaf 144)) (.split (.split (.split (.split (.leaf 145) (.leaf 146) (.split (.leaf 147) (.leaf 148) (.leaf 149))) (.split (.split (.leaf 150) (.leaf 151) (.split (.leaf 152) (.split (.leaf 153) (.split (.leaf 154) (.leaf 155) (.leaf 156)) (.leaf 157)) (.leaf 158))) (.leaf 159) (.leaf 160)) (.split (.leaf 161) (.split (.leaf 162) (.leaf 163) (.leaf 164)) (.split (.leaf 165) (.leaf 166) (.leaf 167)))) (.leaf 168) (.split (.split (.leaf 169) (.leaf 170) (.leaf 171)) (.leaf 172) (.leaf 173))) (.leaf 174) (.split (.leaf 175) (.split (.leaf 176) (.split (.leaf 177) (.leaf 178) (.leaf 179)) (.split (.leaf 180) (.split (.leaf 181) (.leaf 182) (.leaf 183)) (.split (.leaf 184) (.leaf 185) (.split (.leaf 186) (.leaf 187) (.leaf 188))))) (.leaf 189))) (.split (.split (.leaf 190) (.split (.split (.leaf 191) (.leaf 192) (.leaf 193)) (.split (.leaf 194) (.split (.leaf 195) (.leaf 196) (.leaf 197)) (.leaf 198)) (.split (.leaf 199) (.leaf 200) (.leaf 201))) (.split (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.split (.split (.leaf 205) (.leaf 206) (.leaf 207)) (.split (.leaf 208) (.leaf 209) (.leaf 210)) (.leaf 211)) (.leaf 212))) (.leaf 213) (.split (.leaf 214) (.leaf 215) (.leaf 216)))))
theorem sector449_2187 : Span 449 2187 := section_paid cover449_2187 paths (by decide +kernel)
private def cover1159_6561 : Row314OriginalTernaryCover.Cover := (.split (.leaf 217) (.split (.split (.leaf 218) (.split (.leaf 219) (.split (.leaf 220) (.leaf 221) (.leaf 222)) (.leaf 223)) (.leaf 224)) (.split (.split (.leaf 225) (.leaf 226) (.leaf 227)) (.leaf 228) (.split (.leaf 229) (.split (.split (.leaf 230) (.leaf 231) (.leaf 232)) (.split (.leaf 233) (.leaf 234) (.leaf 235)) (.leaf 236)) (.leaf 237))) (.leaf 238)) (.split (.split (.split (.leaf 239) (.leaf 240) (.split (.leaf 241) (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245))) (.split (.split (.leaf 246) (.split (.leaf 247) (.leaf 248) (.leaf 249)) (.leaf 250)) (.leaf 251) (.leaf 252)) (.leaf 253)) (.leaf 254) (.leaf 255)))
theorem sector1159_6561 : Span 1159 6561 := section_paid cover1159_6561 paths (by decide +kernel)
#print axioms sector449_2187
end CollatzConjecture.Row314Shared32DirectPage0201
