import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C40
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C45
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C72
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F24
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F33
import Collatz.Community.Ledger.Row314Common34F43
import Collatz.Community.Ledger.Row314Common34F46
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet014
import Collatz.Community.Ledger.Row314Exact30ComplementWallet020
import Collatz.Community.Ledger.Row314Exact30ComplementWallet054
import Collatz.Community.Ledger.Row314Exact30PositiveWallet015
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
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
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0309
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(126021325618,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet161 k⟩
private def p1 : Price := ⟨(203330736946,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet160 k⟩
private def p2 : Price := ⟨(48711914290,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet162 k⟩
private def p3 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p4 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p5 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p6 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p7 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p8 : Price := ⟨(188776607122,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2332 k⟩
private def p9 : Price := ⟨(99655338898,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1323 k⟩
private def p10 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p11 : Price := ⟨(4496543506,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry269 k⟩
private def p12 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p13 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p14 : Price := ⟨(29206162,191102976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry230 k⟩
private def p15 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p16 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p17 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p18 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p19 : Price := ⟨(25817215762,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2693 k⟩
private def p20 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p21 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p22 : Price := ⟨(50960129842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 k⟩
private def p23 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p24 : Price := ⟨(34960576402,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2339 k⟩
private def p25 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p26 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p27 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p28 : Price := ⟨(20472108850,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet99 k⟩
private def p29 : Price := ⟨(4053280402,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry611 k⟩
private def p30 : Price := ⟨(7677159058,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry610 k⟩
private def p31 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p32 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p33 : Price := ⟨(5261239954,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry603 k⟩
private def p34 : Price := ⟨(8885118610,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1893 k⟩
private def p35 : Price := ⟨(1535284882,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry186 k⟩
private def p36 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p37 : Price := ⟨(301798114354,2087354105856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1386 k⟩
private def p38 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p39 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p40 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p41 : Price := ⟨(790774702299442,10133099161583616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray375 k⟩
private def p42 : Price := ⟨(96301573426,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 k⟩
private def p43 : Price := ⟨(9242551090,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet91 k⟩
private def p44 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p45 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p46 : Price := ⟨(167690581714,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry442 k⟩
private def p47 : Price := ⟨(109708523218,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry167 k⟩
private def p48 : Price := ⟨(63497989522,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry37 k⟩
private def p49 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p50 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p51 : Price := ⟨(4043730322,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry413 k⟩
private def p52 : Price := ⟨(2279731636018,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1484 k⟩
private def p53 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p54 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p55 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p56 : Price := ⟨(47384774290,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1292 k⟩
private def p57 : Price := ⟨(32889259666,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1291 k⟩
private def p58 : Price := ⟨(2063730322,2038431744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry171 k⟩
private def p59 : Price := ⟨(85462930,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry38 k⟩
private def p60 : Price := ⟨(32319379090,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry309 k⟩
private def p61 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p62 : Price := ⟨(87649487506,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1465 k⟩
private def p63 : Price := ⟨(485159042098,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet248 k⟩
private def p64 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p65 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p66 : Price := ⟨(2645837074,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1647 k⟩
private def p67 : Price := ⟨(112508964658,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet728 k⟩
private def p68 : Price := ⟨(730984255282,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet729 k⟩
private def p69 : Price := ⟨(421746609970,927712935936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet842 k⟩
private def p70 : Price := ⟨(59942683666,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry325 k⟩
private def p71 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p72 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p73 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p74 : Price := ⟨(186339586834,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray339 k⟩
private def p75 : Price := ⟨(31720764178,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray485 k⟩
private def p76 : Price := ⟨(33736246930,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry272 k⟩
private def p77 : Price := ⟨(4745217682,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry438 k⟩
private def p78 : Price := ⟨(211915262098,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry164 k⟩
private def p79 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p80 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p81 : Price := ⟨(24497500690,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry357 k⟩
private def p82 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p83 : Price := ⟨(2320404274,28991029248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 k⟩
private def p84 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p85 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p86 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p87 : Price := ⟨(36160505362,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry748 k⟩
private def p88 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p89 : Price := ⟨(252200615952178,316659348799488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1077 k⟩
private def p90 : Price := ⟨(356898274354,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet793 k⟩
private def p91 : Price := ⟨(7189509841714,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1310 k⟩
private def p92 : Price := ⟨(13932758674,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry126 k⟩
private def p93 : Price := ⟨(42923787922,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry127 k⟩
private def p94 : Price := ⟨(7536119698,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry143 k⟩
private def p95 : Price := ⟨(23596435090,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry735 k⟩
private def p96 : Price := ⟨(52587464338,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1497 k⟩
private def p97 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p98 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p99 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p100 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p101 : Price := ⟨(11570798038834,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet272 k⟩
private def p102 : Price := ⟨(21466402688818,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet271 k⟩
private def p103 : Price := ⟨(1675193388850,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet270 k⟩
private def p104 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p105 : Price := ⟨(1306436953906,1391569403904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet97 k⟩
private def p106 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p107 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p108 : Price := ⟨(2516196754,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry443 k⟩
private def p109 : Price := ⟨(453546514,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry271 k⟩
private def p110 : Price := ⟨(14408894098,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry673 k⟩
private def p111 : Price := ⟨(3220664338,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry599 k⟩
private def p112 : Price := ⟨(5285384722,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry273 k⟩
private def p113 : Price := ⟨(2869465618,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry461 k⟩
private def p114 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p115 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p116 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p117 : Price := ⟨(2303249554,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry604 k⟩
private def p118 : Price := ⟨(21630602386,28991029248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1487 k⟩
private def p119 : Price := ⟨(195543486226,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1416 k⟩
private def p120 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p121 : Price := ⟨(10439284114,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry254 k⟩
private def p122 : Price := ⟨(14775469714,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry873 k⟩
private def p123 : Price := ⟨(43766498962,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry400 k⟩
private def p124 : Price := ⟨(24439146130,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry399 k⟩
private def p125 : Price := ⟨(9943631506,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry261 k⟩
private def p126 : Price := ⟨(220604050,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry122 k⟩
private def p127 : Price := ⟨(431550157618,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet155 k⟩
private def p128 : Price := ⟨(122312512306,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet156 k⟩
private def p129 : Price := ⟨(98160194098,130459631616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet219 k⟩
private def p130 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p131 : Price := ⟨(53425751698,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry398 k⟩
private def p132 : Price := ⟨(22964711986,24461180928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet217 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132]
private def entries : Array Entry := #[
  ⟨1798,19683,0,26964157485520382550,295147905179352825856,false,101⟩,
  ⟨8359,19683,1,125346792545304657835,295147905179352825856,false,101⟩,
  ⟨14920,19683,2,223729427605088933121,295147905179352825856,false,101⟩,
  ⟨3985,59049,3,167096511234719482845717247,2475880078570760549798248448,true,126⟩,
  ⟨23668,177147,4,41349577948262763865773849,309485009821345068724781056,false,120⟩,
  ⟨82717,177147,5,1102533324346245728357,2361183241434822606848,false,89⟩,
  ⟨141766,177147,6,1889594404824519930640,2361183241434822606848,false,89⟩,
  ⟨43351,177147,7,147923439964346775936788,604462909807314587353088,false,114⟩,
  ⟨102400,177147,8,170610877229875474472,295147905179352825856,true,102⟩,
  ⟨161449,531441,9,1434632065544851998711,4722366482869645213696,false,105⟩,
  ⟨338596,1594323,10,1002918075500466801092,4722366482869645213696,false,99⟩,
  ⟨870037,1594323,11,1288520118228507602828,2361183241434822606848,true,100⟩,
  ⟨1401478,1594323,3,2125395147475744568434281,2417851639229258349412352,true,116⟩,
  ⟨515743,1594323,12,1564288473585646526410395,4835703278458516698824704,false,109⟩,
  ⟨1047184,1594323,13,25409516531241216741482387,38685626227668133590597632,true,110⟩,
  ⟨1578625,1594323,14,2337934892199539872539,2361183241434822606848,false,89⟩,
  ⟨10546,177147,15,2249116504631458364647,37778931862957161709568,false,107⟩,
  ⟨69595,177147,16,243172864692778526329581756,618970019642690137449562112,true,122⟩,
  ⟨128644,177147,17,7023378196463675606449439,9671406556917033397649408,false,112⟩,
  ⟨30229,1594323,18,5730467200458299949767,302231454903657293676544,false,107⟩,
  ⟨561670,1594323,19,13309285687709674730243,37778931862957161709568,false,107⟩,
  ⟨1093111,4782969,20,141460892196110674421166514,618970019642690137449562112,true,114⟩,
  ⟨2687434,4782969,21,2717064313101620210190263,4835703278458516698824704,true,117⟩,
  ⟨4281757,4782969,22,1108215143915808198775080927,1237940039285380274899124224,false,125⟩,
  ⟨207376,4782969,3,858778063504044470665100691,19807040628566084398385987584,true,129⟩,
  ⟨1801699,4782969,12,3730562469846369635063552673,9903520314283042199192993792,false,120⟩,
  ⟨3396022,4782969,23,3600248784865647121814807136261,5070602400912917605986812821504,false,128⟩,
  ⟨738817,1594323,23,2240888932300006887562818,4835703278458516698824704,false,108⟩,
  ⟨1270258,1594323,24,940622564726443470175,1180591620717411303424,true,104⟩,
  ⟨384523,4782969,25,24880815013411623325430554,309485009821345068724781056,false,115⟩,
  ⟨1978846,4782969,26,2097848073484041905226120603098,5070602400912917605986812821504,false,131⟩,
  ⟨3573169,4782969,4,15152195495153391095553581428848,20282409603651670423947251286016,false,136⟩,
  ⟨915964,1594323,27,22225514372585403277235284,38685626227668133590597632,true,117⟩,
  ⟨1447405,4782969,25,1463363463130893658643119,4835703278458516698824704,false,109⟩,
  ⟨3041728,4782969,28,3075264555950399224918019,4835703278458516698824704,false,115⟩,
  ⟨4636051,4782969,25,74994650380318476659086158,77371252455336267181195264,false,113⟩,
  ⟨89278,531441,20,6498902319161335357444022,38685626227668133590597632,true,110⟩,
  ⟨266425,1594323,29,12626374389138919197684,75557863725914323419136,false,103⟩,
  ⟨797866,1594323,30,37812328964443693670729,75557863725914323419136,false,103⟩,
  ⟨1329307,4782969,13,2752437006707303738846961123,9903520314283042199192993792,true,118⟩,
  ⟨2923630,4782969,31,46185382421887597187636,75557863725914323419136,false,108⟩,
  ⟨4517953,4782969,13,142742673994384743321363,151115727451828646838272,true,102⟩,
  ⟨443572,1594323,32,688838822491166387580623769,2475880078570760549798248448,false,123⟩,
  ⟨975013,1594323,33,46207647156211951828411,75557863725914323419136,false,103⟩,
  ⟨1506454,1594323,34,71393601731516726301456,75557863725914323419136,false,103⟩,
  ⟨148327,531441,35,5272121695970060319422,18889465931478580854784,true,103⟩,
  ⟨325474,1594323,36,61699255145580021000972,302231454903657293676544,false,111⟩,
  ⟨856915,1594323,37,20305384180849889861645,37778931862957161709568,false,108⟩,
  ⟨1388356,1594323,38,16843961071873165874261923,19342813113834066795298816,false,118⟩,
  ⟨502621,531441,39,4573465339807346574321919,4835703278458516698824704,false,102⟩,
  ⟨49912,531441,10,14192579595199622029762,151115727451828646838272,false,104⟩,
  ⟨227059,1594323,40,43042992497206113983902,302231454903657293676544,false,107⟩,
  ⟨758500,4782969,12,191715747731233615834783,1208925819614629174706176,false,107⟩,
  ⟨2352823,4782969,3,38060225339911040473824791,77371252455336267181195264,true,121⟩,
  ⟨3947146,4782969,13,7794267922976456241970,9444732965739290427392,false,98⟩,
  ⟨1289941,1594323,41,238799442480121396258,295147905179352825856,true,118⟩,
  ⟨404206,1594323,26,9807905953827730766673416,38685626227668133590597632,false,114⟩,
  ⟨935647,4782969,3,31741254927833751420924681919839,162259276829213363391578010288128,true,142⟩,
  ⟨2529970,4782969,25,40925827282701272591646868,77371252455336267181195264,false,113⟩,
  ⟨4124293,4782969,4,2084882648994167551626407,2417851639229258349412352,false,113⟩,
  ⟨1467088,1594323,42,278111901866717342398998,302231454903657293676544,false,112⟩,
  ⟨108961,1594323,20,84604835099268815107786766,1237940039285380274899124224,true,115⟩,
  ⟨640402,1594323,20,7769554919704097501158366,19342813113834066795298816,true,109⟩,
  ⟨1171843,1594323,43,28434318581964239532515878,38685626227668133590597632,false,116⟩,
  ⟨286108,4782969,44,36157833390820305462767,604462909807314587353088,false,111⟩,
  ⟨1880431,4782969,45,237645469993258501247130,604462909807314587353088,false,113⟩,
  ⟨3474754,4782969,10,899344602307986835520497787,1237940039285380274899124224,false,117⟩,
  ⟨817549,4782969,20,1614380920702599542565,9444732965739290427392,false,98⟩,
  ⟨2411872,4782969,38,624246815800124552209580794,1237940039285380274899124224,false,124⟩,
  ⟨4006195,4782969,6,126573913032460690573236,151115727451828646838272,false,95⟩,
  ⟨1348990,4782969,46,85241462229556217992837,302231454903657293676544,true,109⟩,
  ⟨2943313,14348907,13,3967685984656540072213747,19342813113834066795298816,true,109⟩,
  ⟨7726282,14348907,12,10665257324476991833408870154,19807040628566084398385987584,false,121⟩,
  ⟨12509251,14348907,25,514614707251360614087,590295810358705651712,false,96⟩,
  ⟨4537636,4782969,47,286729098831994413777200,302231454903657293676544,true,109⟩,
  ⟨463255,1594323,48,2744313214165734088277,9444732965739290427392,false,107⟩,
  ⟨994696,1594323,49,193087325342231130846269474,309485009821345068724781056,false,114⟩,
  ⟨1526137,1594323,25,289305659455741686609234,302231454903657293676544,false,105⟩,
  ⟨168010,177147,50,35830389271704490995374,37778931862957161709568,false,108⟩,
  ⟨17107,177147,51,3648336203259501390928,37778931862957161709568,false,105⟩,
  ⟨76156,531441,20,43310169309098369673202,302231454903657293676544,true,103⟩,
  ⟨253303,531441,52,9003374225644841722836,18889465931478580854784,false,113⟩,
  ⟨430450,531441,3,62668238313353360757136767,77371252455336267181195264,true,121⟩,
  ⟨135205,177147,3,14763156878624909242354579,19342813113834066795298816,true,119⟩,
  ⟨36790,59049,53,94151943589723565637230,151115727451828646838272,false,100⟩,
  ⟨56473,177147,3,3083175525127106444444124,9671406556917033397649408,true,118⟩,
  ⟨115522,531441,54,32078947503489774459,147573952589676412928,false,94⟩,
  ⟨292669,531441,4,81270265033381912102,147573952589676412928,false,99⟩,
  ⟨469816,4782969,55,237498063190742447891600,2417851639229258349412352,true,111⟩,
  ⟨2064139,4782969,13,66780711014431694785858083,154742504910672534362390528,true,112⟩,
  ⟨3658462,4782969,54,225756732911407228291,295147905179352825856,false,95⟩,
  ⟨1001257,1594323,56,1482856187482402467589,2361183241434822606848,false,100⟩,
  ⟨1532698,1594323,57,2269917267960676669872,2361183241434822606848,false,100⟩,
  ⟨174571,177147,58,148918435881330136086621,151115727451828646838272,false,100⟩,
  ⟨6172,1594323,59,9140995640366409818,2361183241434822606848,false,100⟩,
  ⟨537613,1594323,60,25478466435796499587221,75557863725914323419136,true,108⟩,
  ⟨1069054,1594323,61,202657684044405096241067,302231454903657293676544,false,98⟩,
  ⟨183319,1594323,62,271494689133124477245,2361183241434822606848,true,105⟩,
  ⟨714760,1594323,63,16936892313782378872451,37778931862957161709568,false,111⟩,
  ⟨1246201,4782969,64,5039764411978200082598315,19342813113834066795298816,false,118⟩,
  ⟨2840524,4782969,49,2940766408513592921010665386,4951760157141521099596496896,false,118⟩,
  ⟨4434847,4782969,65,573919140945095827609520846,618970019642690137449562112,false,116⟩,
  ⟨360466,531441,23,6559928925706844708943419,9671406556917033397649408,false,109⟩,
  ⟨65221,531441,25,74182830185947468001650,604462909807314587353088,false,106⟩,
  ⟨242368,531441,3,275670466788385663786052,604462909807314587353088,true,114⟩,
  ⟨419515,531441,66,238579051695411929785207,302231454903657293676544,false,108⟩,
  ⟨124270,531441,67,141345375720093533263146,604462909807314587353088,false,114⟩,
  ⟨301417,531441,68,342833012322531729047508,604462909807314587353088,false,114⟩,
  ⟨478564,531441,69,544320648924969924831871,604462909807314587353088,false,114⟩,
  ⟨25855,177147,65,88223399489550273482167,604462909807314587353088,false,106⟩,
  ⟨84904,531441,31,49444016826366032088154532,309485009821345068724781056,false,120⟩,
  ⟨262051,531441,70,1164288992056384188306,2361183241434822606848,false,104⟩,
  ⟨439198,4782969,25,113674380758783442031698192,1237940039285380274899124224,false,117⟩,
  ⟨2033521,4782969,71,65790132565072108374760277,154742504910672534362390528,true,115⟩,
  ⟨3627844,4782969,72,117370967535296286495557119,154742504910672534362390528,true,115⟩,
  ⟨970639,1594323,73,47104363877383984441343590,77371252455336267181195264,false,112⟩,
  ⟨1502080,1594323,54,4555923835156004593858876,4835703278458516698824704,false,109⟩,
  ⟨143953,531441,26,41915620069924408751009592,154742504910672534362390528,false,116⟩,
  ⟨321100,531441,74,11413141484393138045874,18889465931478580854784,false,107⟩,
  ⟨498247,531441,75,17709630128219331664136,18889465931478580854784,false,107⟩,
  ⟨45538,531441,39,25897657503949389790602,302231454903657293676544,false,98⟩,
  ⟨222685,1594323,76,42213825268389495894261,302231454903657293676544,false,107⟩,
  ⟨754126,1594323,77,142957643569608593786443,302231454903657293676544,false,107⟩,
  ⟨1285567,1594323,3,31942438010333127203700609087,39614081257132168796771975168,true,130⟩,
  ⟨399832,1594323,78,37897549017731264262493,151115727451828646838272,true,111⟩,
  ⟨931273,4782969,25,241034467105015980601576308,1237940039285380274899124224,false,117⟩,
  ⟨2525596,4782969,10,83671186798951603912697728144,158456325028528675187087900672,false,124⟩,
  ⟨4119919,4782969,32,1066327826628602830534325790,1237940039285380274899124224,false,122⟩,
  ⟨1462714,1594323,79,277282734637900724309350,302231454903657293676544,false,98⟩,
  ⟨104587,177147,80,2788074856454176050999,4722366482869645213696,false,111⟩,
  ⟨163636,1594323,81,15510033839682575842009,151115727451828646838272,false,109⟩,
  ⟨695077,1594323,54,2158819507905892345056466204,4951760157141521099596496896,false,119⟩,
  ⟨1226518,1594323,7,465015408563606694936763,604462909807314587353088,false,114⟩,
  ⟨340783,531441,10,6056375666853579779507,9444732965739290427392,false,100⟩,
  ⟨517930,1594323,3,25134748982658871538040211,77371252455336267181195264,true,121⟩,
  ⟨1049371,4782969,82,556238618271972945629888932493,2535301200456458802993406410752,false,135⟩,
  ⟨2643694,4782969,83,42765472974369075926544907,77371252455336267181195264,true,116⟩,
  ⟨4238017,4782969,25,34277945229740582493471674,38685626227668133590597632,true,112⟩,
  ⟨1580812,4782969,84,204574890541021465756896722,618970019642690137449562112,false,118⟩,
  ⟨3175135,4782969,85,410898230421918178240084093,618970019642690137449562112,false,118⟩,
  ⟨4769458,4782969,86,617221570302814890723271464,618970019642690137449562112,false,118⟩,
  ⟨12733,177147,38,2715523070840806040073,37778931862957161709568,false,109⟩,
  ⟨71782,531441,4,1275708363207766106382,9444732965739290427392,false,105⟩,
  ⟨248929,531441,73,141566485923867613296432,302231454903657293676544,false,104⟩,
  ⟨426076,531441,54,7572197007033959724643,9444732965739290427392,false,100⟩,
  ⟨130831,177147,13,446423642338329288209923,604462909807314587353088,true,104⟩,
  ⟨32416,177147,87,432073885420308444932,2361183241434822606848,true,105⟩,
  ⟨91465,177147,12,5113422664008288791543197459,9903520314283042199192993792,false,120⟩,
  ⟨150514,4782969,88,304347370591096505760811,9671406556917033397649408,false,117⟩,
  ⟨1744837,4782969,4,28225196449840861106484850,77371252455336267181195264,false,118⟩,
  ⟨3339160,4782969,13,27655994334695910485444270107,39614081257132168796771975168,true,120⟩,
  ⟨681955,1594323,89,4039887009191699853351,9444732965739290427392,false,118⟩,
  ⟨1213396,1594323,90,112314552048512447851,147573952589676412928,false,104⟩,
  ⟨327661,1594323,91,3882114922499270627862,18889465931478580854784,false,114⟩,
  ⟨859102,1594323,92,162857657061207427937984,302231454903657293676544,false,108⟩,
  ⟨1390543,1594323,93,263601475362426525830165,302231454903657293676544,false,108⟩,
  ⟨504808,1594323,94,747618058805166895910,2361183241434822606848,false,102⟩,
  ⟨1036249,1594323,95,196438929828280460568711,302231454903657293676544,false,108⟩,
  ⟨1567690,1594323,96,297182748129499558460892,302231454903657293676544,false,108⟩,
  ⟨52099,59049,3,533320380605235081492303,604462909807314587353088,true,114⟩,
  ⟨19294,177147,97,263343537246006340246274,2417851639229258349412352,false,112⟩,
  ⟨78343,177147,98,267323520913939780845993,604462909807314587353088,false,105⟩,
  ⟨137392,1594323,36,53340291699641227563282108,618970019642690137449562112,false,122⟩,
  ⟨668833,1594323,88,519327263161075880092938667,1237940039285380274899124224,false,124⟩,
  ⟨1200274,4782969,3,636227545035345445587157918111,2535301200456458802993406410752,true,136⟩,
  ⟨2794597,4782969,64,723304660736083193319479371,1237940039285380274899124224,false,124⟩,
  ⟨4388920,4782969,65,70996958781117288642865870,77371252455336267181195264,false,113⟩,
  ⟨314539,1594323,99,61057369163303399195505156,309485009821345068724781056,false,122⟩,
  ⟨845980,4782969,25,112106864028161198378391874132,633825300114114700748351602688,false,126⟩,
  ⟨2440303,4782969,26,1263210797133591531098347797,2475880078570760549798248448,false,120⟩,
  ⟨4034626,4782969,31,4177008313314356762062172628,4951760157141521099596496896,false,124⟩,
  ⟨1377421,4782969,86,43518995612662778593536,151115727451828646838272,false,106⟩,
  ⟨2971744,4782969,84,93890904763272327539626,151115727451828646838272,false,106⟩,
  ⟨4566067,4782969,85,144262813913881876485717,151115727451828646838272,false,106⟩,
  ⟨491686,4782969,25,65156841797486035359996469268,633825300114114700748351602688,false,126⟩,
  ⟨2086009,4782969,26,1079812272795016675557736413,2475880078570760549798248448,false,120⟩,
  ⟨3680332,4782969,31,59534551009956360171577683,77371252455336267181195264,false,118⟩,
  ⟨1023127,1594323,73,387902856283661212599524,604462909807314587353088,false,105⟩,
  ⟨1554568,1594323,3,75441983089420724273139364,77371252455336267181195264,true,121⟩,
  ⟨38977,531441,100,709324959176787468389785,9671406556917033397649408,false,118⟩,
  ⟨216124,531441,20,31465017158526388807518389,77371252455336267181195264,true,111⟩,
  ⟨393271,531441,18,447308083153425608343102,604462909807314587353088,false,108⟩,
  ⟨98026,531441,101,13610272886071201420,73786976294838206464,false,106⟩,
  ⟨275173,531441,102,38205931651017270241,73786976294838206464,false,106⟩,
  ⟨452320,531441,103,62801590415963339063,73786976294838206464,false,106⟩,
  ⟨157075,4782969,55,325236783362214292679861744,9903520314283042199192993792,true,123⟩,
  ⟨1751398,4782969,25,110669257246599172742028,302231454903657293676544,false,105⟩,
  ⟨3345721,4782969,26,1731895914887727273035464584,2475880078570760549798248448,false,120⟩,
  ⟨688516,1594323,3,68430140610895844444327799699,158456325028528675187087900672,true,132⟩,
  ⟨1219957,4782969,104,18820308710821811549,73786976294838206464,false,97⟩,
  ⟨2814280,4782969,105,11381235377967695232223024,19342813113834066795298816,false,118⟩,
  ⟨4408603,4782969,106,69643905270491083973916,75557863725914323419136,true,113⟩,
  ⟨334222,1594323,107,253430358412853028721100,1208925819614629174706176,false,106⟩,
  ⟨865663,4782969,16,7169699912283252548019004318,39614081257132168796771975168,true,128⟩,
  ⟨2459986,4782969,28,636699802020645067091968458,1237940039285380274899124224,false,123⟩,
  ⟨4054309,4782969,3,1049346481782438492058343199,1237940039285380274899124224,true,125⟩,
  ⟨1397104,4782969,13,22600125969548923986315747,77371252455336267181195264,true,111⟩,
  ⟨2991427,4782969,13,193562173818644052186856675,309485009821345068724781056,true,113⟩,
  ⟨4585750,4782969,3,593447687518184816856900723,618970019642690137449562112,true,124⟩,
  ⟨511369,531441,26,2326532696886870955463898,2417851639229258349412352,false,110⟩,
  ⟨58660,59049,108,586409107557989401126,590295810358705651712,true,88⟩,
  ⟨31,6561,109,22457950521155303045,4722366482869645213696,false,99⟩,
  ⟨2218,59049,76,88698895082094650422,2361183241434822606848,false,100⟩,
  ⟨21901,59049,26,14348451439581083282726109,38685626227668133590597632,false,114⟩,
  ⟨41584,59049,77,1662821056038643054988,2361183241434822606848,false,100⟩,
  ⟨8779,59049,110,351052588574852717850,2361183241434822606848,false,100⟩,
  ⟨28462,59049,25,291357099277600491554028,604462909807314587353088,false,106⟩,
  ⟨48145,59049,111,15401397996251208979313,18889465931478580854784,true,103⟩,
  ⟨15340,19683,112,3680437692405664711667,4722366482869645213696,false,99⟩,
  ⟨4405,19683,11,1056900757478084037391,4722366482869645213696,true,101⟩,
  ⟨10966,19683,113,2631022918434632441957,4722366482869645213696,false,99⟩,
  ⟨17527,177147,114,7655232997860567443268703,77371252455336267181195264,false,118⟩,
  ⟨76576,1594323,20,3716183386996961833740861,77371252455336267181195264,false,111⟩,
  ⟨608017,4782969,115,19671067248072700596091664,154742504910672534362390528,false,121⟩,
  ⟨2202340,4782969,25,17812975554574219679222130,38685626227668133590597632,false,112⟩,
  ⟨3796663,4782969,116,119953844910665094568053,151115727451828646838272,true,99⟩,
  ⟨1139458,1594323,114,27000497244736884743426,37778931862957161709568,false,107⟩,
  ⟨253723,1594323,117,6012201765316239349222,37778931862957161709568,false,105⟩,
  ⟨785164,1594323,118,18605179052968626585744,37778931862957161709568,false,105⟩,
  ⟨1316605,1594323,25,249585250724968110578139,302231454903657293676544,true,105⟩,
  ⟨430870,531441,115,980146642675235369094032,1208925819614629174706176,false,114⟩,
  ⟨135625,177147,10,7404508496010593195508303,9671406556917033397649408,true,110⟩,
  ⟨37210,177147,13,4160521939515203531963865443,19807040628566084398385987584,true,119⟩,
  ⟨96259,531441,6,6842847706924373837423,37778931862957161709568,true,93⟩,
  ⟨273406,531441,119,19435824994576761073946,37778931862957161709568,true,108⟩,
  ⟨450553,531441,5,32028802282229148310468,37778931862957161709568,true,93⟩,
  ⟨155308,1594323,26,14720675737078003888349,151115727451828646838272,false,106⟩,
  ⟨686749,1594323,120,16273146221921888208610,37778931862957161709568,true,93⟩,
  ⟨1218190,1594323,121,923715952306376814244277,1208925819614629174706176,false,111⟩,
  ⟨332455,4782969,10,10755861203836422896201994,154742504910672534362390528,true,114⟩,
  ⟨1926778,4782969,25,974010877719696890890589,2417851639229258349412352,false,108⟩,
  ⟨3521101,4782969,25,113917531144284779137795730,154742504910672534362390528,false,114⟩,
  ⟨863896,1594323,122,327532885084896276599230,604462909807314587353088,true,108⟩,
  ⟨1395337,1594323,123,529020521687334472383592,604462909807314587353088,true,108⟩,
  ⟨509602,1594323,5,1509435890754719891220,4722366482869645213696,false,90⟩,
  ⟨1041043,1594323,124,394695430619042341860684,604462909807314587353088,true,108⟩,
  ⟨1572484,1594323,125,596183067221480537645047,604462909807314587353088,true,108⟩,
  ⟨56893,531441,20,64710532954692604557813,604462909807314587353088,true,104⟩,
  ⟨234040,531441,13,532396339114261600684323,1208925819614629174706176,true,105⟩,
  ⟨411187,531441,116,957820531014797304067152442,1237940039285380274899124224,true,112⟩,
  ⟨115942,1594323,126,5494711603701611242469,75557863725914323419136,false,99⟩,
  ⟨647383,1594323,127,122722664716025542862059,302231454903657293676544,false,112⟩,
  ⟨1178824,1594323,128,223466483017244640754241,302231454903657293676544,false,112⟩,
  ⟨293089,531441,129,42670171531683438797264746,77371252455336267181195264,true,115⟩,
  ⟨470236,4782969,23,30426928451909123492292517,309485009821345068724781056,false,114⟩,
  ⟨2064559,4782969,12,33397149598089369933471605,77371252455336267181195264,false,113⟩,
  ⟨3658882,4782969,25,947001073331223343901928687,1237940039285380274899124224,false,117⟩,
  ⟨1001677,1594323,107,24305306912021965839809799,38685626227668133590597632,false,111⟩,
  ⟨1533118,4782969,32,793611000630997554560192148,2475880078570760549798248448,false,123⟩,
  ⟨3127441,4782969,16,1580961289213461332512638,2417851639229258349412352,true,114⟩,
  ⟨4721764,4782969,130,1193455917811607057825040,1208925819614629174706176,true,110⟩,
  ⟨174991,1594323,131,2073287750239424323757,18889465931478580854784,false,105⟩,
  ⟨706432,1594323,13,274260832880742168724073443,618970019642690137449562112,true,114⟩,
  ⟨1237873,1594323,132,961168345523277762414522633,1237940039285380274899124224,true,115⟩,
  ⟨352138,531441,13,102533954720108270301462459,154742504910672534362390528,false,112⟩,
  ⟨529285,531441,55,77057394845166224211129652,77371252455336267181195264,true,116⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1798_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.split (.leaf 3) (.split (.leaf 4) (.leaf 5) (.leaf 6)) (.split (.leaf 7) (.leaf 8) (.split (.leaf 9) (.split (.leaf 10) (.leaf 11) (.leaf 12)) (.split (.leaf 13) (.leaf 14) (.leaf 15))))) (.split (.split (.leaf 16) (.leaf 17) (.leaf 18)) (.split (.split (.split (.leaf 19) (.leaf 20) (.split (.leaf 21) (.leaf 22) (.leaf 23))) (.split (.split (.leaf 24) (.leaf 25) (.leaf 26)) (.leaf 27) (.leaf 28)) (.split (.split (.leaf 29) (.leaf 30) (.leaf 31)) (.leaf 32) (.split (.leaf 33) (.leaf 34) (.leaf 35)))) (.split (.leaf 36) (.split (.leaf 37) (.leaf 38) (.split (.leaf 39) (.leaf 40) (.leaf 41))) (.split (.leaf 42) (.leaf 43) (.leaf 44))) (.split (.leaf 45) (.split (.leaf 46) (.leaf 47) (.leaf 48)) (.leaf 49))) (.split (.split (.leaf 50) (.split (.leaf 51) (.split (.leaf 52) (.leaf 53) (.leaf 54)) (.leaf 55)) (.split (.leaf 56) (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.leaf 60))) (.split (.split (.leaf 61) (.leaf 62) (.leaf 63)) (.split (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.split (.leaf 67) (.leaf 68) (.leaf 69)) (.split (.leaf 70) (.split (.leaf 71) (.leaf 72) (.leaf 73)) (.leaf 74))) (.split (.leaf 75) (.leaf 76) (.leaf 77))) (.leaf 78))) (.split (.split (.leaf 79) (.split (.leaf 80) (.leaf 81) (.leaf 82)) (.leaf 83)) (.leaf 84) (.split (.leaf 85) (.split (.leaf 86) (.leaf 87) (.split (.split (.leaf 88) (.leaf 89) (.leaf 90)) (.leaf 91) (.leaf 92))) (.leaf 93)))) (.split (.split (.split (.split (.split (.leaf 94) (.leaf 95) (.leaf 96)) (.split (.leaf 97) (.leaf 98) (.split (.leaf 99) (.leaf 100) (.leaf 101))) (.leaf 102)) (.split (.leaf 103) (.leaf 104) (.leaf 105)) (.split (.leaf 106) (.leaf 107) (.leaf 108))) (.split (.leaf 109) (.split (.leaf 110) (.leaf 111) (.split (.split (.leaf 112) (.leaf 113) (.leaf 114)) (.leaf 115) (.leaf 116))) (.split (.leaf 117) (.leaf 118) (.leaf 119))) (.split (.split (.leaf 120) (.split (.leaf 121) (.leaf 122) (.leaf 123)) (.split (.leaf 124) (.split (.leaf 125) (.leaf 126) (.leaf 127)) (.leaf 128))) (.leaf 129) (.split (.split (.leaf 130) (.leaf 131) (.leaf 132)) (.leaf 133) (.split (.leaf 134) (.split (.leaf 135) (.leaf 136) (.leaf 137)) (.split (.leaf 138) (.leaf 139) (.leaf 140)))))) (.split (.split (.leaf 141) (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.leaf 145)) (.split (.leaf 146) (.leaf 147) (.split (.split (.split (.leaf 148) (.leaf 149) (.leaf 150)) (.leaf 151) (.leaf 152)) (.split (.leaf 153) (.leaf 154) (.leaf 155)) (.split (.leaf 156) (.leaf 157) (.leaf 158)))) (.leaf 159)) (.split (.split (.leaf 160) (.leaf 161) (.split (.split (.leaf 162) (.leaf 163) (.split (.leaf 164) (.leaf 165) (.leaf 166))) (.split (.leaf 167) (.split (.leaf 168) (.leaf 169) (.leaf 170)) (.split (.leaf 171) (.leaf 172) (.leaf 173))) (.split (.split (.leaf 174) (.leaf 175) (.leaf 176)) (.leaf 177) (.leaf 178)))) (.split (.split (.leaf 179) (.leaf 180) (.leaf 181)) (.split (.leaf 182) (.leaf 183) (.leaf 184)) (.split (.split (.split (.leaf 185) (.leaf 186) (.leaf 187)) (.leaf 188) (.split (.leaf 189) (.leaf 190) (.leaf 191))) (.split (.leaf 192) (.split (.leaf 193) (.leaf 194) (.leaf 195)) (.split (.leaf 196) (.leaf 197) (.leaf 198))) (.leaf 199))) (.leaf 200))))
theorem sector1798_2187 : Span 1798 2187 := section_paid cover1798_2187 paths (by decide +kernel)
private def cover31_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 201) (.split (.split (.leaf 202) (.leaf 203) (.leaf 204)) (.split (.leaf 205) (.leaf 206) (.leaf 207)) (.leaf 208)) (.split (.leaf 209) (.leaf 210) (.split (.split (.leaf 211) (.split (.split (.leaf 212) (.split (.leaf 213) (.leaf 214) (.leaf 215)) (.leaf 216)) (.split (.leaf 217) (.leaf 218) (.leaf 219)) (.leaf 220)) (.leaf 221)) (.split (.leaf 222) (.split (.leaf 223) (.leaf 224) (.leaf 225)) (.split (.split (.leaf 226) (.leaf 227) (.leaf 228)) (.split (.split (.leaf 229) (.leaf 230) (.leaf 231)) (.leaf 232) (.leaf 233)) (.split (.leaf 234) (.leaf 235) (.leaf 236)))) (.split (.split (.leaf 237) (.leaf 238) (.leaf 239)) (.split (.split (.leaf 240) (.leaf 241) (.leaf 242)) (.leaf 243) (.split (.split (.leaf 244) (.leaf 245) (.leaf 246)) (.leaf 247) (.split (.leaf 248) (.leaf 249) (.leaf 250)))) (.split (.split (.leaf 251) (.leaf 252) (.leaf 253)) (.leaf 254) (.leaf 255))))))
theorem sector31_2187 : Span 31 2187 := section_paid cover31_2187 paths (by decide +kernel)
#print axioms sector1798_2187
end CollatzConjecture.Row314Shared32DirectPage0309
