import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry0
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C19
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C47
import Collatz.Community.Ledger.Row314Common34C50
import Collatz.Community.Ledger.Row314Common34C56
import Collatz.Community.Ledger.Row314Common34C68
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34F12
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F33
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet011
import Collatz.Community.Ledger.Row314Exact62Wallet12
import Collatz.Community.Ledger.Row314Exact62Wallet17
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry023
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
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314Shared32DirectPage0428
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p1 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p2 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p3 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p4 : Price := ⟨(1204239250,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def p5 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p6 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p7 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p8 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p9 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p10 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p11 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p12 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p13 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p14 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p15 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p16 : Price := ⟨(43282019890,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def p17 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p18 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p19 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p20 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p21 : Price := ⟨(13894730290,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def p22 : Price := ⟨(22126097912626,29686813949952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet615 k⟩
private def p23 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p24 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p25 : Price := ⟨(4871711314,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry232 k⟩
private def p26 : Price := ⟨(14261709394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry538 k⟩
private def p27 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p28 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p29 : Price := ⟨(2781717778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry661 k⟩
private def p30 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p31 : Price := ⟨(892342162,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry493 k⟩
private def p32 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p33 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p34 : Price := ⟨(217871115922,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry662 k⟩
private def p35 : Price := ⟨(57231517330,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry188 k⟩
private def p36 : Price := ⟨(51702140818,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2182 k⟩
private def p37 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p38 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p39 : Price := ⟨(5899321760050,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1247 k⟩
private def p40 : Price := ⟨(8061289426,12230590464),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry547 k⟩
private def p41 : Price := ⟨(92420486866,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry492 k⟩
private def p42 : Price := ⟨(410579619634,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet157 k⟩
private def p43 : Price := ⟨(63252293266,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry183 k⟩
private def p44 : Price := ⟨(121234351762,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1800 k⟩
private def p45 : Price := ⟨(116597695762,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry0.carry97 k⟩
private def p46 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p47 : Price := ⟨(5270234770,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry486 k⟩
private def p48 : Price := ⟨(82579646098,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry666 k⟩
private def p49 : Price := ⟨(53588616850,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry104 k⟩
private def p50 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p51 : Price := ⟨(118344224530,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry568 k⟩
private def p52 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p53 : Price := ⟨(7595228072242,9895604649984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet389 k⟩
private def p54 : Price := ⟨(70739445394,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry786 k⟩
private def p55 : Price := ⟨(7677159058,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry610 k⟩
private def p56 : Price := ⟨(37025155378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet542 k⟩
private def p57 : Price := ⟨(4053280402,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry611 k⟩
private def p58 : Price := ⟨(12757386898,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry386 k⟩
private def p59 : Price := ⟨(6985313074,10871635968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet388 k⟩
private def p60 : Price := ⟨(4515112594,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry467 k⟩
private def p61 : Price := ⟨(2703173266,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry468 k⟩
private def p62 : Price := ⟨(10609191730,32614907904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet423 k⟩
private def p63 : Price := ⟨(422833042,905969664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry382 k⟩
private def p64 : Price := ⟨(32997606706,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet262 k⟩
private def p65 : Price := ⟨(10381870738,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1603 k⟩
private def p66 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p67 : Price := ⟨(20045547154,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry151 k⟩
private def p68 : Price := ⟨(12797789842,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry150 k⟩
private def p69 : Price := ⟨(11934093106,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet158 k⟩
private def p70 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p71 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p72 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p73 : Price := ⟨(446905810,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry475 k⟩
private def p74 : Price := ⟨(7516564411186,19791209299968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet290 k⟩
private def p75 : Price := ⟨(249260338,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet390 k⟩
private def p76 : Price := ⟨(10521216658,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry193 k⟩
private def p77 : Price := ⟨(18560346706,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2710 k⟩
private def p78 : Price := ⟨(25016731282,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry648 k⟩
private def p79 : Price := ⟨(56529921682,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry367 k⟩
private def p80 : Price := ⟨(20184893074,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry1 k⟩
private def p81 : Price := ⟨(114511980178,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray283 k⟩
private def p82 : Price := ⟨(153166685842,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry668 k⟩
private def p83 : Price := ⟨(2430748306,2293235712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry534 k⟩
private def p84 : Price := ⟨(111920202178354,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1080 k⟩
private def p85 : Price := ⟨(39270972466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet267 k⟩
private def p86 : Price := ⟨(85407905931058,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet391 k⟩
private def p87 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p88 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p89 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p90 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p91 : Price := ⟨(2137886281522,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet122 k⟩
private def p92 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p93 : Price := ⟨(117941104018,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1814 k⟩
private def p94 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p95 : Price := ⟨(9324701074,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry203 k⟩
private def p96 : Price := ⟨(824657554,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry14 k⟩
private def p97 : Price := ⟨(59020677010,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1504 k⟩
private def p98 : Price := ⟨(1126647442,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry75 k⟩
private def p99 : Price := ⟨(17629187986,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry651 k⟩
private def p100 : Price := ⟨(3583085266,3623878656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def p101 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p102 : Price := ⟨(8375608594,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1514 k⟩
private def p103 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p104 : Price := ⟨(343111762,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry62 k⟩
private def p105 : Price := ⟨(222758829874,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k⟩
private def p106 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p107 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p108 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p109 : Price := ⟨(35365765570354,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet131 k⟩
private def p110 : Price := ⟨(281510055730,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet166 k⟩
private def p111 : Price := ⟨(1518460636978,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet165 k⟩
private def p112 : Price := ⟨(899985346354,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet181 k⟩
private def p113 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p114 : Price := ⟨(10365650578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1067 k⟩
private def p115 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p116 : Price := ⟨(401573170,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet111 k⟩
private def p117 : Price := ⟨(32931161362,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry274 k⟩
private def p118 : Price := ⟨(129222917938,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 k⟩
private def p119 : Price := ⟨(833357458,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry642 k⟩
private def p120 : Price := ⟨(106480311058,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry43 k⟩
private def p121 : Price := ⟨(380372626,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry643 k⟩
private def p122 : Price := ⟨(3548488978,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry164 k⟩
private def p123 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p124 : Price := ⟨(414337330,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 k⟩
private def p125 : Price := ⟨(6756124978,8153726976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet72 k⟩
private def p126 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p127 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p128 : Price := ⟨(163754112466,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry35 k⟩
private def p129 : Price := ⟨(86444701138,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry268 k⟩
private def p130 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130]
private def entries : Array Entry := #[
  ⟨1898,4782969,0,245648684317302363612118,618970019642690137449562112,true,114⟩,
  ⟨1596221,4782969,1,201727527895716811373827,604462909807314587353088,false,108⟩,
  ⟨3190544,4782969,2,3303138627568885818639893264,4951760157141521099596496896,false,118⟩,
  ⟨533339,4782969,3,539219494619397446807337,4835703278458516698824704,true,117⟩,
  ⟨2127662,4782969,0,275343435192179585674528598,618970019642690137449562112,true,114⟩,
  ⟨3721985,4782969,4,940755420064602144839288,1208925819614629174706176,false,107⟩,
  ⟨1064780,1594323,5,51672953226843166507151381,77371252455336267181195264,false,115⟩,
  ⟨179045,1594323,3,556091141439339823348525391,4951760157141521099596496896,true,127⟩,
  ⟨710486,4782969,6,735559286828837841071341452,4951760157141521099596496896,false,124⟩,
  ⟨2304809,4782969,7,19089168047008092327494720662,39614081257132168796771975168,false,124⟩,
  ⟨3899132,4782969,8,1009183181230796310200584688,1237940039285380274899124224,true,120⟩,
  ⟨1241927,1594323,9,235428746309429151799284,302231454903657293676544,false,105⟩,
  ⟨356192,531441,10,810268589688767863747819,1208925819614629174706176,false,115⟩,
  ⟨60947,531441,9,277286268694614422266548,2417851639229258349412352,false,108⟩,
  ⟨238094,531441,11,1083236815104367205403998,2417851639229258349412352,false,113⟩,
  ⟨415241,1594323,12,20151331856150613211108127,77371252455336267181195264,false,118⟩,
  ⟨946682,4782969,13,122511331576700539390681774,618970019642690137449562112,false,122⟩,
  ⟨2541005,4782969,9,2630677371660778014990985706,4951760157141521099596496896,false,119⟩,
  ⟨4135328,4782969,14,1070316022676987928714121716,1237940039285380274899124224,false,121⟩,
  ⟨1478123,1594323,15,286928667305499165327622559,309485009821345068724781056,false,122⟩,
  ⟨119996,177147,16,12795385566356219140133,18889465931478580854784,true,107⟩,
  ⟨21581,4782969,17,732128978204610562623924460864,162259276829213363391578010288128,false,136⟩,
  ⟨1615904,4782969,6,104558095146069332809097100,309485009821345068724781056,false,120⟩,
  ⟨3210227,4782969,18,51929941271629422262673024,77371252455336267181195264,false,121⟩,
  ⟨553022,1594323,19,209669815541623605359585,604462909807314587353088,false,117⟩,
  ⟨1084463,1594323,3,210512615497759642185697615,309485009821345068724781056,true,123⟩,
  ⟨198728,531441,20,28932374197759286337281085,77371252455336267181195264,false,120⟩,
  ⟨375875,531441,9,218891166731485501590729986,309485009821345068724781056,false,115⟩,
  ⟨80630,177147,9,17608143811526840445520404,38685626227668133590597632,false,112⟩,
  ⟨139679,531441,21,4964738371432761226517,18889465931478580854784,true,106⟩,
  ⟨316826,1594323,0,120119754829428851677646,604462909807314587353088,true,104⟩,
  ⟨848267,1594323,22,2572859131454936379696069,4835703278458516698824704,true,122⟩,
  ⟨1379708,4782969,23,348730018689536828830911,1208925819614629174706176,false,114⟩,
  ⟨2974031,4782969,3,1539492437799758275378443849,2475880078570760549798248448,true,126⟩,
  ⟨4568354,4782969,20,295598224665418140663900221,309485009821345068724781056,false,122⟩,
  ⟨493973,531441,24,280923450545362375408651,302231454903657293676544,false,105⟩,
  ⟨41264,59049,25,13200202123763882947355,18889465931478580854784,false,103⟩,
  ⟨8459,177147,26,14094033250278959636,295147905179352825856,false,99⟩,
  ⟨67508,177147,3,29485083737473216655402319,77371252455336267181195264,true,121⟩,
  ⟨126557,531441,18,73700668296780407621079723,309485009821345068724781056,false,123⟩,
  ⟨303704,531441,2,1381737017478349717677136,2417851639229258349412352,false,107⟩,
  ⟨480851,531441,6,70006002044419280026063756,77371252455336267181195264,false,118⟩,
  ⟨28142,59049,12,4609302030274433980679663,9671406556917033397649408,false,115⟩,
  ⟨47825,59049,0,979138026989180639153494,1208925819614629174706176,true,105⟩,
  ⟨15020,59049,27,307512571647719986539109,1208925819614629174706176,false,106⟩,
  ⟨34703,59049,28,363769776564529345591227288,618970019642690137449562112,false,116⟩,
  ⟨54386,177147,17,46394296585728032069857,151115727451828646838272,true,106⟩,
  ⟨113435,177147,1,96766205736337581015948,151115727451828646838272,true,106⟩,
  ⟨172484,177147,7,147138114886947129962039,151115727451828646838272,true,106⟩,
  ⟨4085,59049,29,5104822989943426656,73786976294838206464,false,97⟩,
  ⟨23768,177147,30,5068882219501140561487,37778931862957161709568,false,95⟩,
  ⟨82817,4782969,3,10717478006118644423801353,618970019642690137449562112,true,124⟩,
  ⟨1677140,4782969,3,54260204471753839226745971,154742504910672534362390528,true,122⟩,
  ⟨3271463,4782969,9,13547653048573186220485633650,19807040628566084398385987584,false,121⟩,
  ⟨614258,1594323,4,116443248974244455934858,302231454903657293676544,false,105⟩,
  ⟨1145699,1594323,31,13574191704716472114190,18889465931478580854784,false,106⟩,
  ⟨259964,531441,32,37847580241995564037174939,77371252455336267181195264,true,111⟩,
  ⟨437111,531441,0,1018207963633722449561168461,1237940039285380274899124224,true,115⟩,
  ⟨141866,177147,33,59091478114855302801,73786976294838206464,false,84⟩,
  ⟨43451,59049,15,29150018478964273495136717723,39614081257132168796771975168,false,129⟩,
  ⟨10646,531441,34,2956305758131581391,147573952589676412928,true,97⟩,
  ⟨187793,1594323,35,17799722082312096097109,151115727451828646838272,false,107⟩,
  ⟨719234,1594323,27,4362984398906985282764832,9671406556917033397649408,true,109⟩,
  ⟨1250675,1594323,36,463060704623168726520,590295810358705651712,false,102⟩,
  ⟨364940,4782969,37,24180413145790449739347801190,316912650057057350374175801344,false,124⟩,
  ⟨1959263,4782969,9,1014202837225074738521404276,2475880078570760549798248448,false,118⟩,
  ⟨3553586,4782969,9,58863878295957170830532917662,79228162514264337593543950336,false,123⟩,
  ⟨896381,1594323,38,84962267616458161358564,151115727451828646838272,false,104⟩,
  ⟨1427822,1594323,39,2165346828273083364874473,2417851639229258349412352,true,121⟩,
  ⟨69695,531441,9,2477236684982906957575,18889465931478580854784,false,101⟩,
  ⟨246842,531441,40,8773725328809100575836,18889465931478580854784,false,98⟩,
  ⟨423989,531441,32,987641542910626640304399962,1237940039285380274899124224,true,115⟩,
  ⟨128744,531441,41,4576066232924971496995,18889465931478580854784,false,108⟩,
  ⟨305891,1594323,5,29689323183448514874728669,154742504910672534362390528,false,116⟩,
  ⟨837332,1594323,42,9920673602743248656680,18889465931478580854784,false,111⟩,
  ⟨1368773,4782969,10,88567328749264580744212527,309485009821345068724781056,false,123⟩,
  ⟨2963096,4782969,10,383457997379425873971617194,618970019642690137449562112,false,124⟩,
  ⟨4557419,4782969,32,9215333394692540413356290,9671406556917033397649408,true,108⟩,
  ⟨483038,531441,2,72012187914531698045431009296,79228162514264337593543950336,false,122⟩,
  ⟨30329,177147,43,25266023117692123389,147573952589676412928,true,97⟩,
  ⟨89378,531441,44,24819113549194753677,147573952589676412928,true,97⟩,
  ⟨266525,531441,45,2312825971221465353,4611686018427387904,false,96⟩,
  ⟨443672,1594323,9,672845816403170803508826,2417851639229258349412352,false,108⟩,
  ⟨975113,1594323,46,46212386337903862082696,75557863725914323419136,false,110⟩,
  ⟨1506554,1594323,8,1169790417522010301329267053,1237940039285380274899124224,true,120⟩,
  ⟨148427,177147,47,123648658177476398675,147573952589676412928,true,97⟩,
  ⟨50012,177147,48,41663128960989502603,147573952589676412928,true,97⟩,
  ⟨109061,177147,49,90854446490881640246,147573952589676412928,true,97⟩,
  ⟨168110,177147,50,286813724714544697117249,302231454903657293676544,false,96⟩,
  ⟨17207,531441,51,38225651259094765991,1180591620717411303424,false,104⟩,
  ⟨194354,531441,28,55264792511773678993036,151115727451828646838272,false,104⟩,
  ⟨371501,531441,52,105636701662383227939127,151115727451828646838272,false,109⟩,
  ⟨76256,531441,53,10841759872350323181154,75557863725914323419136,true,116⟩,
  ⟨253403,531441,52,2305773724649926249868787,4835703278458516698824704,false,114⟩,
  ⟨430550,1594323,54,40809112681973248084828,151115727451828646838272,false,107⟩,
  ⟨961991,4782969,55,3799209243024283209621,18889465931478580854784,false,101⟩,
  ⟨2556314,4782969,56,5047848943425238413941,9444732965739290427392,false,106⟩,
  ⟨4150637,4782969,57,16392186530676670446144,18889465931478580854784,false,101⟩,
  ⟨1493432,1594323,58,141552930983192345977010,151115727451828646838272,false,107⟩,
  ⟨135305,531441,59,601158689503705666838,2361183241434822606848,true,98⟩,
  ⟨312452,531441,50,11372296355692379087841621,19342813113834066795298816,false,102⟩,
  ⟨489599,1594323,60,11601497869121355047487,37778931862957161709568,false,101⟩,
  ⟨1021040,1594323,61,24194475156773742284010,37778931862957161709568,false,101⟩,
  ⟨1552481,1594323,62,2299215777776633095033,2361183241434822606848,true,98⟩,
  ⟨36890,177147,63,31469286467028906456201,151115727451828646838272,false,102⟩,
  ⟨95939,177147,6,10230149452204806925284,18889465931478580854784,false,106⟩,
  ⟨154988,177147,64,33846554820671489113185655,38685626227668133590597632,false,117⟩,
  ⟨56573,531441,18,16086640950188474257188,151115727451828646838272,false,112⟩,
  ⟨233720,531441,5,2126673603225536742504893,4835703278458516698824704,false,111⟩,
  ⟨410867,531441,52,3650951851606486629667,4722366482869645213696,false,104⟩,
  ⟨115622,4782969,0,478810054965111329369502477,19807040628566084398385987584,true,119⟩,
  ⟨1709945,4782969,15,7081156931153806128831500420,19807040628566084398385987584,false,128⟩,
  ⟨3304268,4782969,15,1751488487339840118821566437204,2535301200456458802993406410752,false,135⟩,
  ⟨647063,4782969,3,10467157605578162483815162,77371252455336267181195264,true,121⟩,
  ⟨2241386,4782969,3,18128787545345125772107087,38685626227668133590597632,true,120⟩,
  ⟨3835709,4782969,20,60593742749806973246691,75557863725914323419136,false,110⟩,
  ⟨1178504,14348907,32,1626791546363635954114721939,19807040628566084398385987584,true,119⟩,
  ⟨5961473,43046721,20,85720191901586778683090813,618970019642690137449562112,false,123⟩,
  ⟨20310380,43046721,21,584087063564966982332555802,1237940039285380274899124224,false,122⟩,
  ⟨34659287,43046721,15,31147929478961262728091596,38685626227668133590597632,false,119⟩,
  ⟨10744442,14348907,65,28288813207132388216092,37778931862957161709568,false,103⟩,
  ⟨2772827,43046721,66,318964486535544518383504506,4951760157141521099596496896,false,131⟩,
  ⟨17121734,43046721,15,7878204822330872872996012913,19807040628566084398385987584,false,128⟩,
  ⟨31470641,43046721,18,27619460484542022080341,37778931862957161709568,false,110⟩,
  ⟨7555796,14348907,0,10429920714615229020064044717,19807040628566084398385987584,true,119⟩,
  ⟨12338765,14348907,5,545032562905725562224833397453,633825300114114700748351602688,false,128⟩,
  ⟨4367150,14348907,67,11498176823595871900728,37778931862957161709568,false,103⟩,
  ⟨9150119,14348907,68,24091154111248259137251,37778931862957161709568,false,103⟩,
  ⟨13933088,129140163,27,4173838950274917987416097,38685626227668133590597632,false,111⟩,
  ⟨56979809,129140163,69,1092419052341181601127379729,2475880078570760549798248448,true,123⟩,
  ⟨100026530,129140163,28,59928512870774014095629037,77371252455336267181195264,false,113⟩,
  ⟨28281995,43046721,24,794272674793149952888984,1208925819614629174706176,false,107⟩,
  ⟨42630902,129140163,70,6538570126666554542531705300,19807040628566084398385987584,true,122⟩,
  ⟨85677623,129140163,15,410653656339226541937303158,618970019642690137449562112,false,123⟩,
  ⟨128724344,129140163,71,4935815969760986035363924341,4951760157141521099596496896,false,119⟩,
  ⟨292769,531441,72,332996745937338158074570,604462909807314587353088,false,112⟩,
  ⟨469916,531441,0,68414000965091373293943438,77371252455336267181195264,true,111⟩,
  ⟨174671,531441,73,24833956858630753443954,75557863725914323419136,false,102⟩,
  ⟨351818,531441,74,6252488929241940989625,9444732965739290427392,false,114⟩,
  ⟨528965,531441,75,2350183312788759449689,2361183241434822606848,true,102⟩,
  ⟨6272,531441,76,27867285204715815793,2361183241434822606848,false,100⟩,
  ⟨183419,1594323,77,4346284616975946763071,37778931862957161709568,true,107⟩,
  ⟨714860,4782969,11,5646420634876111333197,37778931862957161709568,false,107⟩,
  ⟨2309183,4782969,9,1195337182250827682265217556,2475880078570760549798248448,false,118⟩,
  ⟨3903506,4782969,27,61664750420361771612486,75557863725914323419136,false,102⟩,
  ⟨1246301,1594323,11,14766119596140360618057,18889465931478580854784,true,106⟩,
  ⟨360566,531441,78,1601989446161264220358,2361183241434822606848,false,100⟩,
  ⟨65321,531441,79,4534702792148029425,36893488147419103232,false,96⟩,
  ⟨242468,531441,80,1077282059175748085503,2361183241434822606848,false,100⟩,
  ⟨419615,531441,81,29130361557094098246,36893488147419103232,false,96⟩,
  ⟨124370,531441,82,8633979252972374228,36893488147419103232,false,96⟩,
  ⟨301517,531441,83,21434172042696098446895,37778931862957161709568,false,95⟩,
  ⟨478664,531441,84,139375203657107397359284211,154742504910672534362390528,false,130⟩,
  ⟨25955,177147,85,5668135716567539954602195,38685626227668133590597632,false,118⟩,
  ⟨85004,177147,86,4532066518340718868359,9444732965739290427392,false,115⟩,
  ⟨144053,177147,9,15729276600839814507500310,19342813113834066795298816,false,111⟩,
  ⟨45638,59049,5,934362996633083262312669,1208925819614629174706176,false,109⟩,
  ⟨12833,59049,87,4105274082681603276534,18889465931478580854784,false,99⟩,
  ⟨32516,1594323,0,197248241332296000375374,9671406556917033397649408,true,108⟩,
  ⟨563957,4782969,17,2280700284647538088616768,19342813113834066795298816,false,113⟩,
  ⟨2158280,4782969,32,8728304655925560353716243,19342813113834066795298816,false,109⟩,
  ⟨3752603,4782969,1,15175909027203582618815979,19342813113834066795298816,false,113⟩,
  ⟨1095398,1594323,10,12978227759004527862255,18889465931478580854784,false,109⟩,
  ⟨209663,531441,33,119235840926121847927372,302231454903657293676544,false,96⟩,
  ⟨386810,531441,88,13748728701708809113721,18889465931478580854784,false,105⟩,
  ⟨91565,177147,9,159969163444149604349699444,309485009821345068724781056,false,115⟩,
  ⟨150614,531441,89,83647039217821108688,295147905179352825856,false,92⟩,
  ⟨327761,531441,71,2982374183364286611021219,4835703278458516698824704,false,109⟩,
  ⟨504908,4782969,90,255237515343544009849784,2417851639229258349412352,false,106⟩,
  ⟨2099231,14348907,91,176864676958882798831205,1208925819614629174706176,true,118⟩,
  ⟨6882200,14348907,0,4750048871741515287756237542,9903520314283042199192993792,true,118⟩,
  ⟨11665169,14348907,92,491407611684317790984327,604462909807314587353088,false,105⟩,
  ⟨3693554,4782969,9,7647799739035851063806715742,9903520314283042199192993792,false,120⟩,
  ⟨1036349,1594323,93,49114471638762025396461,75557863725914323419136,false,109⟩,
  ⟨1567790,1594323,0,38041818221602201533188054,38685626227668133590597632,true,110⟩,
  ⟨52199,59049,11,4274752350805501571342488,4835703278458516698824704,false,114⟩,
  ⟨19394,177147,94,4136069087082445210634,37778931862957161709568,false,95⟩,
  ⟨78443,531441,95,697043598947284685297,4722366482869645213696,false,100⟩,
  ⟨255590,531441,96,1162836869070762542010156,2417851639229258349412352,false,105⟩,
  ⟨432737,531441,97,15381151683441525977715,18889465931478580854784,false,107⟩,
  ⟨137492,531441,98,625536504797594019918522,2417851639229258349412352,false,105⟩,
  ⟨314639,531441,99,87371035840292163272,147573952589676412928,false,99⟩,
  ⟨491786,531441,100,2237437597617099586193347,2417851639229258349412352,false,108⟩,
  ⟨39077,59049,9,6400303244518329054315018,9671406556917033397649408,false,110⟩,
  ⟨58760,59049,101,18797080918276055052477,18889465931478580854784,false,99⟩,
  ⟨1239,19683,9,19027880952052695581518,302231454903657293676544,false,105⟩,
  ⟨7800,531441,11,4542452593901863574703934,309485009821345068724781056,false,120⟩,
  ⟨184947,1594323,102,8764983930204282211612,75557863725914323419136,false,106⟩,
  ⟨716388,1594323,103,1086430032176289813909064,2417851639229258349412352,true,111⟩,
  ⟨1247829,1594323,0,60556178514753363105488391,77371252455336267181195264,true,111⟩,
  ⟨362094,531441,9,102961812731835242215768,151115727451828646838272,false,104⟩,
  ⟨66849,177147,9,7299314232634621685354866,19342813113834066795298816,false,111⟩,
  ⟨125898,531441,104,286394137581513415634511,1208925819614629174706176,false,102⟩,
  ⟨303045,531441,24,11029910572582236915251671,19342813113834066795298816,false,111⟩,
  ⟨480192,531441,3,68271542749454137423242,75557863725914323419136,true,111⟩,
  ⟨27483,4782969,9,1820997445980477672788700143,316912650057057350374175801344,false,125⟩,
  ⟨1621806,4782969,9,214917094929999188928361218410,633825300114114700748351602688,false,126⟩,
  ⟨3216129,4782969,105,1664813261593896181684152644,2475880078570760549798248448,false,126⟩,
  ⟨558924,4782969,18,296268112951894799492687165716,2535301200456458802993406410752,false,136⟩,
  ⟨2153247,4782969,3,557308844289085807531162159,1237940039285380274899124224,true,125⟩,
  ⟨3747570,4782969,106,31038576769628135439921215790,39614081257132168796771975168,false,128⟩,
  ⟨1090365,4782969,13,4409547777831617565941364,19342813113834066795298816,false,117⟩,
  ⟨2684688,4782969,9,1389715475086033898373243294,2475880078570760549798248448,false,118⟩,
  ⟨4279011,4782969,38,69219026081550648384562297,77371252455336267181195264,false,113⟩,
  ⟨204630,531441,38,465494259005902922998391,1208925819614629174706176,false,107⟩,
  ⟨381777,4782969,9,49406266721324334339818132,618970019642690137449562112,false,116⟩,
  ⟨1976100,4782969,107,499471887894962982076177,1208925819614629174706176,false,114⟩,
  ⟨3570423,4782969,108,902447161099839373644902,1208925819614629174706176,false,112⟩,
  ⟨913218,1594323,109,173116279318784040772772,302231454903657293676544,false,119⟩,
  ⟨1444659,1594323,18,68465024405000784666237,75557863725914323419136,false,111⟩,
  ⟨86532,1594323,110,512614783513850682168,9444732965739290427392,false,109⟩,
  ⟨617973,1594323,111,3660859105426947491298,9444732965739290427392,false,109⟩,
  ⟨1149414,1594323,112,6809103427340044300429,9444732965739290427392,false,109⟩,
  ⟨263679,531441,113,2399277400296780214085195,4835703278458516698824704,true,117⟩,
  ⟨440826,531441,114,3917166497183872832381,4722366482869645213696,false,98⟩,
  ⟨145581,177147,32,1987015007625664754852891,2417851639229258349412352,true,106⟩,
  ⟨47166,177147,0,41200902204335580775923606,154742504910672534362390528,true,112⟩,
  ⟨106215,1594323,5,10309081908284417655191176,154742504910672534362390528,false,116⟩,
  ⟨637656,1594323,14,495119335028068766207904572,1237940039285380274899124224,false,121⟩,
  ⟨1169097,1594323,6,14183843981091596737098108,19342813113834066795298816,false,116⟩,
  ⟨283362,1594323,115,6714524796148879482940,37778931862957161709568,true,97⟩,
  ⟨814803,4782969,23,210889409427333302621120939,1237940039285380274899124224,false,124⟩,
  ⟨2409126,4782969,9,608921962098756569909654,1208925819614629174706176,false,107⟩,
  ⟨4003449,4782969,9,32380711529716254767308426,38685626227668133590597632,false,112⟩,
  ⟨1346244,1594323,9,133800308229605546602206147220,158456325028528675187087900672,false,124⟩,
  ⟨460509,531441,116,4190278614540675287723980,4835703278458516698824704,false,109⟩,
  ⟨165264,531441,9,1468532024584797536392,4722366482869645213696,false,99⟩,
  ⟨342411,531441,7,3115677885994338243540694,4835703278458516698824704,false,111⟩,
  ⟨519558,531441,117,18467105385991577382092,18889465931478580854784,false,108⟩,
  ⟨14361,19683,118,861388740447230044397,1180591620717411303424,false,104⟩,
  ⟨3426,6561,15,2525239378518034954186137,4835703278458516698824704,false,116⟩,
  ⟨5613,177147,119,38306856216088338152416,1208925819614629174706176,false,104⟩,
  ⟨64662,531441,30,294188086280643153147426,2417851639229258349412352,false,101⟩,
  ⟨241809,531441,24,4297416533946859126112,9444732965739290427392,false,100⟩,
  ⟨418956,531441,120,3722830427929977967619,4722366482869645213696,false,104⟩,
  ⟨123711,177147,121,844257402625841121289867,1208925819614629174706176,false,104⟩,
  ⟨25296,531441,0,235700152025607466564730198,4951760157141521099596496896,true,117⟩,
  ⟨202443,531441,37,224862917789552350810,590295810358705651712,false,95⟩,
  ⟨379590,531441,2,1726989057675759212058366,2417851639229258349412352,false,107⟩,
  ⟨84345,177147,27,35975451280578553765238,75557863725914323419136,false,102⟩,
  ⟨143394,177147,122,244645623423533312953186,302231454903657293676544,false,107⟩,
  ⟨44979,59049,13,942972021819410224737015361,1237940039285380274899124224,false,123⟩,
  ⟨12174,177147,32,10634481481239771519155107,154742504910672534362390528,true,112⟩,
  ⟨71223,177147,9,1898660780379148853758,4722366482869645213696,false,99⟩,
  ⟨130272,177147,123,3472782941335697258322,4722366482869645213696,false,92⟩,
  ⟨31857,59049,124,667874235311547941426098867,1237940039285380274899124224,false,115⟩,
  ⟨51540,177147,6,1406928274835079904156874,4835703278458516698824704,false,114⟩,
  ⟨110589,177147,123,1509414683827292735215855,2417851639229258349412352,false,101⟩,
  ⟨169638,177147,52,37045843683792728293653366,38685626227668133590597632,true,117⟩,
  ⟨18735,59049,125,392776448803685658115182372,1237940039285380274899124224,false,115⟩,
  ⟨38418,59049,126,805423128565479083081557114,1237940039285380274899124224,false,122⟩,
  ⟨58101,177147,127,6195423422888552388752,18889465931478580854784,false,97⟩,
  ⟨117150,531441,128,2081985344452457667835,9444732965739290427392,true,106⟩,
  ⟨294297,531441,129,5230229666365554476966,9444732965739290427392,true,106⟩,
  ⟨471444,531441,37,2144889340999334729240835,2417851639229258349412352,false,107⟩,
  ⟨176199,177147,130,19239322327593922176281788,19342813113834066795298816,false,117⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1898_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.leaf 6)) (.split (.leaf 7) (.split (.leaf 8) (.leaf 9) (.leaf 10)) (.leaf 11)) (.leaf 12)) (.split (.leaf 13) (.leaf 14) (.split (.leaf 15) (.split (.leaf 16) (.leaf 17) (.leaf 18)) (.leaf 19))) (.leaf 20)) (.split (.split (.split (.split (.leaf 21) (.leaf 22) (.leaf 23)) (.leaf 24) (.leaf 25)) (.leaf 26) (.leaf 27)) (.leaf 28) (.split (.leaf 29) (.split (.leaf 30) (.leaf 31) (.split (.leaf 32) (.leaf 33) (.leaf 34))) (.leaf 35))) (.leaf 36)) (.split (.split (.leaf 37) (.leaf 38) (.split (.leaf 39) (.leaf 40) (.leaf 41))) (.leaf 42) (.leaf 43)) (.split (.leaf 44) (.leaf 45) (.split (.leaf 46) (.leaf 47) (.leaf 48)))) (.split (.split (.leaf 49) (.split (.leaf 50) (.split (.split (.split (.leaf 51) (.leaf 52) (.leaf 53)) (.leaf 54) (.leaf 55)) (.leaf 56) (.leaf 57)) (.leaf 58)) (.leaf 59)) (.split (.split (.split (.leaf 60) (.split (.leaf 61) (.leaf 62) (.leaf 63)) (.split (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.leaf 67) (.leaf 68))) (.split (.leaf 69) (.leaf 70) (.leaf 71)) (.split (.leaf 72) (.split (.leaf 73) (.leaf 74) (.split (.leaf 75) (.leaf 76) (.leaf 77))) (.leaf 78))) (.split (.leaf 79) (.split (.leaf 80) (.leaf 81) (.split (.leaf 82) (.leaf 83) (.leaf 84))) (.leaf 85)) (.split (.leaf 86) (.leaf 87) (.leaf 88))) (.split (.split (.split (.leaf 89) (.leaf 90) (.leaf 91)) (.split (.leaf 92) (.leaf 93) (.split (.leaf 94) (.split (.leaf 95) (.leaf 96) (.leaf 97)) (.leaf 98))) (.split (.leaf 99) (.leaf 100) (.split (.leaf 101) (.leaf 102) (.leaf 103)))) (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.split (.split (.leaf 107) (.leaf 108) (.leaf 109)) (.split (.split (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.split (.leaf 113) (.leaf 114) (.leaf 115)) (.split (.split (.leaf 116) (.split (.leaf 117) (.leaf 118) (.leaf 119)) (.leaf 120)) (.split (.split (.leaf 121) (.leaf 122) (.leaf 123)) (.leaf 124) (.leaf 125)) (.split (.leaf 126) (.leaf 127) (.split (.split (.leaf 128) (.leaf 129) (.leaf 130)) (.leaf 131) (.split (.leaf 132) (.leaf 133) (.leaf 134)))))) (.leaf 135) (.leaf 136)) (.split (.leaf 137) (.leaf 138) (.leaf 139))))) (.split (.split (.split (.split (.leaf 140) (.split (.leaf 141) (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.leaf 145)) (.leaf 146)) (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.split (.leaf 150) (.leaf 151) (.leaf 152))) (.split (.leaf 153) (.leaf 154) (.leaf 155)) (.leaf 156)) (.split (.leaf 157) (.split (.split (.split (.leaf 158) (.split (.leaf 159) (.leaf 160) (.leaf 161)) (.leaf 162)) (.leaf 163) (.leaf 164)) (.leaf 165) (.split (.leaf 166) (.leaf 167) (.split (.split (.leaf 168) (.split (.leaf 169) (.leaf 170) (.leaf 171)) (.leaf 172)) (.leaf 173) (.leaf 174)))) (.leaf 175)) (.split (.split (.leaf 176) (.split (.leaf 177) (.leaf 178) (.leaf 179)) (.split (.leaf 180) (.leaf 181) (.leaf 182))) (.leaf 183) (.leaf 184))))
theorem sector1898_2187 : Span 1898 2187 := section_paid cover1898_2187 paths (by decide +kernel)
private def cover1239_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.leaf 185) (.split (.split (.split (.leaf 186) (.split (.leaf 187) (.leaf 188) (.leaf 189)) (.leaf 190)) (.leaf 191) (.split (.leaf 192) (.leaf 193) (.leaf 194))) (.split (.split (.split (.split (.leaf 195) (.leaf 196) (.leaf 197)) (.split (.leaf 198) (.leaf 199) (.leaf 200)) (.split (.leaf 201) (.leaf 202) (.leaf 203))) (.leaf 204) (.split (.split (.leaf 205) (.leaf 206) (.leaf 207)) (.leaf 208) (.leaf 209))) (.split (.split (.leaf 210) (.leaf 211) (.leaf 212)) (.leaf 213) (.leaf 214)) (.leaf 215)) (.split (.leaf 216) (.split (.split (.leaf 217) (.leaf 218) (.leaf 219)) (.split (.leaf 220) (.split (.leaf 221) (.leaf 222) (.leaf 223)) (.leaf 224)) (.leaf 225)) (.split (.leaf 226) (.leaf 227) (.leaf 228)))) (.leaf 229)) (.leaf 230) (.split (.split (.split (.leaf 231) (.split (.leaf 232) (.leaf 233) (.leaf 234)) (.leaf 235)) (.split (.split (.leaf 236) (.leaf 237) (.leaf 238)) (.leaf 239) (.leaf 240)) (.leaf 241)) (.split (.split (.leaf 242) (.leaf 243) (.leaf 244)) (.leaf 245) (.split (.leaf 246) (.leaf 247) (.leaf 248))) (.split (.leaf 249) (.leaf 250) (.split (.leaf 251) (.split (.leaf 252) (.leaf 253) (.leaf 254)) (.leaf 255)))))
theorem sector1239_2187 : Span 1239 2187 := section_paid cover1239_2187 paths (by decide +kernel)
#print axioms sector1898_2187
end CollatzConjecture.Row314Shared32DirectPage0428
