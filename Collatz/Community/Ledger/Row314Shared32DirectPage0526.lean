import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common34C1
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C21
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C29
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C38
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C67
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C87
import Collatz.Community.Ledger.Row314Common34C89
import Collatz.Community.Ledger.Row314Common34C9
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Common34F40
import Collatz.Community.Ledger.Row314Common34F41
import Collatz.Community.Ledger.Row314Common34F44
import Collatz.Community.Ledger.Row314Exact30ComplementWallet081
import Collatz.Community.Ledger.Row314Exact30PositiveWallet019
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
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
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0526
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(469288594,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry264 k⟩
private def p1 : Price := ⟨(922273426,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry265 k⟩
private def p2 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p3 : Price := ⟨(10181292562,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry103 k⟩
private def p4 : Price := ⟨(446905810,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry475 k⟩
private def p5 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p6 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p7 : Price := ⟨(21108399922,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 k⟩
private def p8 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p9 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p10 : Price := ⟨(498520882,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def p11 : Price := ⟨(674009650,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k⟩
private def p12 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p13 : Price := ⟨(420628114,254803968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def p14 : Price := ⟨(81030578482,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet19 k⟩
private def p15 : Price := ⟨(5914101394,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry316 k⟩
private def p16 : Price := ⟨(931268242,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k⟩
private def p17 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p18 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p19 : Price := ⟨(17409682,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def p20 : Price := ⟨(296101522,679477248),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry287 k⟩
private def p21 : Price := ⟨(55880009362,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry15 k⟩
private def p22 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p23 : Price := ⟨(84871038610,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2151 k⟩
private def p24 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p25 : Price := ⟨(113862067858,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry45 k⟩
private def p26 : Price := ⟨(181507802770,260919263232),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2866 k⟩
private def p27 : Price := ⟨(66312078994,97844723712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry944 k⟩
private def p28 : Price := ⟨(6531993298,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry11 k⟩
private def p29 : Price := ⟨(1111505176882,1236950581248),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 k⟩
private def p30 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p31 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p32 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p33 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p34 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p35 : Price := ⟨(1100105362,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry9 k⟩
private def p36 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p37 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p38 : Price := ⟨(152455474,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k⟩
private def p39 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p40 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p41 : Price := ⟨(5431025458,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet200 k⟩
private def p42 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p43 : Price := ⟨(22383350578,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k⟩
private def p44 : Price := ⟨(1493970994,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k⟩
private def p45 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p46 : Price := ⟨(1840362476338,2473901162496),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def p47 : Price := ⟨(8430820708041151282,10376293541461622784),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray475 k⟩
private def p48 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p49 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p50 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p51 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p52 : Price := ⟨(5327818642,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry62 k⟩
private def p53 : Price := ⟨(23499648658,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1682 k⟩
private def p54 : Price := ⟨(144733161106,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1758 k⟩
private def p55 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p56 : Price := ⟨(86751102610,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1759 k⟩
private def p57 : Price := ⟨(13684737682,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry890 k⟩
private def p58 : Price := ⟨(6436980370,21743271936),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry889 k⟩
private def p59 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p60 : Price := ⟨(198693347122,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def p61 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p62 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p63 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p64 : Price := ⟨(282956534578,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet65 k⟩
private def p65 : Price := ⟨(2430748306,2293235712),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry534 k⟩
private def p66 : Price := ⟨(3619538578,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry4 k⟩
private def p67 : Price := ⟨(12836611378,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet341 k⟩
private def p68 : Price := ⟨(70676839194418,118747255799808),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet345 k⟩
private def p69 : Price := ⟨(1505904274,764411904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry159 k⟩
private def p70 : Price := ⟨(3411438994,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry244 k⟩
private def p71 : Price := ⟨(28010759986,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k⟩
private def p72 : Price := ⟨(3274810642,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry315 k⟩
private def p73 : Price := ⟨(2949771826,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 k⟩
private def p74 : Price := ⟨(33372070105906,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1321 k⟩
private def p75 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p76 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p77 : Price := ⟨(9278876242,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1229 k⟩
private def p78 : Price := ⟨(63453975346,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet481 k⟩
private def p79 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p80 : Price := ⟨(1400915602,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry145 k⟩
private def p81 : Price := ⟨(494945938,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry197 k⟩
private def p82 : Price := ⟨(35165618578,86973087744),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry403 k⟩
private def p83 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p84 : Price := ⟨(18108213778,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry313 k⟩
private def p85 : Price := ⟨(195543486226,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1416 k⟩
private def p86 : Price := ⟨(118234074898,231928233984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1029 k⟩
private def p87 : Price := ⟨(16077373756210,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1322 k⟩
private def p88 : Price := ⟨(26627542930,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry865 k⟩
private def p89 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p90 : Price := ⟨(46151141842,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry141 k⟩
private def p91 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p92 : Price := ⟨(31866100498,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1259 k⟩
private def p93 : Price := ⟨(2180724461362,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1218 k⟩
private def p94 : Price := ⟨(12076329111346,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1217 k⟩
private def p95 : Price := ⟨(7128526786354,14843406974976),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1219 k⟩
private def p96 : Price := ⟨(33684735250,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry339 k⟩
private def p97 : Price := ⟨(149900050,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k⟩
private def p98 : Price := ⟨(15467923090,115964116992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry228 k⟩
private def p99 : Price := ⟨(3348519358258,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet518 k⟩
private def p100 : Price := ⟨(874618195762,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet519 k⟩
private def p101 : Price := ⟨(5822420520754,7421703487488),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet520 k⟩
private def p102 : Price := ⟨(182736809362,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry231 k⟩
private def p103 : Price := ⟨(23786587915570,39582418599936),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1424 k⟩
private def p104 : Price := ⟨(47675224594,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2258 k⟩
private def p105 : Price := ⟨(874999696342834,1266637395197952),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1294 k⟩
private def p106 : Price := ⟨(5675886226,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry283 k⟩
private def p107 : Price := ⟨(2052007570,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry177 k⟩
private def p108 : Price := ⟨(4289871250,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry246 k⟩
private def p109 : Price := ⟨(43399923346,43486543872),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry674 k⟩
private def p110 : Price := ⟨(4972708882,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry92 k⟩
private def p111 : Price := ⟨(4698898647346,16698832846848),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1950 k⟩
private def p112 : Price := ⟨(1987662610,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry594 k⟩
private def p113 : Price := ⟨(506455495335730,949978046398464),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet381 k⟩
private def p114 : Price := ⟨(10198619794,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2814 k⟩
private def p115 : Price := ⟨(36168500530,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet716 k⟩
private def p116 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p117 : Price := ⟨(1203619474,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry184 k⟩
private def p118 : Price := ⟨(4827498130,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry120 k⟩
private def p119 : Price := ⟨(179519390002,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet16 k⟩
private def p120 : Price := ⟨(10067036626,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry352 k⟩
private def p121 : Price := ⟨(3780263314,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry607 k⟩
private def p122 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p123 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p124 : Price := ⟨(485159042098,618475290624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet248 k⟩
private def p125 : Price := ⟨(9324701074,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry203 k⟩
private def p126 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p127 : Price := ⟨(519768082,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry192 k⟩
private def p128 : Price := ⟨(35365765570354,59373627899904),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet131 k⟩
private def p129 : Price := ⟨(8756107570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet399 k⟩
private def p130 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p131 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p132 : Price := ⟨(2026081935154,3710851743744),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 k⟩
private def p133 : Price := ⟨(87376447954,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2259 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133]
private def entries : Array Entry := #[
  ⟨1168,59049,0,1494806632970471723820,75557863725914323419136,false,100⟩,
  ⟨20851,59049,1,26680761208275246196865,75557863725914323419136,false,100⟩,
  ⟨40534,531441,2,23051873681591120297720,302231454903657293676544,false,104⟩,
  ⟨217681,531441,3,15474461497851277273739,37778931862957161709568,false,105⟩,
  ⟨394828,531441,4,28067438785503664510262,37778931862957161709568,false,101⟩,
  ⟨99583,177147,5,679597757383969835141583,1208925819614629174706176,true,115⟩,
  ⟨158632,4782969,6,5132198070939715445145210,154742504910672534362390528,false,114⟩,
  ⟨1752955,4782969,6,28356516520581946782971028,77371252455336267181195264,false,113⟩,
  ⟨3347278,4782969,7,423022921919484655026319,604462909807314587353088,false,112⟩,
  ⟨690073,1594323,6,8372178647880415557029044,19342813113834066795298816,false,111⟩,
  ⟨1221514,4782969,8,1206037029553909327972,4722366482869645213696,false,100⟩,
  ⟨2815837,43046721,6,2530562676517963304994628,38685626227668133590597632,false,112⟩,
  ⟨17164744,43046721,2,7897994966565892011619245640,19807040628566084398385987584,false,120⟩,
  ⟨31513651,43046721,9,475147201503382300625510098794132,649037107316853453566312041152512,true,134⟩,
  ⟨7598806,14348907,6,320107762064217725705984,604462909807314587353088,false,106⟩,
  ⟨12381775,14348907,10,4375459334018299196261309691112,5070602400912917605986812821504,false,134⟩,
  ⟨4410160,4782969,6,4458784103902214284393858,4835703278458516698824704,true,109⟩,
  ⟨335779,531441,11,190958237516956283451355,302231454903657293676544,false,105⟩,
  ⟨512926,531441,12,1166808223272701525374220,1208925819614629174706176,false,112⟩,
  ⟨7729,19683,5,7595615865399344548995025,19342813113834066795298816,true,119⟩,
  ⟨14290,19683,13,54856329049520964117556,75557863725914323419136,false,96⟩,
  ⟨3355,59049,9,35170271479615961304127527,618970019642690137449562112,true,114⟩,
  ⟨23038,177147,14,2515558451672007018617863,19342813113834066795298816,false,118⟩,
  ⟨82087,177147,15,1094136086785892246547,2361183241434822606848,false,98⟩,
  ⟨141136,177147,16,30099154676226663181282,37778931862957161709568,false,98⟩,
  ⟨42721,177147,17,142357174950094027922,590295810358705651712,false,103⟩,
  ⟨101770,1594323,6,39510628551262945322965470,618970019642690137449562112,false,116⟩,
  ⟨633211,4782969,5,160048156531353943884212,1208925819614629174706176,true,115⟩,
  ⟨2227534,4782969,5,2252093718944921341811755,4835703278458516698824704,false,117⟩,
  ⟨3821857,4782969,18,989182671811693288470184583,1237940039285380274899124224,false,122⟩,
  ⟨1164652,4782969,9,9419943923188674381027919,38685626227668133590597632,true,110⟩,
  ⟨2758975,4782969,19,697348520804522465975847,1208925819614629174706176,false,98⟩,
  ⟨4353298,4782969,20,2200647588018797715089138,2417851639229258349412352,false,104⟩,
  ⟨278917,1594323,21,3304598241523087040731,18889465931478580854784,false,104⟩,
  ⟨810358,4782969,22,104869471686375076211293992,618970019642690137449562112,false,118⟩,
  ⟨2404681,4782969,23,9496850938942620504592,18889465931478580854784,false,104⟩,
  ⟨3999004,4782969,24,517516151448168501177668733,618970019642690137449562112,false,118⟩,
  ⟨1341799,1594323,25,15897575529175474277253,18889465931478580854784,false,104⟩,
  ⟨456064,4782969,26,1801142596488383860050,18889465931478580854784,false,104⟩,
  ⟨2050387,4782969,5,16583948780164254675583023,38685626227668133590597632,true,120⟩,
  ⟨3644710,4782969,11,14739578761360149602891086,19342813113834066795298816,false,111⟩,
  ⟨987505,1594323,27,1462489554161418149801,2361183241434822606848,false,98⟩,
  ⟨1518946,1594323,28,4499101269279384704168,4722366482869645213696,false,102⟩,
  ⟨160819,177147,29,137187255088443169040496,151115727451828646838272,false,114⟩,
  ⟨9916,59049,13,101508513775958527472500,604462909807314587353088,false,99⟩,
  ⟨29599,177147,2,3231958937369565048073408,19342813113834066795298816,false,110⟩,
  ⟨88648,531441,30,100828784465079034512215,604462909807314587353088,false,111⟩,
  ⟨265795,1594323,31,25797667931094803651974796,154742504910672534362390528,false,130⟩,
  ⟨797236,4782969,32,6448208575109915147730946,38685626227668133590597632,false,114⟩,
  ⟨2391559,4782969,33,590314249196348867124,1180591620717411303424,false,105⟩,
  ⟨3985882,4782969,34,257909008481776033665035260,309485009821345068724781056,false,115⟩,
  ⟨1328677,1594323,32,32239834467885789973391253,38685626227668133590597632,false,114⟩,
  ⟨442942,531441,17,62975507208744428260117,75557863725914323419136,false,110⟩,
  ⟨147697,177147,35,503973989997675299321012,604462909807314587353088,false,99⟩,
  ⟨49282,59049,12,516591397868374957098231392,618970019642690137449562112,false,121⟩,
  ⟨16477,59049,5,22108053085894029178826979220,79228162514264337593543950336,true,131⟩,
  ⟨36160,1594323,36,1796942244098104013950930815,79228162514264337593543950336,false,122⟩,
  ⟨567601,1594323,37,1762895609303305200737434015,4951760157141521099596496896,false,123⟩,
  ⟨1099042,1594323,33,833369709069941137842512,1208925819614629174706176,false,115⟩,
  ⟨213307,531441,38,1895440473380630686265,4722366482869645213696,false,98⟩,
  ⟨390454,4782969,6,1579036505582787284004686,19342813113834066795298816,false,111⟩,
  ⟨1984777,4782969,5,1027410032238183622285349439,2475880078570760549798248448,true,126⟩,
  ⟨3579100,4782969,39,7237122624069415907101948,9671406556917033397649408,false,114⟩,
  ⟨921895,4782969,40,1908857836889836222654065146,9903520314283042199192993792,false,127⟩,
  ⟨2516218,4782969,41,39749384117005795458870,75557863725914323419136,false,105⟩,
  ⟨4110541,4782969,6,2127801178269632755529015318,2475880078570760549798248448,true,118⟩,
  ⟨1453336,4782969,42,376156122865160669487207055,1237940039285380274899124224,false,119⟩,
  ⟨3047659,4782969,22,788802802626954094453581797,1237940039285380274899124224,false,119⟩,
  ⟨4641982,4782969,24,1201449482388747519419956538,1237940039285380274899124224,false,119⟩,
  ⟨95209,1594323,32,4512137063517858221626,75557863725914323419136,false,105⟩,
  ⟨626650,1594323,43,237584733110581061557364,604462909807314587353088,false,111⟩,
  ⟨1158091,4782969,44,37467508882177643293161897,154742504910672534362390528,false,116⟩,
  ⟨2752414,4782969,45,5565521490775113838372420,9671406556917033397649408,false,115⟩,
  ⟨4346737,4782969,46,137333182443970702670659,151115727451828646838272,false,115⟩,
  ⟨272356,1594323,32,211475746902607730758593080,1237940039285380274899124224,false,119⟩,
  ⟨803797,1594323,47,145314826319087565,288230376151711744,true,118⟩,
  ⟨1335238,4782969,9,1382358808568259440921790079,4951760157141521099596496896,true,117⟩,
  ⟨2929561,4782969,48,194108513767387721010386462837,316912650057057350374175801344,true,126⟩,
  ⟨4523884,4782969,12,71465030619241437387890,75557863725914323419136,false,108⟩,
  ⟨449503,4782969,5,3635673334963946587646367,38685626227668133590597632,true,120⟩,
  ⟨2043826,4782969,14,1033180129844999444865349,2417851639229258349412352,false,115⟩,
  ⟨3638149,4782969,49,1839130676254752228002800,2417851639229258349412352,true,111⟩,
  ⟨980944,4782969,30,7934076249149294764379159,38685626227668133590597632,false,117⟩,
  ⟨2575267,4782969,34,5207321247926334823644588,9671406556917033397649408,false,110⟩,
  ⟨4169590,4782969,50,1029189872261394770043,1180591620717411303424,true,92⟩,
  ⟨1512385,4782969,6,400833877224149579894375054420,1267650600228229401496703205376,false,127⟩,
  ⟨3106708,4782969,51,49077515441192748967405,75557863725914323419136,false,103⟩,
  ⟨4701031,4782969,6,9282933752062190430056,9444732965739290427392,false,100⟩,
  ⟨154258,177147,45,8224398518370687308460,9444732965739290427392,false,105⟩,
  ⟨55843,59049,52,279124185798330558741,295147905179352825856,true,98⟩,
  ⟨5542,177147,42,1210314312957037880139804,38685626227668133590597632,false,114⟩,
  ⟨64591,177147,53,107616600460152301104,295147905179352825856,false,98⟩,
  ⟨123640,177147,22,27000731798069126940538226,38685626227668133590597632,false,114⟩,
  ⟨25225,531441,54,56037569449283712329,1180591620717411303424,false,101⟩,
  ⟨202372,531441,55,14386179510029466031077,37778931862957161709568,false,101⟩,
  ⟨379519,531441,56,843098649927557914612,1180591620717411303424,false,101⟩,
  ⟨84274,177147,12,280821624293494119065,590295810358705651712,false,101⟩,
  ⟨143323,1594323,57,6792346942763557968157,75557863725914323419136,true,104⟩,
  ⟨674764,1594323,6,8186445188625493104948002,19342813113834066795298816,false,111⟩,
  ⟨1206205,1594323,58,57164256093373106914248,75557863725914323419136,true,104⟩,
  ⟨320470,4782969,59,5184056365920193237619879,77371252455336267181195264,false,113⟩,
  ⟨1914793,4782969,60,991183163233033033536586647,2475880078570760549798248448,false,126⟩,
  ⟨3509116,4782969,6,56764891336144371358416714,77371252455336267181195264,false,113⟩,
  ⟨851911,4782969,61,1763950360869233867659011550,9903520314283042199192993792,true,121⟩,
  ⟨2446234,4782969,24,20746747080554828871229474514990,40564819207303340847894502572032,false,134⟩,
  ⟨4040557,4782969,62,2042553036391095865996339,2417851639229258349412352,false,112⟩,
  ⟨1383352,1594323,63,2097906377124523682301762,2417851639229258349412352,true,114⟩,
  ⟨497617,531441,64,565991599831201782804509,604462909807314587353088,false,114⟩,
  ⟨44908,177147,40,2394316440753841365626,9444732965739290427392,false,107⟩,
  ⟨103957,177147,60,88680972202671010796095,151115727451828646838272,false,112⟩,
  ⟨163006,177147,65,69526440676640279871101,75557863725914323419136,false,96⟩,
  ⟨12103,1594323,11,35849545414932643487,4722366482869645213696,false,99⟩,
  ⟨543544,1594323,9,13188888218595172745649178,38685626227668133590597632,true,110⟩,
  ⟨1074985,1594323,55,101891003754496942483782,151115727451828646838272,false,103⟩,
  ⟨189250,1594323,34,143502574694514887255723,1208925819614629174706176,false,107⟩,
  ⟨720691,1594323,32,8538716373427988731631,18889465931478580854784,false,103⟩,
  ⟨1252132,1594323,66,927200313578386396868,1180591620717411303424,false,97⟩,
  ⟨366397,531441,67,406974119769736842449,590295810358705651712,false,102⟩,
  ⟨71152,1594323,68,210752007743438021772,4722366482869645213696,true,114⟩,
  ⟨602593,1594323,69,114231946796799131285625,302231454903657293676544,true,98⟩,
  ⟨1134034,1594323,5,859903060392072916711233,1208925819614629174706176,true,115⟩,
  ⟨248299,531441,6,2259331260607347169160175,4835703278458516698824704,false,109⟩,
  ⟨425446,1594323,70,80650674029726098654900,302231454903657293676544,false,108⟩,
  ⟨956887,1594323,71,23218495018360985158026081,38685626227668133590597632,false,117⟩,
  ⟨1488328,1594323,72,275525693976722943788,295147905179352825856,false,98⟩,
  ⟨130201,531441,73,144620426276978775021,590295810358705651712,false,98⟩,
  ⟨307348,1594323,29,238645898656470672320166186,1237940039285380274899124224,false,127⟩,
  ⟨838789,1594323,6,636027908611586032506362,1208925819614629174706176,false,107⟩,
  ⟨1370230,1594323,64,33248101818126797570403617,38685626227668133590597632,true,120⟩,
  ⟨484495,531441,6,551066589712502657190814,604462909807314587353088,false,106⟩,
  ⟨31786,531441,74,564902197146606617495,9444732965739290427392,false,116⟩,
  ⟨208933,1594323,75,5069682714022848411820045,38685626227668133590597632,true,110⟩,
  ⟨740374,1594323,6,143719131652631143536150922,309485009821345068724781056,false,115⟩,
  ⟨1271815,1594323,2,3857512524891867184027208,4835703278458516698824704,false,108⟩,
  ⟨386080,4782969,10,199852493401774860555802459,2475880078570760549798248448,false,123⟩,
  ⟨1980403,4782969,10,64071615807835106905534183,154742504910672534362390528,false,119⟩,
  ⟨3574726,4782969,34,56470923231474260266762,75557863725914323419136,false,103⟩,
  ⟨917521,1594323,49,91190453742650331622410013296,158456325028528675187087900672,true,127⟩,
  ⟨1448962,4782969,76,46878004151093714198602193,154742504910672534362390528,false,122⟩,
  ⟨3043285,4782969,9,787670712970543138555191203,1237940039285380274899124224,true,115⟩,
  ⟨4637608,4782969,6,1200317392732336563521565946,1237940039285380274899124224,false,117⟩,
  ⟨90835,531441,77,12914535768941111097644,75557863725914323419136,false,106⟩,
  ⟨267982,531441,78,9753725528126946706096766,19342813113834066795298816,false,117⟩,
  ⟨445129,1594323,5,86407092796826501179712415,309485009821345068724781056,true,123⟩,
  ⟨976570,1594323,22,2962011917769919647207932,4835703278458516698824704,false,111⟩,
  ⟨1508011,1594323,79,285869563161839075842677,302231454903657293676544,false,110⟩,
  ⟨149884,531441,12,87285161823065576469818314,309485009821345068724781056,false,120⟩,
  ⟨327031,1594323,6,15870569313626161059282644,77371252455336267181195264,false,113⟩,
  ⟨858472,1594323,80,81369114841285644765005,151115727451828646838272,false,102⟩,
  ⟨1389913,1594323,81,131741023991895193711096,151115727451828646838272,false,102⟩,
  ⟨504178,1594323,82,47787842074212612134278,151115727451828646838272,false,107⟩,
  ⟨1035619,1594323,83,98159751224822161080368,151115727451828646838272,false,104⟩,
  ⟨1567060,1594323,84,37132915093857927506614,37778931862957161709568,false,106⟩,
  ⟨51469,177147,85,1372060682705426061097,4722366482869645213696,true,105⟩,
  ⟨110518,177147,83,94277850997183182901234,151115727451828646838272,false,104⟩,
  ⟨169567,177147,86,4520305004618522870228,4722366482869645213696,true,105⟩,
  ⟨18664,59049,83,1528468595905226249235652,4835703278458516698824704,false,109⟩,
  ⟨38347,1594323,87,221843697493145682,9223372036854775808,true,105⟩,
  ⟨569788,1594323,40,27651377300652670876997261,77371252455336267181195264,false,120⟩,
  ⟨1101229,1594323,11,835028043527574374021807,1208925819614629174706176,false,107⟩,
  ⟨215494,531441,88,478718520076505043185,1180591620717411303424,true,103⟩,
  ⟨392641,1594323,89,297727679254405851930173,1208925819614629174706176,false,107⟩,
  ⟨924082,1594323,90,10948483632176285054670,18889465931478580854784,false,108⟩,
  ⟨1455523,1594323,33,141270812885012305288655956,154742504910672534362390528,false,122⟩,
  ⟨97396,1594323,48,576972870889991935354,9444732965739290427392,true,101⟩,
  ⟨628837,1594323,61,3725217192803088744484,9444732965739290427392,true,101⟩,
  ⟨1160278,1594323,91,6873461514716185553615,9444732965739290427392,true,101⟩,
  ⟨274543,531441,92,39033303476664580921543,75557863725914323419136,false,108⟩,
  ⟨451690,1594323,93,2613088299640680151,9223372036854775808,true,102⟩,
  ⟨983131,1594323,94,5687545645258938753,9223372036854775808,true,102⟩,
  ⟨1514572,1594323,95,8762002990877197356,9223372036854775808,true,102⟩,
  ⟨156445,177147,96,4170500079961512113658,4722366482869645213696,false,105⟩,
  ⟨58030,59049,6,19009083126176949527141310,19342813113834066795298816,false,111⟩,
  ⟨1375,6561,9,253393847673312360354203,1208925819614629174706176,true,105⟩,
  ⟨3562,177147,97,1519372964995807296118,75557863725914323419136,false,100⟩,
  ⟨62611,177147,9,213642620322404654153307,604462909807314587353088,true,104⟩,
  ⟨121660,177147,98,12972820528901339060552,18889465931478580854784,false,106⟩,
  ⟨23245,177147,99,19364631165554815339,147573952589676412928,false,105⟩,
  ⟨82294,177147,100,68555948695446952982,147573952589676412928,false,105⟩,
  ⟨141343,177147,101,117747266225339090624,147573952589676412928,false,105⟩,
  ⟨42928,59049,40,28124174359345649067235501,38685626227668133590597632,false,119⟩,
  ⟨10123,177147,34,8635624724503786697356,151115727451828646838272,false,104⟩,
  ⟨69172,177147,18,59007533875113335643447,151115727451828646838272,false,109⟩,
  ⟨128221,1594323,102,1519158930912817841519,18889465931478580854784,false,107⟩,
  ⟨659662,1594323,6,125050361195824183356516,302231454903657293676544,false,105⟩,
  ⟨1191103,1594323,6,3612706871952692499979162,4835703278458516698824704,false,109⟩,
  ⟨305368,531441,6,711325478850700715152159380,1237940039285380274899124224,false,117⟩,
  ⟨482515,531441,36,2143806760048855095135,2361183241434822606848,false,97⟩,
  ⟨29806,531441,31,8475420369346767670896,151115727451828646838272,false,120⟩,
  ⟨206953,531441,103,117694659039912633233993,302231454903657293676544,false,120⟩,
  ⟨384100,531441,104,853275302113795824711,1180591620717411303424,false,103⟩,
  ⟨88855,177147,105,9252706330401593256,18446744073709551616,false,111⟩,
  ⟨147904,531441,6,10766513442923468877218138,38685626227668133590597632,false,112⟩,
  ⟨325051,1594323,106,30809534095676449749241,151115727451828646838272,false,104⟩,
  ⟨856492,1594323,107,81181443246285998695332,151115727451828646838272,false,104⟩,
  ⟨1387933,1594323,51,2104853638350328762262765,2417851639229258349412352,false,108⟩,
  ⟨502198,531441,75,146227723712142231750466902,154742504910672534362390528,true,112⟩,
  ⟨49489,177147,108,2638556093223551208004,9444732965739290427392,true,92⟩,
  ⟨108538,1594323,109,160744455976018000475,2361183241434822606848,false,100⟩,
  ⟨639979,1594323,110,60659554333074700976554,151115727451828646838272,false,107⟩,
  ⟨1171420,1594323,111,1734866616932566405041,2361183241434822606848,false,107⟩,
  ⟨285685,531441,40,20308711174501251259370,37778931862957161709568,false,109⟩,
  ⟨462832,531441,112,65803376924307276991786,75557863725914323419136,true,107⟩,
  ⟨167587,531441,59,1489174122841624137711,4722366482869645213696,false,99⟩,
  ⟨344734,531441,75,392101924326166085411341,604462909807314587353088,true,104⟩,
  ⟨521881,531441,113,9274836889509441893683,9444732965739290427392,false,118⟩,
  ⟨16684,531441,114,593020979958998283436,18889465931478580854784,true,106⟩,
  ⟨193831,1594323,115,9406477139674715343118155,77371252455336267181195264,false,118⟩,
  ⟨725272,1594323,116,68743934814036727350618,151115727451828646838272,true,107⟩,
  ⟨1256713,1594323,18,15246828027474723365978327,19342813113834066795298816,true,116⟩,
  ⟨370978,531441,45,13826521319458876182976704473,19807040628566084398385987584,false,126⟩,
  ⟨75733,1594323,117,14356536148805668388569,302231454903657293676544,true,105⟩,
  ⟨607174,1594323,118,115100354450024766280750,302231454903657293676544,true,105⟩,
  ⟨1138615,1594323,5,27628054112159214614135489,38685626227668133590597632,true,120⟩,
  ⟨252880,531441,6,36816237247394842382820858,77371252455336267181195264,false,113⟩,
  ⟨430027,531441,119,30569655631106900118759,37778931862957161709568,false,109⟩,
  ⟨134782,177147,120,1796505028441172760854,2361183241434822606848,false,102⟩,
  ⟨36367,177147,121,1938946243909529694864,9444732965739290427392,true,92⟩,
  ⟨95416,4782969,5,24695860809018640782651410,1237940039285380274899124224,true,125⟩,
  ⟨1689739,4782969,122,3498740324566496525992252990,9903520314283042199192993792,false,132⟩,
  ⟨3284062,4782969,123,849989220332605490715403924,1237940039285380274899124224,false,117⟩,
  ⟨626857,1594323,6,1946937048755397389257380330,4951760157141521099596496896,false,119⟩,
  ⟨1158298,1594323,79,1756603402247349164610781,2417851639229258349412352,false,113⟩,
  ⟨272563,531441,6,79363678380370149001285022,154742504910672534362390528,false,114⟩,
  ⟨449710,531441,51,31968875329734943145039,37778931862957161709568,false,102⟩,
  ⟨154465,531441,124,43922319401257191003330,151115727451828646838272,false,113⟩,
  ⟨331612,1594323,125,502902552276622613063632,2417851639229258349412352,false,109⟩,
  ⟨863053,4782969,6,55844398877285350237912854,309485009821345068724781056,true,115⟩,
  ⟨2457376,4782969,6,159006068817733706479505716,309485009821345068724781056,false,115⟩,
  ⟨4051699,4782969,11,16385483672386378920068638,19342813113834066795298816,false,111⟩,
  ⟨1394494,1594323,5,4229607290192256358677072,4835703278458516698824704,true,117⟩,
  ⟨508759,531441,126,18083267212809536111939,18889465931478580854784,true,98⟩,
  ⟨56050,1594323,18,43521161703960113091202339,1237940039285380274899124224,false,122⟩,
  ⟨587491,1594323,127,445476407681399939509352,1208925819614629174706176,false,105⟩,
  ⟨1118932,1594323,5,212112920221569082769515,302231454903657293676544,false,113⟩,
  ⟨233197,1594323,128,88413112772407839231767,604462909807314587353088,false,120⟩,
  ⟨764638,4782969,129,12369098639993430827354892,77371252455336267181195264,true,118⟩,
  ⟨2358961,4782969,76,152638064500422079551013161,309485009821345068724781056,false,123⟩,
  ⟨3953284,4782969,6,1023198937763481743170427742,1237940039285380274899124224,false,117⟩,
  ⟨1296079,1594323,12,8050907315851824837435276148,9903520314283042199192993792,false,125⟩,
  ⟨410344,1594323,130,311151316613107808986443,1208925819614629174706176,false,105⟩,
  ⟨941785,1594323,131,714126589817984200555169,1208925819614629174706176,false,105⟩,
  ⟨1473226,14348907,6,31775341881539145731523665,309485009821345068724781056,false,115⟩,
  ⟨6256195,129140163,132,937062582097135430368873,19342813113834066795298816,true,121⟩,
  ⟨49302916,129140163,6,1846166738343789423867118,4835703278458516698824704,false,109⟩,
  ⟨92349637,129140163,75,7252093868259766415166319734598,10141204801825835211973625643008,false,128⟩,
  ⟨20605102,129140163,60,3160334376130364947185057519,19807040628566084398385987584,false,129⟩,
  ⟨63651823,129140163,43,19067736820935663567670027,38685626227668133590597632,false,117⟩,
  ⟨106698544,129140163,36,2045628516063469318263630569,2475880078570760549798248448,false,117⟩,
  ⟨34954009,43046721,6,131754803237517636739212661904878,162259276829213363391578010288128,false,134⟩,
  ⟨11039164,14348907,18,952394727049743432858845902,1237940039285380274899124224,false,122⟩,
  ⟨3067549,4782969,6,1587901564680526347489328012,2475880078570760549798248448,true,118⟩,
  ⟨4661872,4782969,6,9426542672672317177429914,9671406556917033397649408,false,110⟩,
  ⟨115099,177147,133,1534151334948414693426,2361183241434822606848,false,102⟩,
  ⟨174148,177147,12,4984765705663397346318567382570,5070602400912917605986812821504,false,134⟩,
  ⟨5749,6561,6,66209024630191571468234,75557863725914323419136,false,103⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover1168_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 0) (.leaf 1) (.split (.split (.leaf 2) (.leaf 3) (.leaf 4)) (.leaf 5) (.split (.split (.split (.leaf 6) (.leaf 7) (.leaf 8)) (.leaf 9) (.split (.leaf 10) (.split (.split (.leaf 11) (.leaf 12) (.leaf 13)) (.leaf 14) (.leaf 15)) (.leaf 16))) (.leaf 17) (.leaf 18)))) (.leaf 19) (.leaf 20)) (.split (.split (.leaf 21) (.split (.leaf 22) (.leaf 23) (.leaf 24)) (.split (.leaf 25) (.split (.split (.leaf 26) (.split (.leaf 27) (.leaf 28) (.leaf 29)) (.split (.leaf 30) (.leaf 31) (.leaf 32))) (.split (.leaf 33) (.split (.leaf 34) (.leaf 35) (.leaf 36)) (.leaf 37)) (.split (.split (.leaf 38) (.leaf 39) (.leaf 40)) (.leaf 41) (.leaf 42))) (.leaf 43))) (.split (.leaf 44) (.split (.leaf 45) (.split (.leaf 46) (.split (.leaf 47) (.split (.leaf 48) (.leaf 49) (.leaf 50)) (.leaf 51)) (.leaf 52)) (.leaf 53)) (.leaf 54)) (.split (.leaf 55) (.split (.split (.split (.leaf 56) (.leaf 57) (.leaf 58)) (.leaf 59) (.split (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.split (.leaf 63) (.leaf 64) (.leaf 65)) (.split (.leaf 66) (.leaf 67) (.leaf 68)))) (.split (.split (.leaf 69) (.leaf 70) (.split (.leaf 71) (.leaf 72) (.leaf 73))) (.split (.leaf 74) (.leaf 75) (.split (.leaf 76) (.leaf 77) (.leaf 78))) (.split (.split (.leaf 79) (.leaf 80) (.leaf 81)) (.split (.leaf 82) (.leaf 83) (.leaf 84)) (.split (.leaf 85) (.leaf 86) (.leaf 87)))) (.leaf 88)) (.leaf 89))) (.split (.split (.split (.leaf 90) (.leaf 91) (.leaf 92)) (.split (.split (.leaf 93) (.leaf 94) (.leaf 95)) (.leaf 96) (.split (.split (.leaf 97) (.leaf 98) (.leaf 99)) (.split (.split (.leaf 100) (.leaf 101) (.leaf 102)) (.split (.leaf 103) (.leaf 104) (.leaf 105)) (.leaf 106)) (.leaf 107))) (.split (.leaf 108) (.leaf 109) (.leaf 110))) (.split (.split (.split (.split (.leaf 111) (.leaf 112) (.leaf 113)) (.split (.leaf 114) (.leaf 115) (.leaf 116)) (.leaf 117)) (.split (.split (.leaf 118) (.leaf 119) (.leaf 120)) (.leaf 121) (.split (.leaf 122) (.leaf 123) (.leaf 124))) (.split (.leaf 125) (.split (.leaf 126) (.leaf 127) (.leaf 128)) (.leaf 129))) (.split (.split (.leaf 130) (.split (.leaf 131) (.leaf 132) (.leaf 133)) (.split (.split (.leaf 134) (.leaf 135) (.leaf 136)) (.leaf 137) (.split (.leaf 138) (.leaf 139) (.leaf 140)))) (.split (.leaf 141) (.leaf 142) (.split (.leaf 143) (.leaf 144) (.leaf 145))) (.split (.leaf 146) (.split (.leaf 147) (.leaf 148) (.leaf 149)) (.split (.leaf 150) (.leaf 151) (.leaf 152)))) (.split (.leaf 153) (.leaf 154) (.leaf 155))) (.split (.leaf 156) (.split (.split (.split (.leaf 157) (.leaf 158) (.leaf 159)) (.leaf 160) (.split (.leaf 161) (.leaf 162) (.leaf 163))) (.split (.split (.leaf 164) (.leaf 165) (.leaf 166)) (.leaf 167) (.split (.leaf 168) (.leaf 169) (.leaf 170))) (.leaf 171)) (.leaf 172))))
theorem sector1168_2187 : Span 1168 2187 := section_paid cover1168_2187 paths (by decide +kernel)
private def cover1375_2187 : Row314OriginalTernaryCover.Cover := (.split (.leaf 173) (.split (.split (.split (.leaf 174) (.leaf 175) (.leaf 176)) (.split (.leaf 177) (.leaf 178) (.leaf 179)) (.leaf 180)) (.split (.split (.leaf 181) (.leaf 182) (.split (.split (.leaf 183) (.leaf 184) (.leaf 185)) (.leaf 186) (.leaf 187))) (.split (.split (.leaf 188) (.leaf 189) (.leaf 190)) (.leaf 191) (.split (.leaf 192) (.split (.leaf 193) (.leaf 194) (.leaf 195)) (.leaf 196))) (.split (.leaf 197) (.split (.split (.leaf 198) (.leaf 199) (.leaf 200)) (.leaf 201) (.leaf 202)) (.split (.leaf 203) (.leaf 204) (.leaf 205)))) (.split (.split (.split (.leaf 206) (.split (.leaf 207) (.leaf 208) (.leaf 209)) (.leaf 210)) (.split (.split (.leaf 211) (.leaf 212) (.leaf 213)) (.leaf 214) (.leaf 215)) (.leaf 216)) (.split (.leaf 217) (.split (.split (.split (.leaf 218) (.leaf 219) (.leaf 220)) (.leaf 221) (.leaf 222)) (.leaf 223) (.leaf 224)) (.split (.leaf 225) (.split (.leaf 226) (.split (.leaf 227) (.leaf 228) (.leaf 229)) (.leaf 230)) (.leaf 231))) (.split (.split (.split (.leaf 232) (.leaf 233) (.leaf 234)) (.split (.leaf 235) (.split (.leaf 236) (.leaf 237) (.leaf 238)) (.leaf 239)) (.split (.leaf 240) (.leaf 241) (.split (.split (.leaf 242) (.split (.split (.leaf 243) (.leaf 244) (.leaf 245)) (.split (.leaf 246) (.leaf 247) (.leaf 248)) (.leaf 249)) (.leaf 250)) (.leaf 251) (.leaf 252)))) (.leaf 253) (.leaf 254)))) (.leaf 255))
theorem sector1375_2187 : Span 1375 2187 := section_paid cover1375_2187 paths (by decide +kernel)
#print axioms sector1168_2187
end CollatzConjecture.Row314Shared32DirectPage0526
