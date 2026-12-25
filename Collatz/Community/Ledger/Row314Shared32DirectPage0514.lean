import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry3
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C26
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C40
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C43
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C47
import Collatz.Community.Ledger.Row314Common34C53
import Collatz.Community.Ledger.Row314Common34C54
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C60
import Collatz.Community.Ledger.Row314Common34C64
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C84
import Collatz.Community.Ledger.Row314Common34C89
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F20
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F37
import Collatz.Community.Ledger.Row314Common34F39
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry022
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
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314Shared32DirectPage0514
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(27432502930,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry26 k⟩
private def p1 : Price := ⟨(85414561426,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry25 k⟩
private def p2 : Price := ⟨(3999368242,4831838208),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def p3 : Price := ⟨(412706098,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def p4 : Price := ⟨(7838621798194,8349416423424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 k⟩
private def p5 : Price := ⟨(13507965586,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry142 k⟩
private def p6 : Price := ⟨(37674436402,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def p7 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p8 : Price := ⟨(124069267090,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry27 k⟩
private def p9 : Price := ⟨(182051325586,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry498 k⟩
private def p10 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p11 : Price := ⟨(1843185970,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def p12 : Price := ⟨(8296022737502002,15199648742375424),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1264 k⟩
private def p13 : Price := ⟨(363824434,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def p14 : Price := ⟨(11078111026,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k⟩
private def p15 : Price := ⟨(6246272818,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def p16 : Price := ⟨(1460530,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def p17 : Price := ⟨(12948819346,220150628352),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1499 k⟩
private def p18 : Price := ⟨(808768306,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet68 k⟩
private def p19 : Price := ⟨(5640606514,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet524 k⟩
private def p20 : Price := ⟨(3224687410,7247757312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet334 k⟩
private def p21 : Price := ⟨(1414434610,14495514624),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def p22 : Price := ⟨(28965468466,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def p23 : Price := ⟨(578518066,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def p24 : Price := ⟨(41121874,339738624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 k⟩
private def p25 : Price := ⟨(122253161266,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k⟩
private def p26 : Price := ⟨(91815331474,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2871 k⟩
private def p27 : Price := ⟨(149797389970,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2872 k⟩
private def p28 : Price := ⟨(169124742802,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1103 k⟩
private def p29 : Price := ⟨(53160625810,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2071 k⟩
private def p30 : Price := ⟨(2521372978,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet152 k⟩
private def p31 : Price := ⟨(290319321394,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def p32 : Price := ⟨(15538220434,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1863 k⟩
private def p33 : Price := ⟨(6039893458,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry542 k⟩
private def p34 : Price := ⟨(10871731666,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry447 k⟩
private def p35 : Price := ⟨(138768334642,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet107 k⟩
private def p36 : Price := ⟨(1627863346,2415919104),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def p37 : Price := ⟨(70029874,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet49 k⟩
private def p38 : Price := ⟨(55751129468722,89060441849856),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def p39 : Price := ⟨(895361842,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet254 k⟩
private def p40 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def p41 : Price := ⟨(15731157394,14495514624),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry499 k⟩
private def p42 : Price := ⟨(149603986,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def p43 : Price := ⟨(1055573650,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def p44 : Price := ⟨(4362825106,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry76 k⟩
private def p45 : Price := ⟨(2263533202,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry223 k⟩
private def p46 : Price := ⟨(16391605042,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def p47 : Price := ⟨(3620644498,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry274 k⟩
private def p48 : Price := ⟨(7244523154,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry275 k⟩
private def p49 : Price := ⟨(4828604050,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry40 k⟩
private def p50 : Price := ⟨(8452482706,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry467 k⟩
private def p51 : Price := ⟨(40171262770,231928233984),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet379 k⟩
private def p52 : Price := ⟨(136959634,1358954496),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry121 k⟩
private def p53 : Price := ⟨(3554025490,4076863488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1380 k⟩
private def p54 : Price := ⟨(2238023314,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry885 k⟩
private def p55 : Price := ⟨(4049962642,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1715 k⟩
private def p56 : Price := ⟨(631542322,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet66 k⟩
private def p57 : Price := ⟨(5042746162,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def p58 : Price := ⟨(5861901970,16307453952),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2715 k⟩
private def p59 : Price := ⟨(33579243154,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2072 k⟩
private def p60 : Price := ⟨(4679452306,8153726976),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry329 k⟩
private def p61 : Price := ⟨(305127700786,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1265 k⟩
private def p62 : Price := ⟨(508920850,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 k⟩
private def p63 : Price := ⟨(2600556850,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 k⟩
private def p64 : Price := ⟨(139036602898,154618822656),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2073 k⟩
private def p65 : Price := ⟨(421141906,1146617856),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry341 k⟩
private def p66 : Price := ⟨(19517672242,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet25 k⟩
private def p67 : Price := ⟨(11485200178,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k⟩
private def p68 : Price := ⟨(975999538,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 k⟩
private def p69 : Price := ⟨(33142546738,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k⟩
private def p70 : Price := ⟨(751134922555186,1899956092796928),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet126 k⟩
private def p71 : Price := ⟨(14026825522,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 k⟩
private def p72 : Price := ⟨(143387140402,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 k⟩
private def p73 : Price := ⟨(127701418546,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 k⟩
private def p74 : Price := ⟨(101322818866,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet205 k⟩
private def p75 : Price := ⟨(18347083570,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def p76 : Price := ⟨(63657547570,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def p77 : Price := ⟨(1553603986,3439853568),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry35 k⟩
private def p78 : Price := ⟨(100590856498,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 k⟩
private def p79 : Price := ⟨(56287104274,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry418 k⟩
private def p80 : Price := ⟨(52760319634,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry582 k⟩
private def p81 : Price := ⟨(3836440594,4831838208),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry833 k⟩
private def p82 : Price := ⟨(456942477106,463856467968),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k⟩
private def p83 : Price := ⟨(1357563538,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry56 k⟩
private def p84 : Price := ⟨(5727938194,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1293 k⟩
private def p85 : Price := ⟨(2104059538,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1288 k⟩
private def p86 : Price := ⟨(24487570,21233664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def p87 : Price := ⟨(28679169682,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry3.carry447 k⟩
private def p88 : Price := ⟨(31129325362,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 k⟩
private def p89 : Price := ⟨(184553362,603979776),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def p90 : Price := ⟨(13654533394,19327352832),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry283 k⟩
private def p91 : Price := ⟨(158836114,226492416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry285 k⟩
private def p92 : Price := ⟨(1011609298,2415919104),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k⟩
private def p93 : Price := ⟨(3662226226,19327352832),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet55 k⟩
private def p94 : Price := ⟨(166473115282,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1747 k⟩
private def p95 : Price := ⟨(108491056786,173946175488),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1920 k⟩
private def p96 : Price := ⟨(27559161874,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1528 k⟩
private def p97 : Price := ⟨(145252638056242,237494511599616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet34 k⟩
private def p98 : Price := ⟨(6259232818,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet67 k⟩
private def p99 : Price := ⟨(264754049842,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet56 k⟩
private def p100 : Price := ⟨(76687321906,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def p101 : Price := ⟨(797778226,3057647616),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 k⟩
private def p102 : Price := ⟨(268571787058,309237645312),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet117 k⟩
private def p103 : Price := ⟨(69384183346,154618822656),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k⟩
private def p104 : Price := ⟨(4147832438578,4947802324992),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet41 k⟩
private def p105 : Price := ⟨(217778194,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry239 k⟩
private def p106 : Price := ⟨(2029717522,2717908992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry407 k⟩
private def p107 : Price := ⟨(172013266,301989888),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 k⟩
private def p108 : Price := ⟨(57517714,63700992),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry296 k⟩
private def p109 : Price := ⟨(932935762,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry59 k⟩
private def p110 : Price := ⟨(43291910962,77309411328),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet507 k⟩
private def p111 : Price := ⟨(825412402,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k⟩
private def p112 : Price := ⟨(1205039890,1207959552),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry87 k⟩
private def p113 : Price := ⟨(4389258898,10871635968),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1332 k⟩
private def p114 : Price := ⟨(18884773522,32614907904),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry438 k⟩
private def p115 : Price := ⟨(4067509906,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry589 k⟩
private def p116 : Price := ⟨(5704726834,9663676416),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet331 k⟩
private def p117 : Price := ⟨(2255570578,5435817984),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry588 k⟩
private def p118 : Price := ⟨(454445362,603979776),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k⟩
private def p119 : Price := ⟨(36548652551986,79164837199872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet132 k⟩
private def p120 : Price := ⟨(79824317842,77309411328),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry80 k⟩
private def p121 : Price := ⟨(887075278642,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet648 k⟩
private def p122 : Price := ⟨(268599988018,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet1189 k⟩
private def p123 : Price := ⟨(1505550569266,1855425871872),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet647 k⟩
private def p124 : Price := ⟨(29529477010,38654705664),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry365 k⟩
private def p125 : Price := ⟨(57172114,7247757312),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry925 k⟩
private def p126 : Price := ⟨(27844853554,38654705664),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet178 k⟩
private def p127 : Price := ⟨(41780242,150994944),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry158 k⟩
private def prices : Array Price := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127]
private def entries : Array Entry := #[
  ⟨2144,177147,0,14289978085534697567,1180591620717411303424,false,101⟩,
  ⟨61193,177147,1,407820518324671798708,1180591620717411303424,false,101⟩,
  ⟨120242,177147,2,6564667871754722507569784,9671406556917033397649408,false,112⟩,
  ⟨21827,531441,3,3254037788052240484091041913,79228162514264337593543950336,false,122⟩,
  ⟨198974,531441,4,3621023595313356894767989,9671406556917033397649408,false,118⟩,
  ⟨376121,531441,5,53475201413690375213420,75557863725914323419136,false,108⟩,
  ⟨80876,177147,6,282589850538371098829074425,618970019642690137449562112,false,121⟩,
  ⟨139925,177147,7,244456595209633905656130915,309485009821345068724781056,true,113⟩,
  ⟨41510,177147,8,276643671578292764994,1180591620717411303424,false,101⟩,
  ⟨100559,177147,9,670174211817429866135,1180591620717411303424,false,101⟩,
  ⟨159608,1594323,10,1982889376164385358719990238,19807040628566084398385987584,false,121⟩,
  ⟨691049,1594323,11,67072158221508438735796589,154742504910672534362390528,true,117⟩,
  ⟨1222490,1594323,10,14831624148966577107074196,19342813113834066795298816,false,111⟩,
  ⟨336755,531441,12,23939161309589101554149,37778931862957161709568,false,124⟩,
  ⟨513902,4782969,13,1039136386765980125601269,9671406556917033397649408,false,109⟩,
  ⟨2108225,4782969,14,68207017158479860130417826,154742504910672534362390528,false,116⟩,
  ⟨3702548,4782969,15,119787852128704038251214669,154742504910672534362390528,false,116⟩,
  ⟨1045343,1594323,16,12682422691873903018707644,19342813113834066795298816,false,110⟩,
  ⟨1576784,4782969,17,99635557620582944186496,302231454903657293676544,false,103⟩,
  ⟨3171107,4782969,10,820753923775701164354262730,1237940039285380274899124224,false,117⟩,
  ⟨4765430,4782969,10,5052008872089577837857332586394,5070602400912917605986812821504,false,129⟩,
  ⟨8705,177147,18,116031187335322084277,2361183241434822606848,true,99⟩,
  ⟨67754,177147,19,903092267813596286559,2361183241434822606848,true,99⟩,
  ⟨126803,177147,20,1690153348291870488842,2361183241434822606848,true,99⟩,
  ⟨28388,59049,10,9522367315180439355692492638,19807040628566084398385987584,false,121⟩,
  ⟨48071,177147,2,5125908594566705753053,18889465931478580854784,false,103⟩,
  ⟨107120,531441,14,3898844924038109652076930,19342813113834066795298816,false,113⟩,
  ⟨284267,531441,21,10346449295316131917176536,19342813113834066795298816,false,113⟩,
  ⟨461414,531441,22,8397026833297077091137696,9671406556917033397649408,true,116⟩,
  ⟨166169,177147,23,36288278286784702442656235,38685626227668133590597632,false,112⟩,
  ⟨15266,59049,24,4883578043989794562071,18889465931478580854784,false,96⟩,
  ⟨34949,531441,25,310557407994888560564,4722366482869645213696,false,106⟩,
  ⟨212096,531441,26,471169892237859241282,1180591620717411303424,false,101⟩,
  ⟨389243,531441,27,864700432476996342423,1180591620717411303424,false,101⟩,
  ⟨93998,531441,28,208816198745101173854,1180591620717411303424,false,101⟩,
  ⟨271145,531441,29,602346738984238274996,1180591620717411303424,false,101⟩,
  ⟨448292,1594323,30,169963055654122730860824,604462909807314587353088,true,109⟩,
  ⟨979733,4782969,6,16228928378483984592412607772,79228162514264337593543950336,false,128⟩,
  ⟨2574056,4782969,10,42638315883238763790260591218,79228162514264337593543950336,false,123⟩,
  ⟨4168379,4782969,31,67429397839837444324324819,77371252455336267181195264,true,121⟩,
  ⟨1511174,1594323,32,35808645553687445151846,37778931862957161709568,false,106⟩,
  ⟨153047,1594323,33,29012739881939644379197,302231454903657293676544,true,107⟩,
  ⟨684488,1594323,34,129756558183158742271378,302231454903657293676544,true,107⟩,
  ⟨1215929,1594323,7,1888259084160023266619907555,2475880078570760549798248448,true,116⟩,
  ⟨330194,1594323,15,2003008404768405664317676,9671406556917033397649408,false,112⟩,
  ⟨861635,1594323,35,2552153608597371482845,4722366482869645213696,false,107⟩,
  ⟨1393076,1594323,14,8450612776046427929417281,9671406556917033397649408,false,112⟩,
  ⟨507341,4782969,36,8206957688839313889335850,77371252455336267181195264,false,114⟩,
  ⟨2101664,4782969,18,4249671896743925368716781,9671406556917033397649408,true,111⟩,
  ⟨3695987,4782969,37,3736737041191468250633289,4835703278458516698824704,false,109⟩,
  ⟨1038782,1594323,37,6301411318953753841050746,9671406556917033397649408,true,110⟩,
  ⟨1570223,1594323,38,1190651688074095621700068,1208925819614629174706176,false,120⟩,
  ⟨54632,177147,39,728189805485090908274,2361183241434822606848,true,98⟩,
  ⟨113681,177147,13,1551616907226485873210785,2417851639229258349412352,false,107⟩,
  ⟨172730,177147,23,589391863409059664087052,604462909807314587353088,false,106⟩,
  ⟨4331,19683,40,519573299032382623638,2361183241434822606848,true,96⟩,
  ⟨10892,59049,41,108886198292554735492,590295810358705651712,true,98⟩,
  ⟨30575,531441,42,4347043106305753401801,75557863725914323419136,false,101⟩,
  ⟨207722,531441,43,29532997681610527874846,75557863725914323419136,false,101⟩,
  ⟨384869,531441,44,3419934516057206396742,4722366482869645213696,true,101⟩,
  ⟨89624,531441,45,12742361298074011559482,75557863725914323419136,false,101⟩,
  ⟨266771,531441,10,303426526987030288260207,604462909807314587353088,false,106⟩,
  ⟨443918,531441,46,4039313308715747872356698,4835703278458516698824704,false,114⟩,
  ⟨148673,531441,10,338202871837476315474556,1208925819614629174706176,false,107⟩,
  ⟨325820,1594323,47,15079307963915053447,73786976294838206464,true,93⟩,
  ⟨857261,1594323,48,39674966728861122268,73786976294838206464,true,93⟩,
  ⟨1388702,1594323,31,526504964045268509409284,604462909807314587353088,true,114⟩,
  ⟨502967,1594323,49,23277860885563743054,73786976294838206464,true,93⟩,
  ⟨1034408,1594323,50,47873519650509811875,73786976294838206464,true,93⟩,
  ⟨1565849,1594323,51,151978882452330131115708998,154742504910672534362390528,true,120⟩,
  ⟨50258,59049,52,32154671266028277544626,37778931862957161709568,true,99⟩,
  ⟨17453,59049,53,340770745440906742,1152921504606846976,false,84⟩,
  ⟨37136,59049,6,190074824594080155095561,302231454903657293676544,false,110⟩,
  ⟨56819,59049,10,290818642895299252987743,302231454903657293676544,false,105⟩,
  ⟨6518,19683,10,25021663760804502114126,75557863725914323419136,false,103⟩,
  ⟨13079,1594323,54,619847139951966377619,75557863725914323419136,false,102⟩,
  ⟨544520,1594323,55,25805801715256740850664,75557863725914323419136,false,102⟩,
  ⟨1075961,4782969,56,2175648268397291320478292,9671406556917033397649408,false,110⟩,
  ⟨2670284,4782969,57,674931306754537806628503,1208925819614629174706176,false,111⟩,
  ⟨4264607,4782969,58,67369161247463387387327,75557863725914323419136,false,102⟩,
  ⟨190226,531441,59,3380686999395084200737,9444732965739290427392,true,105⟩,
  ⟨367373,4782969,10,11885556752034804185076372,154742504910672534362390528,false,114⟩,
  ⟨1961696,4782969,6,63466391722258982305873214,154742504910672534362390528,false,119⟩,
  ⟨3556019,4782969,60,7190451668280197526666873,9671406556917033397649408,false,108⟩,
  ⟨898814,1594323,43,5452344076645536917251607,9671406556917033397649408,false,108⟩,
  ⟨1430255,1594323,61,69409170098276384398411394,77371252455336267181195264,false,121⟩,
  ⟨72128,177147,62,984466522715919099891838,2417851639229258349412352,false,107⟩,
  ⟨131177,4782969,31,271612900560694519736592871,9903520314283042199192993792,true,128⟩,
  ⟨1725500,4782969,36,14291145354620167677870058928,39614081257132168796771975168,false,123⟩,
  ⟨3319823,4782969,63,53702810755854604056238964,77371252455336267181195264,true,118⟩,
  ⟨662618,1594323,10,514501517472053869867596706,1237940039285380274899124224,true,117⟩,
  ⟨1194059,4782969,10,2414448430296477330296726,9671406556917033397649408,false,110⟩,
  ⟨2788382,4782969,10,180424019709935630811091290,309485009821345068724781056,false,115⟩,
  ⟨4382705,4782969,16,70896422412595996763171222,77371252455336267181195264,false,112⟩,
  ⟨308324,531441,64,342469784208571796259,590295810358705651712,false,103⟩,
  ⟨485471,1594323,31,368117797088010476769640,1208925819614629174706176,true,115⟩,
  ⟨1016912,1594323,65,3084372281171547473353562,4835703278458516698824704,true,101⟩,
  ⟨1548353,1594323,15,1202245983741709578144886717,1237940039285380274899124224,false,119⟩,
  ⟨32762,177147,66,27947884902671911112509,151115727451828646838272,false,110⟩,
  ⟨91811,177147,10,2506233409705006721875312,4835703278458516698824704,false,109⟩,
  ⟨150860,531441,37,85794468802594006003127,302231454903657293676544,false,105⟩,
  ⟨328007,4782969,67,169791294217159660790038625,2475880078570760549798248448,false,122⟩,
  ⟨1922330,4782969,68,3887049428674791057510904,9671406556917033397649408,false,110⟩,
  ⟨3516653,4782969,37,227547251658041670081942639,309485009821345068724781056,false,115⟩,
  ⟨859448,4782969,68,108615498223882310571522,604462909807314587353088,false,106⟩,
  ⟨2453771,4782969,40,79386402515538049627106142,154742504910672534362390528,true,112⟩,
  ⟨4048094,4782969,69,2046363085715034808560986,2417851639229258349412352,false,113⟩,
  ⟨1390889,1594323,70,64371842196543594665,73786976294838206464,false,112⟩,
  ⟨505154,1594323,71,766085614413419204766642,2417851639229258349412352,true,115⟩,
  ⟨1036595,4782969,10,536588342894309371871265058,2475880078570760549798248448,false,118⟩,
  ⟨2630918,129140163,72,49257874074721362189091,2417851639229258349412352,false,115⟩,
  ⟨45677639,129140163,73,7005867380608812198515037208,19807040628566084398385987584,true,129⟩,
  ⟨88724360,129140163,2,54432857027190027991908131183,79228162514264337593543950336,false,125⟩,
  ⟨16979825,43046721,7,30519173396285339830551188,77371252455336267181195264,true,111⟩,
  ⟨31328732,43046721,31,461288168500407737474659670063,633825300114114700748351602688,true,134⟩,
  ⟨7413887,14348907,74,2498542826164490085678551,4835703278458516698824704,false,117⟩,
  ⟨12196856,43046721,15,10704281039020822010295,37778931862957161709568,false,104⟩,
  ⟨26545763,43046721,21,23297258326673209246818,37778931862957161709568,false,104⟩,
  ⟨40894670,43046721,14,35890235614325596483340,37778931862957161709568,false,104⟩,
  ⟨4225241,4782969,36,533978286606807390560728,604462909807314587353088,false,107⟩,
  ⟨1568036,1594323,75,304382298525814370693310919,309485009821345068724781056,false,120⟩,
  ⟨52445,1594323,16,651551940225101222202965448,19807040628566084398385987584,false,120⟩,
  ⟨583886,1594323,7,7253898816413796021664953315,19807040628566084398385987584,true,119⟩,
  ⟨1115327,1594323,76,1691436241772764992813325,2417851639229258349412352,false,115⟩,
  ⟨229592,4782969,76,3626930532185871745669,75557863725914323419136,false,110⟩,
  ⟨1823915,4782969,77,1844024646879401357997742,4835703278458516698824704,true,101⟩,
  ⟨3418238,4782969,78,215995358731181682767040,302231454903657293676544,false,113⟩,
  ⟨761033,4782969,31,50424965911875702870145426783,316912650057057350374175801344,true,133⟩,
  ⟨2355356,4782969,10,609619202855057889302871188,1237940039285380274899124224,false,117⟩,
  ⟨3949679,4782969,11,1022265882616851314269255053,1237940039285380274899124224,true,120⟩,
  ⟨1292474,1594323,79,15313175186791791045774,18889465931478580854784,false,107⟩,
  ⟨406739,4782969,6,6899188427913759068402512397945,81129638414606681695789005144064,false,138⟩,
  ⟨2001062,4782969,10,33942401232782652966998847445967,81129638414606681695789005144064,false,133⟩,
  ⟨3595385,4782969,10,116320827555945485812368242,154742504910672534362390528,false,114⟩,
  ⟨938180,1594323,80,347359877840864436466,590295810358705651712,true,102⟩,
  ⟨1469621,1594323,81,4353001183683463896298,4722366482869645213696,false,101⟩,
  ⟨111494,177147,7,47555215218408988186979,75557863725914323419136,true,101⟩,
  ⟨170543,177147,7,37243478934381446481934787,38685626227668133590597632,false,110⟩,
  ⟨19640,531441,82,714842765382296187829657,19342813113834066795298816,false,118⟩,
  ⟨196787,4782969,31,25466478708125576721527647,618970019642690137449562112,true,124⟩,
  ⟨1791110,4782969,31,7243431830906946537647226,19342813113834066795298816,true,119⟩,
  ⟨3385433,4782969,10,1752452633879676006751592786,2475880078570760549798248448,false,118⟩,
  ⟨728228,4782969,78,1472514458360799180457147,9671406556917033397649408,false,118⟩,
  ⟨2322551,4782969,10,601128530431975720064888330,1237940039285380274899124224,false,117⟩,
  ⟨3916874,4782969,23,247503713426213170173648,302231454903657293676544,false,105⟩,
  ⟨1259669,4782969,3,636778796726784056160102,2417851639229258349412352,false,107⟩,
  ⟨2853992,4782969,69,2885458686273073678595103,4835703278458516698824704,true,114⟩,
  ⟨4448315,4782969,40,35978878232740633958960077,38685626227668133590597632,true,110⟩,
  ⟨373934,531441,7,3484173186032215223815534179,4951760157141521099596496896,true,117⟩,
  ⟨78689,531441,11,11187672744042852641392,75557863725914323419136,true,106⟩,
  ⟨255836,531441,45,4546703414918453389304,9444732965739290427392,true,98⟩,
  ⟨432983,531441,83,7694947736831550198435,9444732965739290427392,true,98⟩,
  ⟨137738,177147,10,3671810800464583274826,4722366482869645213696,false,99⟩,
  ⟨39323,177147,10,134179054788736332870538,604462909807314587353088,false,106⟩,
  ⟨98372,531441,84,3496528035324734673488,18889465931478580854784,false,101⟩,
  ⟨275519,531441,36,20056098158901101141503728,38685626227668133590597632,false,113⟩,
  ⟨452666,531441,85,16089505322977121910011,18889465931478580854784,false,101⟩,
  ⟨157421,531441,13,2864823082632601197009397,9671406556917033397649408,false,109⟩,
  ⟨334568,531441,86,5945923113546496415584,9444732965739290427392,false,91⟩,
  ⟨511715,1594323,87,6062778290306395483143,18889465931478580854784,false,101⟩,
  ⟨1043156,1594323,10,3163972335137942809959730,4835703278458516698824704,false,109⟩,
  ⟨1574597,1594323,6,4890494390228427137264267764,4951760157141521099596496896,false,124⟩,
  ⟨59006,531441,88,1073821868388706123370614,9671406556917033397649408,false,114⟩,
  ⟨236153,531441,89,1074406013506929313980104,2417851639229258349412352,false,107⟩,
  ⟨413300,531441,31,58761142497396315534921,75557863725914323419136,true,111⟩,
  ⟨118055,177147,10,201414618462660296958143,302231454903657293676544,true,105⟩,
  ⟨177104,1594323,82,524580619381735060503,4722366482869645213696,false,106⟩,
  ⟨708545,1594323,90,8394811121353133860277,18889465931478580854784,false,105⟩,
  ⟨1239986,1594323,76,1880486369942953917252941,2417851639229258349412352,false,115⟩,
  ⟨354251,4782969,15,44769621605002717668659,604462909807314587353088,false,108⟩,
  ⟨1948574,4782969,21,246257258207440913453022,604462909807314587353088,false,108⟩,
  ⟨3542897,4782969,14,447744894809879109237384,604462909807314587353088,false,108⟩,
  ⟨885692,1594323,31,343855617451465061161308122,618970019642690137449562112,true,124⟩,
  ⟨1417133,1594323,91,4298273104159076356597620,4835703278458516698824704,false,105⟩,
  ⟨531398,531441,92,2417656924189850619209182,2417851639229258349412352,true,109⟩,
  ⟨302,59049,31,12374117432576514143247,2417851639229258349412352,true,116⟩,
  ⟨19985,1594323,6,242466567064393865860964,19342813113834066795298816,false,116⟩,
  ⟨551426,1594323,10,6690070938342416130960570,19342813113834066795298816,false,111⟩,
  ⟨1082867,4782969,40,140135203302618009557975206,618970019642690137449562112,true,114⟩,
  ⟨2677190,4782969,93,43307317897939340255145322,77371252455336267181195264,false,117⟩,
  ⟨4271513,4782969,31,276390941532205717262174996,309485009821345068724781056,true,123⟩,
  ⟨197132,531441,63,896875509058900482835306,2417851639229258349412352,true,113⟩,
  ⟨374279,1594323,31,290615646799983490726018255,1237940039285380274899124224,true,125⟩,
  ⟨905720,1594323,78,171694903945746317307712,302231454903657293676544,false,113⟩,
  ⟨1437161,4782969,31,92992417193630861721563977,309485009821345068724781056,true,123⟩,
  ⟨3031484,4782969,10,196154087134079217963157652,309485009821345068724781056,false,115⟩,
  ⟨4625807,4782969,37,37414469634315946775593907,38685626227668133590597632,false,112⟩,
  ⟨79034,177147,94,16460043859210142245,36893488147419103232,false,96⟩,
  ⟨138083,177147,95,28757873241683176656,36893488147419103232,false,96⟩,
  ⟨39668,531441,96,176245140001310989628,2361183241434822606848,false,103⟩,
  ⟨216815,1594323,10,168349963907600253698942716,1237940039285380274899124224,false,117⟩,
  ⟨748256,14348907,97,492516957320653007223,9444732965739290427392,false,116⟩,
  ⟨5531225,14348907,16,238600931195863027964593880,618970019642690137449562112,false,115⟩,
  ⟨10314194,43046721,82,289664238982265456020690,1208925819614629174706176,false,114⟩,
  ⟨24663101,43046721,98,709262860479633251931562269,1237940039285380274899124224,false,122⟩,
  ⟨39012008,43046721,31,35059673132544583653060532,38685626227668133590597632,true,120⟩,
  ⟨2342579,4782969,6,2425248910606365271419257992,4951760157141521099596496896,false,124⟩,
  ⟨3936902,4782969,31,127369863426673092852648339,154742504910672534362390528,true,122⟩,
  ⟨1279697,1594323,76,31051353857224596988490429,38685626227668133590597632,false,119⟩,
  ⟨393962,531441,23,112023507261303001228418,151115727451828646838272,false,104⟩,
  ⟨98717,4782969,99,3193779239096367747026624,154742504910672534362390528,false,122⟩,
  ⟨1693040,4782969,16,219098456837282183471293264,618970019642690137449562112,false,115⟩,
  ⟨3287363,4782969,10,1661803893430386312322190,2417851639229258349412352,false,108⟩,
  ⟨630158,4782969,31,159276491373732503546553,1208925819614629174706176,true,115⟩,
  ⟨2224481,4782969,100,281125882289304447557634,604462909807314587353088,false,112⟩,
  ⟨3818804,129140163,10,146428516546709471639173429,4951760157141521099596496896,false,119⟩,
  ⟨46865525,129140163,78,115008975078008522976299034856,316912650057057350374175801344,false,133⟩,
  ⟨89912246,129140163,98,430950244330132108921271239,618970019642690137449562112,false,121⟩,
  ⟨18167711,43046721,23,522468067171825528695754811,1237940039285380274899124224,false,117⟩,
  ⟨32516618,43046721,10,7480917975468951629297036428,9903520314283042199192993792,false,120⟩,
  ⟨8601773,43046721,14,126653583699949181637037198370,633825300114114700748351602688,false,128⟩,
  ⟨22950680,43046721,22,2517764894202257806210,4722366482869645213696,true,105⟩,
  ⟨37299587,43046721,101,68650472972003206100325620496,79228162514264337593543950336,true,118⟩,
  ⟨13384742,14348907,102,1127692892337581212032118,1208925819614629174706176,false,115⟩,
  ⟨1161599,1594323,31,225486015315474918965347059,309485009821345068724781056,true,123⟩,
  ⟨275864,1594323,22,52294822996153312398460,302231454903657293676544,true,111⟩,
  ⟨807305,4782969,22,26118594781418224689602999,154742504910672534362390528,true,120⟩,
  ⟨2401628,4782969,103,77699429751642402810399170,154742504910672534362390528,false,121⟩,
  ⟨3995951,4782969,75,2020004136279165327049943,2417851639229258349412352,false,113⟩,
  ⟨1338746,1594323,6,63445614899647877045705,75557863725914323419136,false,108⟩,
  ⟨453011,531441,104,16883927435816405243498650174,19807040628566084398385987584,false,133⟩,
  ⟨157766,177147,46,2153326162903532926414284,2417851639229258349412352,false,113⟩,
  ⟨6863,177147,105,23418691630763397932429,604462909807314587353088,false,104⟩,
  ⟨65912,177147,106,224906328233201593716791,604462909807314587353088,false,104⟩,
  ⟨124961,531441,107,4548202291580157754678824,19342813113834066795298816,false,109⟩,
  ⟨302108,531441,108,10995806662858180019778429,19342813113834066795298816,false,102⟩,
  ⟨479255,1594323,109,363404396544504214268295,1208925819614629174706176,false,106⟩,
  ⟨1010696,1594323,21,23949364679668143932406,37778931862957161709568,false,104⟩,
  ⟨1542137,1594323,110,36542341967320531168929,37778931862957161709568,false,108⟩,
  ⟨26546,59049,111,66343679564142673237,147573952589676412928,false,94⟩,
  ⟨46229,59049,112,236615674048583292682990,302231454903657293676544,false,105⟩,
  ⟨13424,19683,16,6754400031200195005254944702,9903520314283042199192993792,false,119⟩,
  ⟨2489,59049,103,50962089072385633912593,1208925819614629174706176,false,114⟩,
  ⟨22172,59049,113,27706137834305543547,73786976294838206464,false,93⟩,
  ⟨41855,177147,89,557885830392017198600,2361183241434822606848,false,97⟩,
  ⟨100904,177147,114,42029590964696606277,73786976294838206464,false,93⟩,
  ⟨159953,531441,115,1421338660899043735443,4722366482869645213696,false,98⟩,
  ⟨337100,531441,116,50255493227808790140834913232,79228162514264337593543950336,true,126⟩,
  ⟨514247,531441,117,4569582982812140544574,4722366482869645213696,false,98⟩,
  ⟨9050,19683,76,2223446161688133173226373,4835703278458516698824704,false,116⟩,
  ⟨15611,19683,118,119854601703363710609419,151115727451828646838272,false,103⟩,
  ⟨4676,19683,6,35901419785681129032601,151115727451828646838272,false,109⟩,
  ⟨11237,19683,119,1316426527958536956,2305843009213693952,false,104⟩,
  ⟨17798,177147,120,59307829030772667935,590295810358705651712,false,102⟩,
  ⟨76847,531441,40,89504035338222731178982742,618970019642690137449562112,true,114⟩,
  ⟨253994,1594323,121,1504655839127194435944,9444732965739290427392,true,109⟩,
  ⟨785435,1594323,122,4652900161040291245075,9444732965739290427392,true,109⟩,
  ⟨1316876,1594323,123,7801144482953388054205,9444732965739290427392,true,109⟩,
  ⟨431141,1594323,124,10216282452392906822618,37778931862957161709568,false,107⟩,
  ⟨962582,4782969,11,950385822501887252464,4722366482869645213696,true,102⟩,
  ⟨2556905,4782969,10,10340384700245752451193082,19342813113834066795298816,false,111⟩,
  ⟨4151228,4782969,57,4297725202310086327370919412,4951760157141521099596496896,false,123⟩,
  ⟨1494023,1594323,125,2212639814231105080979,2361183241434822606848,true,99⟩,
  ⟨135896,177147,104,57963311266548450441902,75557863725914323419136,false,115⟩,
  ⟨37481,59049,126,93672189302971638594,147573952589676412928,false,99⟩,
  ⟨57164,59049,127,1142908054662910209899,1180591620717411303424,false,94⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover2144_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.split (.leaf 0) (.leaf 1) (.leaf 2)) (.split (.split (.leaf 3) (.leaf 4) (.leaf 5)) (.leaf 6) (.leaf 7)) (.split (.leaf 8) (.leaf 9) (.split (.split (.leaf 10) (.leaf 11) (.leaf 12)) (.leaf 13) (.split (.split (.leaf 14) (.leaf 15) (.leaf 16)) (.leaf 17) (.split (.leaf 18) (.leaf 19) (.leaf 20)))))) (.split (.split (.leaf 21) (.leaf 22) (.leaf 23)) (.leaf 24) (.split (.leaf 25) (.split (.leaf 26) (.leaf 27) (.leaf 28)) (.leaf 29))) (.split (.leaf 30) (.split (.split (.leaf 31) (.leaf 32) (.leaf 33)) (.split (.leaf 34) (.leaf 35) (.split (.leaf 36) (.split (.leaf 37) (.leaf 38) (.leaf 39)) (.leaf 40))) (.split (.split (.leaf 41) (.leaf 42) (.leaf 43)) (.split (.leaf 44) (.leaf 45) (.leaf 46)) (.split (.split (.leaf 47) (.leaf 48) (.leaf 49)) (.leaf 50) (.leaf 51)))) (.split (.leaf 52) (.leaf 53) (.leaf 54)))) (.split (.leaf 55) (.split (.leaf 56) (.split (.split (.leaf 57) (.leaf 58) (.leaf 59)) (.split (.leaf 60) (.leaf 61) (.leaf 62)) (.split (.leaf 63) (.split (.leaf 64) (.leaf 65) (.leaf 66)) (.split (.leaf 67) (.leaf 68) (.leaf 69)))) (.leaf 70)) (.split (.leaf 71) (.leaf 72) (.leaf 73))) (.split (.leaf 74) (.split (.split (.split (.split (.leaf 75) (.leaf 76) (.split (.leaf 77) (.leaf 78) (.leaf 79))) (.leaf 80) (.split (.split (.leaf 81) (.leaf 82) (.leaf 83)) (.leaf 84) (.leaf 85))) (.leaf 86) (.split (.split (.split (.leaf 87) (.leaf 88) (.leaf 89)) (.leaf 90) (.split (.leaf 91) (.leaf 92) (.leaf 93))) (.leaf 94) (.split (.leaf 95) (.leaf 96) (.leaf 97)))) (.split (.leaf 98) (.leaf 99) (.split (.leaf 100) (.split (.split (.leaf 101) (.leaf 102) (.leaf 103)) (.split (.leaf 104) (.leaf 105) (.leaf 106)) (.leaf 107)) (.split (.leaf 108) (.split (.leaf 109) (.split (.split (.split (.leaf 110) (.leaf 111) (.leaf 112)) (.leaf 113) (.leaf 114)) (.leaf 115) (.split (.leaf 116) (.leaf 117) (.leaf 118))) (.leaf 119)) (.leaf 120)))) (.split (.split (.split (.leaf 121) (.leaf 122) (.leaf 123)) (.split (.split (.leaf 124) (.leaf 125) (.leaf 126)) (.split (.leaf 127) (.leaf 128) (.leaf 129)) (.leaf 130)) (.split (.split (.leaf 131) (.leaf 132) (.leaf 133)) (.leaf 134) (.leaf 135))) (.leaf 136) (.leaf 137))) (.split (.split (.split (.leaf 138) (.split (.split (.leaf 139) (.leaf 140) (.leaf 141)) (.split (.leaf 142) (.leaf 143) (.leaf 144)) (.split (.leaf 145) (.leaf 146) (.leaf 147))) (.leaf 148)) (.split (.leaf 149) (.leaf 150) (.leaf 151)) (.leaf 152)) (.split (.leaf 153) (.split (.leaf 154) (.leaf 155) (.leaf 156)) (.split (.leaf 157) (.leaf 158) (.split (.leaf 159) (.leaf 160) (.leaf 161)))) (.split (.split (.leaf 162) (.leaf 163) (.leaf 164)) (.leaf 165) (.split (.split (.leaf 166) (.leaf 167) (.leaf 168)) (.split (.split (.leaf 169) (.leaf 170) (.leaf 171)) (.leaf 172) (.leaf 173)) (.leaf 174))))))
theorem sector2144_2187 : Span 2144 2187 := section_paid cover2144_2187 paths (by decide +kernel)
private def cover302_2187 : Row314OriginalTernaryCover.Cover := (.split (.split (.split (.leaf 175) (.split (.split (.split (.leaf 176) (.leaf 177) (.split (.leaf 178) (.leaf 179) (.leaf 180))) (.leaf 181) (.split (.leaf 182) (.leaf 183) (.split (.leaf 184) (.leaf 185) (.leaf 186)))) (.leaf 187) (.leaf 188)) (.split (.split (.leaf 189) (.split (.leaf 190) (.split (.split (.leaf 191) (.leaf 192) (.split (.leaf 193) (.leaf 194) (.leaf 195))) (.leaf 196) (.leaf 197)) (.leaf 198)) (.leaf 199)) (.split (.split (.split (.leaf 200) (.leaf 201) (.leaf 202)) (.split (.leaf 203) (.leaf 204) (.split (.split (.split (.leaf 205) (.leaf 206) (.leaf 207)) (.leaf 208) (.leaf 209)) (.split (.leaf 210) (.leaf 211) (.leaf 212)) (.leaf 213))) (.leaf 214)) (.split (.leaf 215) (.split (.leaf 216) (.leaf 217) (.leaf 218)) (.leaf 219)) (.leaf 220)) (.leaf 221))) (.split (.split (.leaf 222) (.leaf 223) (.split (.leaf 224) (.leaf 225) (.split (.leaf 226) (.leaf 227) (.leaf 228)))) (.leaf 229) (.leaf 230)) (.leaf 231)) (.split (.split (.leaf 232) (.leaf 233) (.split (.leaf 234) (.leaf 235) (.split (.leaf 236) (.leaf 237) (.leaf 238)))) (.leaf 239) (.leaf 240)) (.split (.leaf 241) (.leaf 242) (.split (.split (.leaf 243) (.split (.leaf 244) (.split (.leaf 245) (.leaf 246) (.leaf 247)) (.split (.leaf 248) (.split (.leaf 249) (.leaf 250) (.leaf 251)) (.leaf 252))) (.leaf 253)) (.leaf 254) (.leaf 255))))
theorem sector302_2187 : Span 302 2187 := section_paid cover302_2187 paths (by decide +kernel)
#print axioms sector2144_2187
end CollatzConjecture.Row314Shared32DirectPage0514
