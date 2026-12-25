import Collatz.Community.Ledger.NativeProfileFlow
namespace CollatzConjecture.Profile6561MiddleForms
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
def buyer : Form := ⟨62325636844264786,184884258895036416,32⟩
def sheet0 : List Form := [
⟨2151544591921375708210,6382393305518410039296,55⟩,
⟨929467263710034333045298,2757193907983953136975872,59⟩,
⟨2478579369893425718060338,7352517087957208365268992,62⟩,
⟨4957158739786853398647346,14705034175914416730537984,63⟩,
⟨26438179945529874119380786,78426848938210222562869248,67⟩,
⟨23500604396026554437504818,69712754611742420055883776,70⟩,
⟨580261836938927622474034,1721302583005985680392192,71⟩,
⟨1740785510816781846674482,5163907749017957041176576,71⟩,
⟨15667069597351031327330098,46475169741161613370589184,71⟩,
⟨15667069597351036848055090,46475169741161613370589184,71⟩,
⟨47001208792053109438059058,139425509223484840111767552,71⟩,
⟨386841224625951462603058,1147535055337323786928128,72⟩,
⟨3481571021633563380191794,10327815498035914082353152,72⟩,
⟨10444713064900688929001266,30983446494107742247059456,72⟩,
⟨2321047347755709250632754,6885210332023942721568768,73⟩,
⟨515788299501268879489330,1530046740449765049237504,74⟩,
⟨13926284086534254982459954,41311261992143656329412608,74⟩,
⟨114619622111393032666162,340010386766614455386112,75⟩,
⟨343858866334179148921906,1020031160299843366158336,75⟩,
⟨6189459594015224302965298,18360560885397180590850048,76⟩,
⟨55705136346137006086853170,165245047968574625317650432,76⟩,
⟨55705136346137038943305522,165245047968574625317650432,76⟩,
⟨916956976891144675930930,2720083094132915643088896,78⟩,
⟨8252612792020299047277106,24480747847196240787800064,78⟩,
⟨8252612792020302266879794,24480747847196240787800064,78⟩,
⟨5501741861346865957667890,16320498564797493858533376,79⟩,
⟨5501741861346866153901874,16320498564797493858533376,79⟩,
⟨3667827907564576460858674,10880332376531662572355584,80⟩,
⟨3667827907564576511756338,10880332376531662572355584,80⟩,
⟨11003483722693728214487602,32640997129594987717066752,80⟩,
⟨11003483722693732744335922,32640997129594987717066752,80⟩,
⟨33010451168081196272813362,97922991388784963151200256,80⟩,
⟨7335655815129155186233906,21760664753063325144711168,81⟩,
⟨22006967445387456358945330,65281994259189975434133504,81⟩,
⟨22006967445387458564458546,65281994259189975434133504,81⟩,
⟨22006967445387464604256306,65281994259189975434133504,81⟩,
⟨66020902336162377309503026,195845982777569926302400512,81⟩,
⟨14671311630258306376569394,43521329506126650289422336,82⟩,
⟨44013934890774927445365298,130563988518379950868267008,82⟩,
⟨44013934890774931117127986,130563988518379950868267008,82⟩,
⟨44013934890774944348603698,130563988518379950868267008,82⟩,
⟨29342623260516609361220146,87042659012253300578844672,83⟩,
⟨58685246521033222003852594,174085318024506601157689344,84⟩,
⟨58685246521033224179812402,174085318024506601157689344,84⟩,
⟨58685246521033237073793586,174085318024506601157689344,84⟩]
def forms : List Form := sheet0
def pool : Array Form := forms.toArray
theorem count : pool.size=45 :=by decide +kernel
#print axioms count
end CollatzConjecture.Profile6561MiddleForms

namespace CollatzConjecture.Profile6561MiddleStockBook
open NativeProfileFlow (admitFloor interior called from127)
open Profile6561MiddleForms (buyer)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a0 : NativeProfileFlow.Ready buyer.a buyer.s 2151544591921375708210 6382393305518410039296 := interior .b13824_11442Path 12 (by decide +kernel) 2151544591921375708210 6382393305518410039296 (by decide +kernel) (by decide +kernel)
private theorem a1 : NativeProfileFlow.Ready buyer.a buyer.s 929467263710034333045298 2757193907983953136975872 := interior .b41472_12772Path 0 (by decide +kernel) 929467263710034333045298 2757193907983953136975872 (by decide +kernel) (by decide +kernel)
private theorem a2 : NativeProfileFlow.Ready buyer.a buyer.s 2478579369893425718060338 7352517087957208365268992 := interior .b41472_28338Path 0 (by decide +kernel) 2478579369893425718060338 7352517087957208365268992 (by decide +kernel) (by decide +kernel)
private theorem a3 : NativeProfileFlow.Ready buyer.a buyer.s 4957158739786853398647346 14705034175914416730537984 := interior .b41472_12772Path 0 (by decide +kernel) 4957158739786853398647346 14705034175914416730537984 (by decide +kernel) (by decide +kernel)
private theorem a4 : NativeProfileFlow.Ready buyer.a buyer.s 26438179945529874119380786 78426848938210222562869248 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 1400745177032146141 4155203974946881536 26438179945529874119380786 78426848938210222562869248 (by decide +kernel) (by decide +kernel)
private theorem a5 : NativeProfileFlow.Ready buyer.a buyer.s 23500604396026554437504818 69712754611742420055883776 := called .of729_357 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 207517804004762388 615585774066204672 23500604396026554437504818 69712754611742420055883776 (by decide +kernel) (by decide +kernel)
private theorem a6 : NativeProfileFlow.Ready buyer.a buyer.s 580261836938927622474034 1721302583005985680392192 := interior .b41472_31204Path 0 (by decide +kernel) 580261836938927622474034 1721302583005985680392192 (by decide +kernel) (by decide +kernel)
private theorem a7 : NativeProfileFlow.Ready buyer.a buyer.s 1740785510816781846674482 5163907749017957041176576 := called .of729_220 .of243_212 0 29 (by decide +kernel) (by decide +kernel) 184460270226455459 547187354725515264 1740785510816781846674482 5163907749017957041176576 (by decide +kernel) (by decide +kernel)
private theorem a8 : NativeProfileFlow.Ready buyer.a buyer.s 15667069597351031327330098 46475169741161613370589184 := called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 138345202669841548 410390516044136448 15667069597351031327330098 46475169741161613370589184 (by decide +kernel) (by decide +kernel)
private theorem a9 : NativeProfileFlow.Ready buyer.a buyer.s 15667069597351036848055090 46475169741161613370589184 := called .of729_548 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 3320284864076198332 9849372385059274752 15667069597351036848055090 46475169741161613370589184 (by decide +kernel) (by decide +kernel)
private theorem a10 : NativeProfileFlow.Ready buyer.a buyer.s 47001208792053109438059058 139425509223484840111767552 := interior .b41472_12772Path 0 (by decide +kernel) 47001208792053109438059058 139425509223484840111767552 (by decide +kernel) (by decide +kernel)
private theorem a11 : NativeProfileFlow.Ready buyer.a buyer.s 386841224625951462603058 1147535055337323786928128 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 10247792790358634 30399297484750848 386841224625951462603058 1147535055337323786928128 (by decide +kernel) (by decide +kernel)
private theorem a12 : NativeProfileFlow.Ready buyer.a buyer.s 3481571021633563380191794 10327815498035914082353152 := interior .b41472_12772Path 0 (by decide +kernel) 3481571021633563380191794 10327815498035914082353152 (by decide +kernel) (by decide +kernel)
private theorem a13 : NativeProfileFlow.Ready buyer.a buyer.s 10444713064900688929001266 30983446494107742247059456 := called .of729_114 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 92230135113227710 273593677362757632 10444713064900688929001266 30983446494107742247059456 (by decide +kernel) (by decide +kernel)
private theorem a14 : NativeProfileFlow.Ready buyer.a buyer.s 2321047347755709250632754 6885210332023942721568768 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 245947026968607292 729583139634020352 2321047347755709250632754 6885210332023942721568768 (by decide +kernel) (by decide +kernel)
private theorem a15 : NativeProfileFlow.Ready buyer.a buyer.s 515788299501268879489330 1530046740449765049237504 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 13663723720478186 40532396646334464 515788299501268879489330 1530046740449765049237504 (by decide +kernel) (by decide +kernel)
private theorem a16 : NativeProfileFlow.Ready buyer.a buyer.s 13926284086534254982459954 41311261992143656329412608 := interior .b124416_75954Path 1 (by decide +kernel) 13926284086534254982459954 41311261992143656329412608 (by decide +kernel) (by decide +kernel)
private theorem a17 : NativeProfileFlow.Ready buyer.a buyer.s 114619622111393032666162 340010386766614455386112 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 12145532195980604 36028797018963968 114619622111393032666162 340010386766614455386112 (by decide +kernel) (by decide +kernel)
private theorem a18 : NativeProfileFlow.Ready buyer.a buyer.s 343858866334179148921906 1020031160299843366158336 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 36436596587941820 108086391056891904 343858866334179148921906 1020031160299843366158336 (by decide +kernel) (by decide +kernel)
private theorem a19 : NativeProfileFlow.Ready buyer.a buyer.s 6189459594015224302965298 18360560885397180590850048 := interior .b41472_12772Path 0 (by decide +kernel) 6189459594015224302965298 18360560885397180590850048 (by decide +kernel) (by decide +kernel)
private theorem a20 : NativeProfileFlow.Ready buyer.a buyer.s 55705136346137006086853170 165245047968574625317650432 := interior .b41472_12772Path 0 (by decide +kernel) 55705136346137006086853170 165245047968574625317650432 (by decide +kernel) (by decide +kernel)
private theorem a21 : NativeProfileFlow.Ready buyer.a buyer.s 55705136346137038943305522 165245047968574625317650432 := interior .b4608_2738Path 5 (by decide +kernel) 55705136346137038943305522 165245047968574625317650432 (by decide +kernel) (by decide +kernel)
private theorem a22 : NativeProfileFlow.Ready buyer.a buyer.s 916956976891144675930930 2720083094132915643088896 := interior .b4608_1202Path 21 (by decide +kernel) 916956976891144675930930 2720083094132915643088896 (by decide +kernel) (by decide +kernel)
private theorem a23 : NativeProfileFlow.Ready buyer.a buyer.s 8252612792020299047277106 24480747847196240787800064 := interior .b41472_2404Path 0 (by decide +kernel) 8252612792020299047277106 24480747847196240787800064 (by decide +kernel) (by decide +kernel)
private theorem a24 : NativeProfileFlow.Ready buyer.a buyer.s 8252612792020302266879794 24480747847196240787800064 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 437239159055301997 1297036692682702848 8252612792020302266879794 24480747847196240787800064 (by decide +kernel) (by decide +kernel)
private theorem a25 : NativeProfileFlow.Ready buyer.a buyer.s 5501741861346865957667890 16320498564797493858533376 := interior .b13824_11442Path 12 (by decide +kernel) 5501741861346865957667890 16320498564797493858533376 (by decide +kernel) (by decide +kernel)
private theorem a26 : NativeProfileFlow.Ready buyer.a buyer.s 5501741861346866153901874 16320498564797493858533376 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 291492772703534557 864691128455135232 5501741861346866153901874 16320498564797493858533376 (by decide +kernel) (by decide +kernel)
private theorem a27 : NativeProfileFlow.Ready buyer.a buyer.s 3667827907564576460858674 10880332376531662572355584 := interior .b41472_28338Path 0 (by decide +kernel) 3667827907564576460858674 10880332376531662572355584 (by decide +kernel) (by decide +kernel)
private theorem a28 : NativeProfileFlow.Ready buyer.a buyer.s 3667827907564576511756338 10880332376531662572355584 := interior .b41472_22194Path 0 (by decide +kernel) 3667827907564576511756338 10880332376531662572355584 (by decide +kernel) (by decide +kernel)
private theorem a29 : NativeProfileFlow.Ready buyer.a buyer.s 11003483722693728214487602 32640997129594987717066752 := interior .b41472_23140Path 0 (by decide +kernel) 11003483722693728214487602 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
private theorem a30 : NativeProfileFlow.Ready buyer.a buyer.s 11003483722693732744335922 32640997129594987717066752 := interior .b41472_12772Path 0 (by decide +kernel) 11003483722693732744335922 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
private theorem a31 : NativeProfileFlow.Ready buyer.a buyer.s 33010451168081196272813362 97922991388784963151200256 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 6995826544884829260 20752587082923245568 33010451168081196272813362 97922991388784963151200256 (by decide +kernel) (by decide +kernel)
private theorem a32 : NativeProfileFlow.Ready buyer.a buyer.s 7335655815129155186233906 21760664753063325144711168 := interior .b41472_23140Path 0 (by decide +kernel) 7335655815129155186233906 21760664753063325144711168 (by decide +kernel) (by decide +kernel)
private theorem a33 : NativeProfileFlow.Ready buyer.a buyer.s 22006967445387456358945330 65281994259189975434133504 := interior .b41472_2404Path 0 (by decide +kernel) 22006967445387456358945330 65281994259189975434133504 (by decide +kernel) (by decide +kernel)
private theorem a34 : NativeProfileFlow.Ready buyer.a buyer.s 22006967445387458564458546 65281994259189975434133504 := interior .b41472_22194Path 0 (by decide +kernel) 22006967445387458564458546 65281994259189975434133504 (by decide +kernel) (by decide +kernel)
private theorem a35 : NativeProfileFlow.Ready buyer.a buyer.s 22006967445387464604256306 65281994259189975434133504 := interior .b41472_22194Path 0 (by decide +kernel) 22006967445387464604256306 65281994259189975434133504 (by decide +kernel) (by decide +kernel)
private theorem a36 : NativeProfileFlow.Ready buyer.a buyer.s 66020902336162377309503026 195845982777569926302400512 := called .of729_76 .of81_28 15 0 (by decide +kernel) (by decide +kernel) 1165971090814137940 3458764513820540928 66020902336162377309503026 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a37 : NativeProfileFlow.Ready buyer.a buyer.s 14671311630258306376569394 43521329506126650289422336 := interior .b41472_33508Path 0 (by decide +kernel) 14671311630258306376569394 43521329506126650289422336 (by decide +kernel) (by decide +kernel)
private theorem a38 : NativeProfileFlow.Ready buyer.a buyer.s 44013934890774927445365298 130563988518379950868267008 := interior .b41472_12772Path 0 (by decide +kernel) 44013934890774927445365298 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a39 : NativeProfileFlow.Ready buyer.a buyer.s 44013934890774931117127986 130563988518379950868267008 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 1165971090814138282 3458764513820540928 44013934890774931117127986 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a40 : NativeProfileFlow.Ready buyer.a buyer.s 44013934890774944348603698 130563988518379950868267008 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 9327768726513109068 27670116110564327424 44013934890774944348603698 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a41 : NativeProfileFlow.Ready buyer.a buyer.s 29342623260516609361220146 87042659012253300578844672 := interior .b41472_33508Path 0 (by decide +kernel) 29342623260516609361220146 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a42 : NativeProfileFlow.Ready buyer.a buyer.s 58685246521033222003852594 174085318024506601157689344 := called .of729_76 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 12437024968684137556 36893488147419103232 58685246521033222003852594 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
private theorem a43 : NativeProfileFlow.Ready buyer.a buyer.s 58685246521033224179812402 174085318024506601157689344 := interior .b41472_22194Path 0 (by decide +kernel) 58685246521033224179812402 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
private theorem a44 : NativeProfileFlow.Ready buyer.a buyer.s 58685246521033237073793586 174085318024506601157689344 := interior .b41472_33508Path 0 (by decide +kernel) 58685246521033237073793586 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
theorem stock0 {f : Form} (mem : f∈Profile6561MiddleForms.sheet0) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  simp only [Profile6561MiddleForms.sheet0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a12
  · exact a13
  · exact a14
  · exact a15
  · exact a16
  · exact a17
  · exact a18
  · exact a19
  · exact a20
  · exact a21
  · exact a22
  · exact a23
  · exact a24
  · exact a25
  · exact a26
  · exact a27
  · exact a28
  · exact a29
  · exact a30
  · exact a31
  · exact a32
  · exact a33
  · exact a34
  · exact a35
  · exact a36
  · exact a37
  · exact a38
  · exact a39
  · exact a40
  · exact a41
  · exact a42
  · exact a43
  · exact a44
#print axioms stock0
end CollatzConjecture.Profile6561MiddleStockBook

namespace CollatzConjecture.Profile6561MiddleForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile6561MiddleForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d1 : Tree := (.fork (.done [11,51,29,55,68,85])
(.fork (.done [25,44,30,81,43,55,68,85])
(.fork (.fork (.fork (.done [38,5,29,55,68,85])
(.done [36,29,55,68,85]))
(.done [36,78,65,55,68,85]))
(.done [11,89,58,66,1,85]))))
private theorem test0d1 : verify pool buyer (upper buyer) 0 1 path0d1=true := by decide +kernel
theorem proof0d1 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^1) :=
  NativeUpperPathAPI.sound inv fund test0d1
private def path1d1 : Tree := (.fork (.fork (.fork (.done [11,51,29,55,68,85])
(.done [62,9,46,21,15,29,55,68,85]))
(.fork (.fork (.done [36,14,16,66,1,85])
(.fork (.done [77,35,55,68,85])
(.done [19,33,57,40,86,85])))
(.fork (.done [36,60,19,33,22,75,85])
(.done [53,70,33,22,75,26,68,85]))))
(.fork (.done [25,12,6,49,55,68,85])
(.fork (.done [11,51,29,55,68,85])
(.fork (.done [25,57,73,86,85])
(.done [3,83,85])))))
private theorem test1d1 : verify pool buyer (upper buyer) 1 1 path1d1=true := by decide +kernel
theorem proof1d1 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^1) :=
  NativeUpperPathAPI.sound inv fund test1d1
end CollatzConjecture.Profile6561MiddleForest

namespace CollatzConjecture.Profile6561MiddleForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile6561MiddleForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (Row314BinaryJoin.fork (r:=0) (p:=1) (proof0d1 inv fund) (proof1d1 inv fund))
#print axioms all
end CollatzConjecture.Profile6561MiddleForest

namespace CollatzConjecture.Profile6561Middle
open Profile6561MiddleForms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  exact Profile6561MiddleStockBook.stock0 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (62325636844264786+184884258895036416*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock Profile6561MiddleForest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.Profile6561Middle
