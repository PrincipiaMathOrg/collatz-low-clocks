import Collatz.Community.Ledger.NativeProfileFlow
namespace CollatzConjecture.LowerDepthBuyer0Forms
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
def buyer : Form := ⟨48710891870277778,493024690386763776,35⟩
def sheet0 : List Form := [
⟨96966629166919693257010,981442558066553631277056,48⟩,
⟨12411728533365720551409970,125624647432518864803463168,55⟩,
⟨11957686759364160945970,121029087867608368152576,64⟩,
⟨71746120556184960649522,726174527205650208915456,65⟩,
⟨71746120556184964681522,726174527205650208915456,65⟩,
⟨1937145255016994050558258,19606712234552555640717312,65⟩,
⟨34868614590305892410756914,352920820221946001532911616,66⟩,
⟨127548658766551039856434,1290976937254489260294144,69⟩,
⟨6298699198348200284722,63751947518740210384896,71⟩,
⟨170064878355401398850098,1721302583005985680392192,71⟩,
⟨37792195190089245132850,382511685112441262309376,72⟩,
⟨27550510293575025900356914,278851018446969680223535104,72⟩,
⟨27550510293575025956436274,278851018446969680223535104,72⟩,
⟨680259513421605639103282,6885210332023942721568768,73⟩,
⟨12244671241588900878914098,123933785976430968988237824,74⟩,
⟨36734013724766701329409330,371801357929292906964713472,74⟩,
⟨36734013724766702174698546,371801357929292906964713472,74⟩,
⟨36734013724766702194692658,371801357929292906964713472,74⟩,
⟨33593062391190400045618,340010386766614455386112,75⟩,
⟨907012684562140784198962,9180280442698590295425024,75⟩,
⟨604675123041428124242482,6120186961799060196950016,76⟩,
⟨5442076107372844939626802,55081682656191541772550144,76⟩,
⟨16326228322118534504675122,165245047968574625317650432,76⟩,
⟨48978684966355603529692978,495735143905723875952951296,76⟩,
⟨32652456644237067585098290,330490095937149250635300864,77⟩,
⟨806233497388569700060978,8160249282398746929266688,78⟩,
⟨2418700492165712511006514,24480747847196240787800064,78⟩,
⟨21768304429491378404329522,220326730624766167090200576,78⟩,
⟨14512202952994252431544114,146884487083177444726800384,79⟩,
⟨14512202952994253137809970,146884487083177444726800384,79⟩,
⟨1074977996518092785149234,10880332376531662572355584,80⟩,
⟨3224933989554278293032754,32640997129594987717066752,80⟩,
⟨9674801968662846823502386,97922991388784963151200256,80⟩,
⟨29024405905988504685191986,293768974166354889453600768,80⟩,
⟨29024405905988504736326962,293768974166354889453600768,80⟩,
⟨29024405905988505601610290,293768974166354889453600768,80⟩,
⟨2149955993036185720885810,21760664753063325144711168,81⟩,
⟨2149955993036185954306354,21760664753063325144711168,81⟩,
⟨19349603937325670530251826,195845982777569926302400512,81⟩,
⟨4299911986072371276250162,43521329506126650289422336,82⟩,
⟨12899735958217119410983474,130563988518379950868267008,82⟩,
⟨12899735958217120535952946,130563988518379950868267008,82⟩,
⟨38699207874651340481985586,391691965555139852604801024,82⟩,
⟨38699207874651341716867378,391691965555139852604801024,82⟩,
⟨8599823972144741767483954,87042659012253300578844672,83⟩,
⟨8599823972144742463047730,87042659012253300578844672,83⟩,
⟨25799471916434226411038002,261127977036759901736534016,83⟩,
⟨25799471916434226603772210,261127977036759901736534016,83⟩]
def sheet1 : List Form := [
⟨17199647944289484577406002,174085318024506601157689344,84⟩,
⟨51598943832868451614116658,522255954073519803473068032,84⟩,
⟨51598943832868452822076210,522255954073519803473068032,84⟩,
⟨51598943832868456386136114,522255954073519803473068032,84⟩,
⟨51598943832868456588346674,522255954073519803473068032,84⟩,
⟨34399295888578967720152882,348170636049013202315378688,85⟩,
⟨34399295888578968973775410,348170636049013202315378688,85⟩]
def forms : List Form := sheet0 ++ sheet1
def pool : Array Form := forms.toArray
theorem count : pool.size=55 :=by decide +kernel
#print axioms count
end CollatzConjecture.LowerDepthBuyer0Forms

namespace CollatzConjecture.LowerDepthBuyer0StockBook
open NativeProfileFlow (admitFloor interior called from127)
open LowerDepthBuyer0Forms (buyer)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a0 : NativeProfileFlow.Ready buyer.a buyer.s 96966629166919693257010 981442558066553631277056 := interior .b41472_100Path 0 (by decide +kernel) 96966629166919693257010 981442558066553631277056 (by decide +kernel) (by decide +kernel)
private theorem a1 : NativeProfileFlow.Ready buyer.a buyer.s 12411728533365720551409970 125624647432518864803463168 := interior .b41472_100Path 0 (by decide +kernel) 12411728533365720551409970 125624647432518864803463168 (by decide +kernel) (by decide +kernel)
private theorem a2 : NativeProfileFlow.Ready buyer.a buyer.s 11957686759364160945970 121029087867608368152576 := from127 .of729_105 5 (by decide +kernel) 144165783653599548 1459166279268040704 11957686759364160945970 121029087867608368152576 (by decide +kernel) (by decide +kernel)
private theorem a3 : NativeProfileFlow.Ready buyer.a buyer.s 71746120556184960649522 726174527205650208915456 := interior .b41472_18610Path 0 (by decide +kernel) 71746120556184960649522 726174527205650208915456 (by decide +kernel) (by decide +kernel)
private theorem a4 : NativeProfileFlow.Ready buyer.a buyer.s 71746120556184964681522 726174527205650208915456 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 3801246248678893 38474110879137792 71746120556184964681522 726174527205650208915456 (by decide +kernel) (by decide +kernel)
private theorem a5 : NativeProfileFlow.Ready buyer.a buyer.s 1937145255016994050558258 19606712234552555640717312 := interior .b41472_18610Path 0 (by decide +kernel) 1937145255016994050558258 19606712234552555640717312 (by decide +kernel) (by decide +kernel)
private theorem a6 : NativeProfileFlow.Ready buyer.a buyer.s 34868614590305892410756914 352920820221946001532911616 := called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 307900946142990433 3116402981210161152 34868614590305892410756914 352920820221946001532911616 (by decide +kernel) (by decide +kernel)
private theorem a7 : NativeProfileFlow.Ready buyer.a buyer.s 127548658766551039856434 1290976937254489260294144 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 6757771108762477 68398419340689408 127548658766551039856434 1290976937254489260294144 (by decide +kernel) (by decide +kernel)
private theorem a8 : NativeProfileFlow.Ready buyer.a buyer.s 6298699198348200284722 63751947518740210384896 := interior .b41472_12772Path 0 (by decide +kernel) 6298699198348200284722 63751947518740210384896 (by decide +kernel) (by decide +kernel)
private theorem a9 : NativeProfileFlow.Ready buyer.a buyer.s 170064878355401398850098 1721302583005985680392192 := interior .b41472_12772Path 0 (by decide +kernel) 170064878355401398850098 1721302583005985680392192 (by decide +kernel) (by decide +kernel)
private theorem a10 : NativeProfileFlow.Ready buyer.a buyer.s 37792195190089245132850 382511685112441262309376 := interior .b41472_22194Path 0 (by decide +kernel) 37792195190089245132850 382511685112441262309376 (by decide +kernel) (by decide +kernel)
private theorem a11 : NativeProfileFlow.Ready buyer.a buyer.s 27550510293575025900356914 278851018446969680223535104 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 5838714237970781516 59096234310355648512 27550510293575025900356914 278851018446969680223535104 (by decide +kernel) (by decide +kernel)
private theorem a12 : NativeProfileFlow.Ready buyer.a buyer.s 27550510293575025956436274 278851018446969680223535104 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 729839279746347690 7387029288794456064 27550510293575025956436274 278851018446969680223535104 (by decide +kernel) (by decide +kernel)
private theorem a13 : NativeProfileFlow.Ready buyer.a buyer.s 680259513421605639103282 6885210332023942721568768 := from127 .of243_104 12 (by decide +kernel) 8201431247849219221 83010348331692982272 680259513421605639103282 6885210332023942721568768 (by decide +kernel) (by decide +kernel)
private theorem a14 : NativeProfileFlow.Ready buyer.a buyer.s 12244671241588900878914098 123933785976430968988237824 := interior .b41472_12772Path 0 (by decide +kernel) 12244671241588900878914098 123933785976430968988237824 (by decide +kernel) (by decide +kernel)
private theorem a15 : NativeProfileFlow.Ready buyer.a buyer.s 36734013724766701329409330 371801357929292906964713472 := interior .b41472_28338Path 0 (by decide +kernel) 36734013724766701329409330 371801357929292906964713472 (by decide +kernel) (by decide +kernel)
private theorem a16 : NativeProfileFlow.Ready buyer.a buyer.s 36734013724766702174698546 371801357929292906964713472 := called .of729_220 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 3892476158647187780 39397489540237099008 36734013724766702174698546 371801357929292906964713472 (by decide +kernel) (by decide +kernel)
private theorem a17 : NativeProfileFlow.Ready buyer.a buyer.s 36734013724766702194692658 371801357929292906964713472 := interior .b41472_23140Path 0 (by decide +kernel) 36734013724766702194692658 371801357929292906964713472 (by decide +kernel) (by decide +kernel)
private theorem a18 : NativeProfileFlow.Ready buyer.a buyer.s 33593062391190400045618 340010386766614455386112 := interior .b41472_12772Path 0 (by decide +kernel) 33593062391190400045618 340010386766614455386112 (by decide +kernel) (by decide +kernel)
private theorem a19 : NativeProfileFlow.Ready buyer.a buyer.s 907012684562140784198962 9180280442698590295425024 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 192221044871466060 1945555039024054272 907012684562140784198962 9180280442698590295425024 (by decide +kernel) (by decide +kernel)
private theorem a20 : NativeProfileFlow.Ready buyer.a buyer.s 604675123041428124242482 6120186961799060196950016 := interior .b41472_12772Path 0 (by decide +kernel) 604675123041428124242482 6120186961799060196950016 (by decide +kernel) (by decide +kernel)
private theorem a21 : NativeProfileFlow.Ready buyer.a buyer.s 5442076107372844939626802 55081682656191541772550144 := interior .b41472_100Path 0 (by decide +kernel) 5442076107372844939626802 55081682656191541772550144 (by decide +kernel) (by decide +kernel)
private theorem a22 : NativeProfileFlow.Ready buyer.a buyer.s 16326228322118534504675122 165245047968574625317650432 := interior .b124416_60594Path 0 (by decide +kernel) 16326228322118534504675122 165245047968574625317650432 (by decide +kernel) (by decide +kernel)
private theorem a23 : NativeProfileFlow.Ready buyer.a buyer.s 48978684966355603529692978 495735143905723875952951296 := interior .b124416_60594Path 0 (by decide +kernel) 48978684966355603529692978 495735143905723875952951296 (by decide +kernel) (by decide +kernel)
private theorem a24 : NativeProfileFlow.Ready buyer.a buyer.s 32652456644237067585098290 330490095937149250635300864 := interior .b41472_12772Path 0 (by decide +kernel) 32652456644237067585098290 330490095937149250635300864 (by decide +kernel) (by decide +kernel)
private theorem a25 : NativeProfileFlow.Ready buyer.a buyer.s 806233497388569700060978 8160249282398746929266688 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 42715787749214685 432345564227567616 806233497388569700060978 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
private theorem a26 : NativeProfileFlow.Ready buyer.a buyer.s 2418700492165712511006514 24480747847196240787800064 := interior .b124416_60594Path 0 (by decide +kernel) 2418700492165712511006514 24480747847196240787800064 (by decide +kernel) (by decide +kernel)
private theorem a27 : NativeProfileFlow.Ready buyer.a buyer.s 21768304429491378404329522 220326730624766167090200576 := interior .b41472_22194Path 0 (by decide +kernel) 21768304429491378404329522 220326730624766167090200576 (by decide +kernel) (by decide +kernel)
private theorem a28 : NativeProfileFlow.Ready buyer.a buyer.s 14512202952994252431544114 146884487083177444726800384 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 768884179485864237 7782220156096217088 14512202952994252431544114 146884487083177444726800384 (by decide +kernel) (by decide +kernel)
private theorem a29 : NativeProfileFlow.Ready buyer.a buyer.s 14512202952994253137809970 146884487083177444726800384 := interior .b41472_12772Path 0 (by decide +kernel) 14512202952994253137809970 146884487083177444726800384 (by decide +kernel) (by decide +kernel)
private theorem a30 : NativeProfileFlow.Ready buyer.a buyer.s 1074977996518092785149234 10880332376531662572355584 := interior .b41472_28338Path 0 (by decide +kernel) 1074977996518092785149234 10880332376531662572355584 (by decide +kernel) (by decide +kernel)
private theorem a31 : NativeProfileFlow.Ready buyer.a buyer.s 3224933989554278293032754 32640997129594987717066752 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 170863150996858717 1729382256910270464 3224933989554278293032754 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
private theorem a32 : NativeProfileFlow.Ready buyer.a buyer.s 9674801968662846823502386 97922991388784963151200256 := interior .b41472_12772Path 0 (by decide +kernel) 9674801968662846823502386 97922991388784963151200256 (by decide +kernel) (by decide +kernel)
private theorem a33 : NativeProfileFlow.Ready buyer.a buyer.s 29024405905988504685191986 293768974166354889453600768 := from127 .of243_104 12 (by decide +kernel) 349927733241566655637 3541774862152233910272 29024405905988504685191986 293768974166354889453600768 (by decide +kernel) (by decide +kernel)
private theorem a34 : NativeProfileFlow.Ready buyer.a buyer.s 29024405905988504736326962 293768974166354889453600768 := interior .b41472_28338Path 0 (by decide +kernel) 29024405905988504736326962 293768974166354889453600768 (by decide +kernel) (by decide +kernel)
private theorem a35 : NativeProfileFlow.Ready buyer.a buyer.s 29024405905988505601610290 293768974166354889453600768 := interior .b41472_2404Path 0 (by decide +kernel) 29024405905988505601610290 293768974166354889453600768 (by decide +kernel) (by decide +kernel)
private theorem a36 : NativeProfileFlow.Ready buyer.a buyer.s 2149955993036185720885810 21760664753063325144711168 := interior .b41472_33508Path 0 (by decide +kernel) 2149955993036185720885810 21760664753063325144711168 (by decide +kernel) (by decide +kernel)
private theorem a37 : NativeProfileFlow.Ready buyer.a buyer.s 2149955993036185954306354 21760664753063325144711168 := interior .b41472_100Path 0 (by decide +kernel) 2149955993036185954306354 21760664753063325144711168 (by decide +kernel) (by decide +kernel)
private theorem a38 : NativeProfileFlow.Ready buyer.a buyer.s 19349603937325670530251826 195845982777569926302400512 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 2050357811962304700 20752587082923245568 19349603937325670530251826 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a39 : NativeProfileFlow.Ready buyer.a buyer.s 4299911986072371276250162 43521329506126650289422336 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 455635069324956604 4611686018427387904 4299911986072371276250162 43521329506126650289422336 (by decide +kernel) (by decide +kernel)
private theorem a40 : NativeProfileFlow.Ready buyer.a buyer.s 12899735958217119410983474 130563988518379950868267008 := interior .b41472_2404Path 0 (by decide +kernel) 12899735958217119410983474 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a41 : NativeProfileFlow.Ready buyer.a buyer.s 12899735958217120535952946 130563988518379950868267008 := called .of729_76 .of81_28 15 0 (by decide +kernel) (by decide +kernel) 227817534662478420 2305843009213693952 12899735958217120535952946 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a42 : NativeProfileFlow.Ready buyer.a buyer.s 38699207874651340481985586 391691965555139852604801024 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 4100715623924609340 41505174165846491136 38699207874651340481985586 391691965555139852604801024 (by decide +kernel) (by decide +kernel)
private theorem a43 : NativeProfileFlow.Ready buyer.a buyer.s 38699207874651341716867378 391691965555139852604801024 := interior .b41472_100Path 0 (by decide +kernel) 38699207874651341716867378 391691965555139852604801024 (by decide +kernel) (by decide +kernel)
private theorem a44 : NativeProfileFlow.Ready buyer.a buyer.s 8599823972144741767483954 87042659012253300578844672 := interior .b41472_12772Path 0 (by decide +kernel) 8599823972144741767483954 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a45 : NativeProfileFlow.Ready buyer.a buyer.s 8599823972144742463047730 87042659012253300578844672 := interior .b41472_22194Path 0 (by decide +kernel) 8599823972144742463047730 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a46 : NativeProfileFlow.Ready buyer.a buyer.s 25799471916434226411038002 261127977036759901736534016 := interior .b41472_28338Path 0 (by decide +kernel) 25799471916434226411038002 261127977036759901736534016 (by decide +kernel) (by decide +kernel)
private theorem a47 : NativeProfileFlow.Ready buyer.a buyer.s 25799471916434226603772210 261127977036759901736534016 := interior .b41472_100Path 0 (by decide +kernel) 25799471916434226603772210 261127977036759901736534016 (by decide +kernel) (by decide +kernel)
theorem stock0 {f : Form} (mem : f∈LowerDepthBuyer0Forms.sheet0) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  simp only [LowerDepthBuyer0Forms.sheet0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact a45
  · exact a46
  · exact a47
#print axioms stock0
end CollatzConjecture.LowerDepthBuyer0StockBook

namespace CollatzConjecture.LowerDepthBuyer0StockBook
open NativeProfileFlow (admitFloor interior called from127)
open LowerDepthBuyer0Forms (buyer)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a48 : NativeProfileFlow.Ready buyer.a buyer.s 17199647944289484577406002 174085318024506601157689344 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 1822540277299826364 18446744073709551616 17199647944289484577406002 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
private theorem a49 : NativeProfileFlow.Ready buyer.a buyer.s 51598943832868451614116658 522255954073519803473068032 := interior .b41472_28338Path 4 (by decide +kernel) 51598943832868451614116658 522255954073519803473068032 (by decide +kernel) (by decide +kernel)
private theorem a50 : NativeProfileFlow.Ready buyer.a buyer.s 51598943832868452822076210 522255954073519803473068032 := interior .b41472_28338Path 4 (by decide +kernel) 51598943832868452822076210 522255954073519803473068032 (by decide +kernel) (by decide +kernel)
private theorem a51 : NativeProfileFlow.Ready buyer.a buyer.s 51598943832868456386136114 522255954073519803473068032 := interior .b41472_22194Path 0 (by decide +kernel) 51598943832868456386136114 522255954073519803473068032 (by decide +kernel) (by decide +kernel)
private theorem a52 : NativeProfileFlow.Ready buyer.a buyer.s 51598943832868456588346674 522255954073519803473068032 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 10935241663798958796 110680464442257309696 51598943832868456588346674 522255954073519803473068032 (by decide +kernel) (by decide +kernel)
private theorem a53 : NativeProfileFlow.Ready buyer.a buyer.s 34399295888578967720152882 348170636049013202315378688 := by
  apply admitFloor (by decide +kernel)
  intro z
  refine .inl (.inr (.inr (.inl ?_)))
  exact (show 34399295888578967720152882+348170636049013202315378688*z=31129325362+19327352832*(1779824489550610+18014398509481984*z) by ring).symm ▸ Row314DirectSupport.Donors.gate0 (1779824489550610+18014398509481984*z)
private theorem a54 : NativeProfileFlow.Ready buyer.a buyer.s 34399295888578968973775410 348170636049013202315378688 := interior .b41472_33508Path 0 (by decide +kernel) 34399295888578968973775410 348170636049013202315378688 (by decide +kernel) (by decide +kernel)
theorem stock1 {f : Form} (mem : f∈LowerDepthBuyer0Forms.sheet1) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  simp only [LowerDepthBuyer0Forms.sheet1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a48
  · exact a49
  · exact a50
  · exact a51
  · exact a52
  · exact a53
  · exact a54
#print axioms stock1
end CollatzConjecture.LowerDepthBuyer0StockBook

namespace CollatzConjecture.LowerDepthBuyer0Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer0Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d1 : Tree := (.fork (.fork (.done [38,97,8,28,45,76,46,90,51])
(.done [38,4,71,28,45,76,46,90,58,102,104]))
(.fork (.fork (.fork (.done [30,25,57,13])
(.done [30,25,89]))
(.fork (.done [89])
(.fork (.done [63,23,66,100,93,69])
(.done [63,23,66,25,57,13,26,73]))))
(.fork (.fork (.fork (.done [85,51,74])
(.fork (.done [37,40,53,20,65,81,83])
(.done [15,7,98,107])))
(.done [11,86,43,104]))
(.fork (.done [108,38,86,43,104])
(.done [108,57,13,17,51])))))
private theorem test0d1 : verify pool buyer (upper buyer) 0 1 path0d1=true := by decide +kernel
theorem proof0d1 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^1) :=
  NativeUpperPathAPI.sound inv fund test0d1
private def path1d1 : Tree := (.fork (.fork (.done [109,60,28,45,76,46,90,58,102,104])
(.done [38,78,102,104]))
(.fork (.fork (.fork (.done [109,48,54])
(.done [2,94,57,13,89]))
(.done [38,78,104]))
(.fork (.done [109,89])
(.fork (.done [109,34,1,19,32,85,58,104])
(.done [38,28,45,76,46,90,58,104])))))
private theorem test1d1 : verify pool buyer (upper buyer) 1 1 path1d1=true := by decide +kernel
theorem proof1d1 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^1) :=
  NativeUpperPathAPI.sound inv fund test1d1
end CollatzConjecture.LowerDepthBuyer0Forest

namespace CollatzConjecture.LowerDepthBuyer0Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer0Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (Row314BinaryJoin.fork (r:=0) (p:=1) (proof0d1 inv fund) (proof1d1 inv fund))
#print axioms all
end CollatzConjecture.LowerDepthBuyer0Forest

namespace CollatzConjecture.LowerDepthBuyer0
open LowerDepthBuyer0Forms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  rcases mem with mem|mem
  · exact LowerDepthBuyer0StockBook.stock0 mem
  · exact LowerDepthBuyer0StockBook.stock1 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (48710891870277778+493024690386763776*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock LowerDepthBuyer0Forest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.LowerDepthBuyer0
