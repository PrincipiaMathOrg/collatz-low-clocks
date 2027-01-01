import Collatz.Community.Ledger.NativeProfileFlow
namespace CollatzConjecture.ProfileFourthGateForms
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
def buyer : Form := ⟨781346143773695314,1663958330055327744,32⟩
def sheet0 : List Form := [
⟨629223025193200393466450482,1339996239280201224570273792,60⟩,
⟨698348154567589302969533746,1487205431717171627858853888,76⟩,
⟨51729492930932540642035762,110163365312383083545100288,77⟩,
⟨155188478792797622115275314,330490095937149250635300864,77⟩,
⟨30654514329441505821757234,65281994259189975434133504,81⟩,
⟨61309028658883011198308146,130563988518379950868267008,82⟩,
⟨183927085976649035573662258,391691965555139852604801024,82⟩,
⟨551781257929947101928319282,1175075896665419557814403072,82⟩,
⟨122618057317766022873834802,261127977036759901736534016,83⟩,
⟨245236114635532045294277170,522255954073519803473068032,84⟩,
⟨245236114635532045747669810,522255954073519803473068032,84⟩,
⟨490472229271064089056459058,1044511908147039606946136064,85⟩]
def forms : List Form := sheet0
def pool : Array Form := forms.toArray
theorem count : pool.size=12 :=by decide +kernel
#print axioms count
end CollatzConjecture.ProfileFourthGateForms

namespace CollatzConjecture.ProfileFourthGateStockBook
open NativeProfileFlow (admitFloor interior called from127)
open ProfileFourthGateForms (buyer)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a0 : NativeProfileFlow.Ready buyer.a buyer.s 629223025193200393466450482 1339996239280201224570273792 := interior .b41472_33508Path 0 (by decide +kernel) 629223025193200393466450482 1339996239280201224570273792 (by decide +kernel) (by decide +kernel)
private theorem a1 : NativeProfileFlow.Ready buyer.a buyer.s 698348154567589302969533746 1487205431717171627858853888 := called .of729_76 .of2187_492 0 15 (by decide +kernel) (by decide +kernel) 147999266426847098237 315179916321896792064 698348154567589302969533746 1487205431717171627858853888 (by decide +kernel) (by decide +kernel)
private theorem a2 : NativeProfileFlow.Ready buyer.a buyer.s 51729492930932540642035762 110163365312383083545100288 := interior .b41472_22194Path 0 (by decide +kernel) 51729492930932540642035762 110163365312383083545100288 (by decide +kernel) (by decide +kernel)
private theorem a3 : NativeProfileFlow.Ready buyer.a buyer.s 155188478792797622115275314 330490095937149250635300864 := interior .b41472_33508Path 0 (by decide +kernel) 155188478792797622115275314 330490095937149250635300864 (by decide +kernel) (by decide +kernel)
private theorem a4 : NativeProfileFlow.Ready buyer.a buyer.s 30654514329441505821757234 65281994259189975434133504 := called .of729_114 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 270689101832367806 576460752303423488 30654514329441505821757234 65281994259189975434133504 (by decide +kernel) (by decide +kernel)
private theorem a5 : NativeProfileFlow.Ready buyer.a buyer.s 61309028658883011198308146 130563988518379950868267008 := interior .b41472_37042Path 0 (by decide +kernel) 61309028658883011198308146 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a6 : NativeProfileFlow.Ready buyer.a buyer.s 183927085976649035573662258 391691965555139852604801024 := interior .b41472_2404Path 0 (by decide +kernel) 183927085976649035573662258 391691965555139852604801024 (by decide +kernel) (by decide +kernel)
private theorem a7 : NativeProfileFlow.Ready buyer.a buyer.s 551781257929947101928319282 1175075896665419557814403072 := interior .b13824_178Path 1 (by decide +kernel) 551781257929947101928319282 1175075896665419557814403072 (by decide +kernel) (by decide +kernel)
private theorem a8 : NativeProfileFlow.Ready buyer.a buyer.s 122618057317766022873834802 261127977036759901736534016 := interior .b41472_28338Path 0 (by decide +kernel) 122618057317766022873834802 261127977036759901736534016 (by decide +kernel) (by decide +kernel)
private theorem a9 : NativeProfileFlow.Ready buyer.a buyer.s 245236114635532045294277170 522255954073519803473068032 := interior .b41472_12772Path 0 (by decide +kernel) 245236114635532045294277170 522255954073519803473068032 (by decide +kernel) (by decide +kernel)
private theorem a10 : NativeProfileFlow.Ready buyer.a buyer.s 245236114635532045747669810 522255954073519803473068032 := interior .b41472_28338Path 4 (by decide +kernel) 245236114635532045747669810 522255954073519803473068032 (by decide +kernel) (by decide +kernel)
private theorem a11 : NativeProfileFlow.Ready buyer.a buyer.s 490472229271064089056459058 1044511908147039606946136064 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 12993076887953654634 27670116110564327424 490472229271064089056459058 1044511908147039606946136064 (by decide +kernel) (by decide +kernel)
theorem stock0 {f : Form} (mem : f∈ProfileFourthGateForms.sheet0) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  simp only [ProfileFourthGateForms.sheet0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
#print axioms stock0
end CollatzConjecture.ProfileFourthGateStockBook

namespace CollatzConjecture.ProfileFourthGateForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFourthGateForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d0 : Tree := (.fork (.fork (.fork (.done [5,22])
(.done [11,6]))
(.done [9,3,18,15]))
(.done [12,1,16,21,18,15]))
private theorem test0d0 : verify pool buyer (upper buyer) 0 0 path0d0=true := by decide +kernel
theorem proof0d0 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^0) :=
  NativeUpperPathAPI.sound inv fund test0d0
end CollatzConjecture.ProfileFourthGateForest

namespace CollatzConjecture.ProfileFourthGateForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFourthGateForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (proof0d0 inv fund)
#print axioms all
end CollatzConjecture.ProfileFourthGateForest

namespace CollatzConjecture.ProfileFourthGate
open ProfileFourthGateForms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  exact ProfileFourthGateStockBook.stock0 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (781346143773695314+1663958330055327744*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock ProfileFourthGateForest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.ProfileFourthGate
