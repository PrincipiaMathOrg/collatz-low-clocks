import Collatz.Community.Ledger.NativeProfileFlow
namespace CollatzConjecture.ProfileThird20Forms
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
def buyer : Form := ⟨2690968141973986642,2958148142320582656,36⟩
def sheet0 : List Form := [
⟨14092510488469632713527858,15491723247053871123529728,71⟩,
⟨18790013984626176950826802,20655630996071828164706304,73⟩,
⟨901920671262056492239868722,991470287811447751905902592,77⟩,
⟨66808938612004185355937074,73442243541588722363400192,78⟩,
⟨44539292408002790233510450,48961495694392481575600128,79⟩,
⟨267235754448016738859120434,293768974166354889453600768,80⟩,
⟨118771446421340772631351858,130563988518379950868267008,82⟩,
⟨237542892842681544890683954,261127977036759901736534016,83⟩,
⟨237542892842681545970557234,261127977036759901736534016,83⟩,
⟨158361928561787696315142706,174085318024506601157689344,84⟩,
⟨475085785685363089711338034,522255954073519803473068032,84⟩,
⟨950171571370726181558159410,1044511908147039606946136064,85⟩]
def forms : List Form := sheet0
def pool : Array Form := forms.toArray
theorem count : pool.size=12 :=by decide +kernel
#print axioms count
end CollatzConjecture.ProfileThird20Forms

namespace CollatzConjecture.ProfileThird20StockBook
open NativeProfileFlow (admitFloor interior called from127)
open ProfileThird20Forms (buyer)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a0 : NativeProfileFlow.Ready buyer.a buyer.s 14092510488469632713527858 15491723247053871123529728 := interior .b41472_12772Path 0 (by decide +kernel) 14092510488469632713527858 15491723247053871123529728 (by decide +kernel) (by decide +kernel)
private theorem a1 : NativeProfileFlow.Ready buyer.a buyer.s 18790013984626176950826802 20655630996071828164706304 := interior .b124416_60594Path 0 (by decide +kernel) 18790013984626176950826802 20655630996071828164706304 (by decide +kernel) (by decide +kernel)
private theorem a2 : NativeProfileFlow.Ready buyer.a buyer.s 901920671262056492239868722 991470287811447751905902592 := called .of729_87 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 2986592290342041161 3283124128353091584 901920671262056492239868722 991470287811447751905902592 (by decide +kernel) (by decide +kernel)
private theorem a3 : NativeProfileFlow.Ready buyer.a buyer.s 66808938612004185355937074 73442243541588722363400192 := interior .b41472_28338Path 0 (by decide +kernel) 66808938612004185355937074 73442243541588722363400192 (by decide +kernel) (by decide +kernel)
private theorem a4 : NativeProfileFlow.Ready buyer.a buyer.s 44539292408002790233510450 48961495694392481575600128 := interior .b41472_23140Path 0 (by decide +kernel) 44539292408002790233510450 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
private theorem a5 : NativeProfileFlow.Ready buyer.a buyer.s 267235754448016738859120434 293768974166354889453600768 := interior .b124416_60594Path 0 (by decide +kernel) 267235754448016738859120434 293768974166354889453600768 (by decide +kernel) (by decide +kernel)
private theorem a6 : NativeProfileFlow.Ready buyer.a buyer.s 118771446421340772631351858 130563988518379950868267008 := interior .b41472_2404Path 0 (by decide +kernel) 118771446421340772631351858 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a7 : NativeProfileFlow.Ready buyer.a buyer.s 237542892842681544890683954 261127977036759901736534016 := interior .b41472_33508Path 0 (by decide +kernel) 237542892842681544890683954 261127977036759901736534016 (by decide +kernel) (by decide +kernel)
private theorem a8 : NativeProfileFlow.Ready buyer.a buyer.s 237542892842681545970557234 261127977036759901736534016 := interior .b124416_115378Path 1 (by decide +kernel) 237542892842681545970557234 261127977036759901736534016 (by decide +kernel) (by decide +kernel)
private theorem a9 : NativeProfileFlow.Ready buyer.a buyer.s 158361928561787696315142706 174085318024506601157689344 := interior .b41472_12772Path 0 (by decide +kernel) 158361928561787696315142706 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
private theorem a10 : NativeProfileFlow.Ready buyer.a buyer.s 475085785685363089711338034 522255954073519803473068032 := interior .b41472_23140Path 0 (by decide +kernel) 475085785685363089711338034 522255954073519803473068032 (by decide +kernel) (by decide +kernel)
private theorem a11 : NativeProfileFlow.Ready buyer.a buyer.s 950171571370726181558159410 1044511908147039606946136064 := interior .b41472_22194Path 0 (by decide +kernel) 950171571370726181558159410 1044511908147039606946136064 (by decide +kernel) (by decide +kernel)
theorem stock0 {f : Form} (mem : f∈ProfileThird20Forms.sheet0) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  simp only [ProfileThird20Forms.sheet0,List.mem_cons,List.not_mem_nil,or_false] at mem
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
end CollatzConjecture.ProfileThird20StockBook

namespace CollatzConjecture.ProfileThird20Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileThird20Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d0 : Tree := (.fork (.done [0,11,3,17,22,12])
(.done [9,7,15,20,18,5]))
private theorem test0d0 : verify pool buyer (upper buyer) 0 0 path0d0=true := by decide +kernel
theorem proof0d0 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^0) :=
  NativeUpperPathAPI.sound inv fund test0d0
end CollatzConjecture.ProfileThird20Forest

namespace CollatzConjecture.ProfileThird20Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileThird20Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (proof0d0 inv fund)
#print axioms all
end CollatzConjecture.ProfileThird20Forest

namespace CollatzConjecture.ProfileThird20
open ProfileThird20Forms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  exact ProfileThird20StockBook.stock0 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (2690968141973986642+2958148142320582656*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock ProfileThird20Forest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.ProfileThird20
