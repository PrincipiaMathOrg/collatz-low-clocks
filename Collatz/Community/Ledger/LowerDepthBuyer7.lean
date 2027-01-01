import Collatz.Community.Ledger.NativeProfileFlow
namespace CollatzConjecture.LowerDepthBuyer7Forms
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
def buyer : Form := ⟨353462790937038994,1314732507698036736,38⟩
def sheet0 : List Form := [
⟨3702145715415254258779186,13770420664047885443137536,74⟩,
⟨3290796191480226010877746,12240373923598120393900032,77⟩,
⟨280814608339645952446578226,1044511908147039606946136064,85⟩]
def forms : List Form := sheet0
def pool : Array Form := forms.toArray
theorem count : pool.size=3 :=by decide +kernel
#print axioms count
end CollatzConjecture.LowerDepthBuyer7Forms

namespace CollatzConjecture.LowerDepthBuyer7StockBook
open NativeProfileFlow (admitFloor interior called from127)
open LowerDepthBuyer7Forms (buyer)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a0 : NativeProfileFlow.Ready buyer.a buyer.s 3702145715415254258779186 13770420664047885443137536 := interior .b13824_11442Path 12 (by decide +kernel) 3702145715415254258779186 13770420664047885443137536 (by decide +kernel) (by decide +kernel)
private theorem a1 : NativeProfileFlow.Ready buyer.a buyer.s 3290796191480226010877746 12240373923598120393900032 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 174352656019010861 648518346341351424 3290796191480226010877746 12240373923598120393900032 (by decide +kernel) (by decide +kernel)
private theorem a2 : NativeProfileFlow.Ready buyer.a buyer.s 280814608339645952446578226 1044511908147039606946136064 := called .of729_76 .of81_28 15 0 (by decide +kernel) (by decide +kernel) 4959364437874086740 18446744073709551616 280814608339645952446578226 1044511908147039606946136064 (by decide +kernel) (by decide +kernel)
theorem stock0 {f : Form} (mem : f∈LowerDepthBuyer7Forms.sheet0) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  simp only [LowerDepthBuyer7Forms.sheet0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2
#print axioms stock0
end CollatzConjecture.LowerDepthBuyer7StockBook

namespace CollatzConjecture.LowerDepthBuyer7Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer7Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d0 : Tree := (.done [1,3,4])
private theorem test0d0 : verify pool buyer (upper buyer) 0 0 path0d0=true := by decide +kernel
theorem proof0d0 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^0) :=
  NativeUpperPathAPI.sound inv fund test0d0
end CollatzConjecture.LowerDepthBuyer7Forest

namespace CollatzConjecture.LowerDepthBuyer7Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer7Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (proof0d0 inv fund)
#print axioms all
end CollatzConjecture.LowerDepthBuyer7Forest

namespace CollatzConjecture.LowerDepthBuyer7
open LowerDepthBuyer7Forms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  exact LowerDepthBuyer7StockBook.stock0 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (353462790937038994+1314732507698036736*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock LowerDepthBuyer7Forest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.LowerDepthBuyer7
