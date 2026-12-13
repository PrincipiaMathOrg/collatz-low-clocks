import Collatz.Community.Ledger.LowerDepthBuyer5Tariff0
import Collatz.Community.Ledger.LowerDepthBuyer5Tariff1
import Collatz.Community.Ledger.LowerDepthBuyer5Page0
namespace CollatzConjecture.LowerDepthBuyer5Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer5Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (Row314BinaryJoin.fork (r:=0) (p:=8) (Row314BinaryJoin.fork (r:=0) (p:=16) (proof0d5 inv fund) (proof16d5 inv fund)) (proof8d4 inv fund)) (proof4d3 inv fund)) (Row314BinaryJoin.fork (r:=2) (p:=4) (Row314BinaryJoin.fork (r:=2) (p:=8) (Row314BinaryJoin.fork (r:=2) (p:=16) (proof2d5 inv fund) (Row314BinaryJoin.fork (r:=18) (p:=32) (Row314BinaryJoin.fork (r:=18) (p:=64) (proof18d7 inv fund) (proof82d7 inv fund)) (proof50d6 inv fund))) (proof10d4 inv fund)) (Row314BinaryJoin.fork (r:=6) (p:=8) (Row314BinaryJoin.fork (r:=6) (p:=16) (proof6d5 inv fund) (Row314BinaryJoin.fork (r:=22) (p:=32) (Row314BinaryJoin.fork (r:=22) (p:=64) (proof22d7 inv fund) (Row314BinaryJoin.fork (r:=86) (p:=128) (proof86d8 inv fund) (proof214d8 inv fund))) (proof54d6 inv fund))) (Row314BinaryJoin.fork (r:=14) (p:=16) (proof14d5 inv fund) (Row314BinaryJoin.fork (r:=30) (p:=32) (proof30d6 inv fund) (Row314BinaryJoin.fork (r:=62) (p:=64) (Row314BinaryJoin.fork (r:=62) (p:=128) (proof62d8 inv fund) (proof190d8 inv fund)) (proof126d7 inv fund))))))) (Row314BinaryJoin.fork (r:=1) (p:=2) (Row314BinaryJoin.fork (r:=1) (p:=4) (proof1d3 inv fund) (Row314BinaryJoin.fork (r:=5) (p:=8) (Row314BinaryJoin.fork (r:=5) (p:=16) (proof5d5 inv fund) (proof21d5 inv fund)) (proof13d4 inv fund))) (proof3d2 inv fund)))
#print axioms all
end CollatzConjecture.LowerDepthBuyer5Forest

namespace CollatzConjecture.LowerDepthBuyer5
open LowerDepthBuyer5Forms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  rcases mem with mem|mem|mem|mem|mem
  · exact LowerDepthBuyer5StockBook.stock0 mem
  · exact LowerDepthBuyer5StockBook.stock1 mem
  · exact LowerDepthBuyer5StockBook.stock2 mem
  · exact LowerDepthBuyer5StockBook.stock3 mem
  · exact LowerDepthBuyer5StockBook.stock4 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (162538288242938002+246512345193381888*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock LowerDepthBuyer5Forest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.LowerDepthBuyer5
