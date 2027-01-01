import Collatz.Community.Ledger.LowerDepthBuyer2Tariff0
import Collatz.Community.Ledger.LowerDepthBuyer2Tariff1
import Collatz.Community.Ledger.LowerDepthBuyer2Page0
namespace CollatzConjecture.LowerDepthBuyer2Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer2Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (proof0d3 inv fund) (Row314BinaryJoin.fork (r:=4) (p:=8) (proof4d4 inv fund) (Row314BinaryJoin.fork (r:=12) (p:=16) (Row314BinaryJoin.fork (r:=12) (p:=32) (proof12d6 inv fund) (proof44d6 inv fund)) (proof28d5 inv fund)))) (proof2d2 inv fund)) (Row314BinaryJoin.fork (r:=1) (p:=2) (Row314BinaryJoin.fork (r:=1) (p:=4) (Row314BinaryJoin.fork (r:=1) (p:=8) (Row314BinaryJoin.fork (r:=1) (p:=16) (Row314BinaryJoin.fork (r:=1) (p:=32) (proof1d6 inv fund) (proof33d6 inv fund)) (proof17d5 inv fund)) (Row314BinaryJoin.fork (r:=9) (p:=16) (Row314BinaryJoin.fork (r:=9) (p:=32) (proof9d6 inv fund) (Row314BinaryJoin.fork (r:=41) (p:=64) (Row314BinaryJoin.fork (r:=41) (p:=128) (proof41d8 inv fund) (proof169d8 inv fund)) (Row314BinaryJoin.fork (r:=105) (p:=128) (proof105d8 inv fund) (proof233d8 inv fund)))) (proof25d5 inv fund))) (Row314BinaryJoin.fork (r:=5) (p:=8) (proof5d4 inv fund) (Row314BinaryJoin.fork (r:=13) (p:=16) (proof13d5 inv fund) (Row314BinaryJoin.fork (r:=29) (p:=32) (proof29d6 inv fund) (proof61d6 inv fund))))) (Row314BinaryJoin.fork (r:=3) (p:=4) (Row314BinaryJoin.fork (r:=3) (p:=8) (Row314BinaryJoin.fork (r:=3) (p:=16) (proof3d5 inv fund) (proof19d5 inv fund)) (Row314BinaryJoin.fork (r:=11) (p:=16) (proof11d5 inv fund) (proof27d5 inv fund))) (proof7d3 inv fund))))
#print axioms all
end CollatzConjecture.LowerDepthBuyer2Forest

namespace CollatzConjecture.LowerDepthBuyer2
open LowerDepthBuyer2Forms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  rcases mem with mem|mem|mem|mem|mem
  · exact LowerDepthBuyer2StockBook.stock0 mem
  · exact LowerDepthBuyer2StockBook.stock1 mem
  · exact LowerDepthBuyer2StockBook.stock2 mem
  · exact LowerDepthBuyer2StockBook.stock3 mem
  · exact LowerDepthBuyer2StockBook.stock4 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (80367506511810706+246512345193381888*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock LowerDepthBuyer2Forest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.LowerDepthBuyer2
