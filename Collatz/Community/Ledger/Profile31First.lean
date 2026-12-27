import Collatz.Community.Ledger.Profile31FirstTariff0
import Collatz.Community.Ledger.Profile31FirstTariff1
import Collatz.Community.Ledger.Profile31FirstPage0
namespace CollatzConjecture.Profile31FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (proof0d3 inv fund) (Row314BinaryJoin.fork (r:=4) (p:=8) (Row314BinaryJoin.fork (r:=4) (p:=16) (proof4d5 inv fund) (proof20d5 inv fund)) (Row314BinaryJoin.fork (r:=12) (p:=16) (proof12d5 inv fund) (proof28d5 inv fund)))) (Row314BinaryJoin.fork (r:=2) (p:=4) (proof2d3 inv fund) (Row314BinaryJoin.fork (r:=6) (p:=8) (Row314BinaryJoin.fork (r:=6) (p:=16) (Row314BinaryJoin.fork (r:=6) (p:=32) (Row314BinaryJoin.fork (r:=6) (p:=64) (proof6d7 inv fund) (proof70d7 inv fund)) (proof38d6 inv fund)) (Row314BinaryJoin.fork (r:=22) (p:=32) (Row314BinaryJoin.fork (r:=22) (p:=64) (proof22d7 inv fund) (proof86d7 inv fund)) (proof54d6 inv fund))) (Row314BinaryJoin.fork (r:=14) (p:=16) (Row314BinaryJoin.fork (r:=14) (p:=32) (Row314BinaryJoin.fork (r:=14) (p:=64) (proof14d7 inv fund) (proof78d7 inv fund)) (proof46d6 inv fund)) (Row314BinaryJoin.fork (r:=30) (p:=32) (proof30d6 inv fund) (proof62d6 inv fund)))))) (Row314BinaryJoin.fork (r:=1) (p:=2) (proof1d2 inv fund) (Row314BinaryJoin.fork (r:=3) (p:=4) (Row314BinaryJoin.fork (r:=3) (p:=8) (Row314BinaryJoin.fork (r:=3) (p:=16) (proof3d5 inv fund) (proof19d5 inv fund)) (proof11d4 inv fund)) (Row314BinaryJoin.fork (r:=7) (p:=8) (proof7d4 inv fund) (proof15d4 inv fund)))))
#print axioms all
end CollatzConjecture.Profile31FirstForest

namespace CollatzConjecture.Profile31First
open Profile31FirstForms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  rcases mem with mem|mem|mem|mem|mem|mem
  · exact Profile31FirstStockBook.stock0 mem
  · exact Profile31FirstStockBook.stock1 mem
  · exact Profile31FirstStockBook.stock2 mem
  · exact Profile31FirstStockBook.stock3 mem
  · exact Profile31FirstStockBook.stock4 mem
  · exact Profile31FirstStockBook.stock5 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (3996487893687634+6847565144260608*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock Profile31FirstForest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.Profile31First
