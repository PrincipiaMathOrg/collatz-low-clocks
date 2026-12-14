import Collatz.Community.Ledger.Profile571FirstTariff0
import Collatz.Community.Ledger.Profile571FirstTariff1
import Collatz.Community.Ledger.Profile571FirstPage0
namespace CollatzConjecture.Profile571FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (Row314BinaryJoin.fork (r:=0) (p:=8) (Row314BinaryJoin.fork (r:=0) (p:=16) (proof0d5 inv fund) (proof16d5 inv fund)) (Row314BinaryJoin.fork (r:=8) (p:=16) (Row314BinaryJoin.fork (r:=8) (p:=32) (proof8d6 inv fund) (proof40d6 inv fund)) (proof24d5 inv fund))) (Row314BinaryJoin.fork (r:=4) (p:=8) (proof4d4 inv fund) (proof12d4 inv fund))) (Row314BinaryJoin.fork (r:=2) (p:=4) (Row314BinaryJoin.fork (r:=2) (p:=8) (Row314BinaryJoin.fork (r:=2) (p:=16) (proof2d5 inv fund) (proof18d5 inv fund)) (proof10d4 inv fund)) (proof6d3 inv fund))) (Row314BinaryJoin.fork (r:=1) (p:=2) (proof1d2 inv fund) (Row314BinaryJoin.fork (r:=3) (p:=4) (Row314BinaryJoin.fork (r:=3) (p:=8) (proof3d4 inv fund) (proof11d4 inv fund)) (Row314BinaryJoin.fork (r:=7) (p:=8) (proof7d4 inv fund) (Row314BinaryJoin.fork (r:=15) (p:=16) (proof15d5 inv fund) (proof31d5 inv fund))))))
#print axioms all
end CollatzConjecture.Profile571FirstForest

namespace CollatzConjecture.Profile571First
open Profile571FirstForms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  rcases mem with mem|mem|mem|mem|mem|mem
  · exact Profile571FirstStockBook.stock0 mem
  · exact Profile571FirstStockBook.stock1 mem
  · exact Profile571FirstStockBook.stock2 mem
  · exact Profile571FirstStockBook.stock3 mem
  · exact Profile571FirstStockBook.stock4 mem
  · exact Profile571FirstStockBook.stock5 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (2474806750518610+20542695432781824*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock Profile571FirstForest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.Profile571First
