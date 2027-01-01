import Collatz.Community.Ledger.Profile112FirstTariff0
import Collatz.Community.Ledger.Profile112FirstTariff1
import Collatz.Community.Ledger.Profile112FirstTariff2
import Collatz.Community.Ledger.Profile112FirstPage0
namespace CollatzConjecture.Profile112FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (Row314BinaryJoin.fork (r:=0) (p:=8) (proof0d4 inv fund) (Row314BinaryJoin.fork (r:=8) (p:=16) (proof8d5 inv fund) (proof24d5 inv fund))) (proof4d3 inv fund)) (Row314BinaryJoin.fork (r:=2) (p:=4) (Row314BinaryJoin.fork (r:=2) (p:=8) (proof2d4 inv fund) (Row314BinaryJoin.fork (r:=10) (p:=16) (proof10d5 inv fund) (proof26d5 inv fund))) (Row314BinaryJoin.fork (r:=6) (p:=8) (Row314BinaryJoin.fork (r:=6) (p:=16) (proof6d5 inv fund) (proof22d5 inv fund)) (proof14d4 inv fund)))) (Row314BinaryJoin.fork (r:=1) (p:=2) (Row314BinaryJoin.fork (r:=1) (p:=4) (Row314BinaryJoin.fork (r:=1) (p:=8) (Row314BinaryJoin.fork (r:=1) (p:=16) (Row314BinaryJoin.fork (r:=1) (p:=32) (Row314BinaryJoin.fork (r:=1) (p:=64) (proof1d7 inv fund) (proof65d7 inv fund)) (proof33d6 inv fund)) (Row314BinaryJoin.fork (r:=17) (p:=32) (proof17d6 inv fund) (Row314BinaryJoin.fork (r:=49) (p:=64) (proof49d7 inv fund) (Row314BinaryJoin.fork (r:=113) (p:=128) (proof113d8 inv fund) (proof241d8 inv fund))))) (Row314BinaryJoin.fork (r:=9) (p:=16) (Row314BinaryJoin.fork (r:=9) (p:=32) (Row314BinaryJoin.fork (r:=9) (p:=64) (proof9d7 inv fund) (proof73d7 inv fund)) (Row314BinaryJoin.fork (r:=41) (p:=64) (proof41d7 inv fund) (proof105d7 inv fund))) (Row314BinaryJoin.fork (r:=25) (p:=32) (proof25d6 inv fund) (Row314BinaryJoin.fork (r:=57) (p:=64) (proof57d7 inv fund) (Row314BinaryJoin.fork (r:=121) (p:=128) (proof121d8 inv fund) (proof249d8 inv fund)))))) (Row314BinaryJoin.fork (r:=5) (p:=8) (Row314BinaryJoin.fork (r:=5) (p:=16) (proof5d5 inv fund) (proof21d5 inv fund)) (Row314BinaryJoin.fork (r:=13) (p:=16) (proof13d5 inv fund) (proof29d5 inv fund)))) (Row314BinaryJoin.fork (r:=3) (p:=4) (proof3d3 inv fund) (Row314BinaryJoin.fork (r:=7) (p:=8) (Row314BinaryJoin.fork (r:=7) (p:=16) (Row314BinaryJoin.fork (r:=7) (p:=32) (proof7d6 inv fund) (Row314BinaryJoin.fork (r:=39) (p:=64) (proof39d7 inv fund) (proof103d7 inv fund))) (proof23d5 inv fund)) (proof15d4 inv fund)))))
#print axioms all
end CollatzConjecture.Profile112FirstForest

namespace CollatzConjecture.Profile112First
open Profile112FirstForms (buyer pool forms)
theorem stock {f : NativeUpperPathAPI.Form} (mem : f∈forms) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at mem
  rcases mem with mem|mem|mem|mem|mem|mem|mem|mem|mem|mem|mem
  · exact Profile112FirstStockBook.stock0 mem
  · exact Profile112FirstStockBook.stock1 mem
  · exact Profile112FirstStockBook.stock2 mem
  · exact Profile112FirstStockBook.stock3 mem
  · exact Profile112FirstStockBook.stock4 mem
  · exact Profile112FirstStockBook.stock5 mem
  · exact Profile112FirstStockBook.stock6 mem
  · exact Profile112FirstStockBook.stock7 mem
  · exact Profile112FirstStockBook.stock8 mem
  · exact Profile112FirstStockBook.stock9 mem
  · exact Profile112FirstStockBook.stock10 mem
theorem paid (z : ℕ) : NativeProfileFlow.Supported (1713966178934098+6847565144260608*z) :=
  NativeProfileFlow.assemble (fs:=forms) (b:=buyer) (by decide +kernel) stock Profile112FirstForest.all z
#print axioms stock
#print axioms paid
end CollatzConjecture.Profile112First
