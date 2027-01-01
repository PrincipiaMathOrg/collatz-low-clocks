import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0107
import Collatz.Community.Ledger.Row314Shared32DirectPage0124
import Collatz.Community.Ledger.Row314Shared32DirectPage0128
import Collatz.Community.Ledger.Row314Shared32DirectPage0130
import Collatz.Community.Ledger.Row314Shared32DirectPage0142
import Collatz.Community.Ledger.Row314Shared32DirectPage0310
import Collatz.Community.Ledger.Row314Shared32DirectPage0337
import Collatz.Community.Ledger.Row314Shared32DirectPage0352
import Collatz.Community.Ledger.Row314Shared32DirectPage0425
import Collatz.Community.Ledger.Row314Shared32DirectPage0501
import Collatz.Community.Ledger.Row314Shared32DirectPage0519
import Collatz.Community.Ledger.Row314Shared32DirectPage0563
import Collatz.Community.Ledger.Row314Shared32DirectPage0571
import Collatz.Community.Ledger.Row314Shared32DirectPage0628
import Collatz.Community.Ledger.Row314Shared32DirectPage0644
import Collatz.Community.Ledger.Row314Shared32DirectPage0652
import Collatz.Community.Ledger.Row314Shared32DirectPage0659
import Collatz.Community.Ledger.Row314Shared32DirectPage0690
import Collatz.Community.Ledger.Row314Shared32DirectPage0754
import Collatz.Community.Ledger.Row314Shared32DirectPage0770
import Collatz.Community.Ledger.Row314Shared32DirectPage0813
import Collatz.Community.Ledger.Row314Shared32DirectPage0817
import Collatz.Community.Ledger.Row314Shared32DirectPage0819
import Collatz.Community.Ledger.Row314Shared32DirectPage0837
import Collatz.Community.Ledger.Row314Shared32DirectPage0845
import Collatz.Community.Ledger.Row314Shared32DirectPage0849
import Collatz.Community.Ledger.Row314Shared32DirectPage0853
import Collatz.Community.Ledger.Row314Shared32DirectPage0914
import Collatz.Community.Ledger.Row314Shared32DirectPage0920
import Collatz.Community.Ledger.Row314Shared32DirectPage0924
import Collatz.Community.Ledger.Row314Shared32DirectPage0956

namespace CollatzConjecture.Row314Shared32DirectJoin65
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector65_729 : Span 65 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 65 729
    Row314Shared32DirectPage0914.sector65_2187 Row314Shared32DirectPage0754.sector794_2187 Row314Shared32DirectPage0644.sector1523_2187
private theorem sector308_729 : Span 308 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 308 729
    Row314Shared32DirectPage0770.sector308_2187 Row314Shared32DirectPage0956.sector1037_2187 Row314Shared32DirectPage0425.sector1766_2187
private theorem sector65_243 : Span 65 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 65 243
    sector65_729 sector308_729 Row314Shared32DirectPage0652.sector551_729
private theorem sector1604_2187 : Span 1604 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1604 2187
    Row314Shared32DirectPage0107.sector1604_6561 Row314Shared32DirectPage0813.sector3791_6561 Row314Shared32DirectPage0310.sector5978_6561
private theorem sector146_729 : Span 146 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 146 729
    Row314Shared32DirectPage0837.sector146_2187 Row314Shared32DirectPage0628.sector875_2187 sector1604_2187
private theorem sector389_2187 : Span 389 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 389 2187
    Row314Shared32DirectPage0849.sector389_6561 Row314Shared32DirectPage0519.sector2576_6561 Row314Shared32DirectPage0659.sector4763_6561
private theorem sector389_729 : Span 389 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 389 729
    sector389_2187 Row314Shared32DirectPage0817.sector1118_2187 Row314Shared32DirectPage0924.sector1847_2187
private theorem sector632_729 : Span 632 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 632 729
    Row314Shared32DirectPage0128.sector632_2187 Row314Shared32DirectPage0819.sector1361_2187 Row314Shared32DirectPage0130.sector2090_2187
private theorem sector146_243 : Span 146 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 146 243
    sector146_729 sector389_729 sector632_729
private theorem sector1685_2187 : Span 1685 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1685 2187
    Row314Shared32DirectPage0920.sector1685_6561 Row314Shared32DirectPage0571.sector3872_6561 Row314Shared32DirectPage0690.sector6059_6561
private theorem sector227_729 : Span 227 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 227 729
    Row314Shared32DirectPage0563.sector227_2187 Row314Shared32DirectPage0845.sector956_2187 sector1685_2187
private theorem sector1199_2187 : Span 1199 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1199 2187
    Row314Shared32DirectPage0501.sector1199_6561 Row314Shared32DirectPage0142.sector3386_6561 Row314Shared32DirectPage0337.sector5573_6561
private theorem sector470_729 : Span 470 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 470 729
    Row314Shared32DirectPage0352.sector470_2187 sector1199_2187 Row314Shared32DirectPage0853.sector1928_2187
private theorem sector227_243 : Span 227 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 227 243
    sector227_729 sector470_729 Row314Shared32DirectPage0124.sector713_729
theorem sector65_81 : Span 65 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 65 81
    sector65_243 sector146_243 sector227_243
#print axioms sector65_81
end CollatzConjecture.Row314Shared32DirectJoin65
