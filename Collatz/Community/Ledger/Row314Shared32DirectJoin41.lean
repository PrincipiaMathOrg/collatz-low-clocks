import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0118
import Collatz.Community.Ledger.Row314Shared32DirectPage0124
import Collatz.Community.Ledger.Row314Shared32DirectPage0143
import Collatz.Community.Ledger.Row314Shared32DirectPage0164
import Collatz.Community.Ledger.Row314Shared32DirectPage0165
import Collatz.Community.Ledger.Row314Shared32DirectPage0210
import Collatz.Community.Ledger.Row314Shared32DirectPage0253
import Collatz.Community.Ledger.Row314Shared32DirectPage0255
import Collatz.Community.Ledger.Row314Shared32DirectPage0302
import Collatz.Community.Ledger.Row314Shared32DirectPage0315
import Collatz.Community.Ledger.Row314Shared32DirectPage0326
import Collatz.Community.Ledger.Row314Shared32DirectPage0480
import Collatz.Community.Ledger.Row314Shared32DirectPage0509
import Collatz.Community.Ledger.Row314Shared32DirectPage0513
import Collatz.Community.Ledger.Row314Shared32DirectPage0533
import Collatz.Community.Ledger.Row314Shared32DirectPage0538
import Collatz.Community.Ledger.Row314Shared32DirectPage0554
import Collatz.Community.Ledger.Row314Shared32DirectPage0564
import Collatz.Community.Ledger.Row314Shared32DirectPage0569
import Collatz.Community.Ledger.Row314Shared32DirectPage0613
import Collatz.Community.Ledger.Row314Shared32DirectPage0648
import Collatz.Community.Ledger.Row314Shared32DirectPage0651
import Collatz.Community.Ledger.Row314Shared32DirectPage0724
import Collatz.Community.Ledger.Row314Shared32DirectPage0778
import Collatz.Community.Ledger.Row314Shared32DirectPage0781
import Collatz.Community.Ledger.Row314Shared32DirectPage0834
import Collatz.Community.Ledger.Row314Shared32DirectPage0880
import Collatz.Community.Ledger.Row314Shared32DirectPage0901
import Collatz.Community.Ledger.Row314Shared32DirectPage0979
import Collatz.Community.Ledger.Row314Shared32DirectPage0995
import Collatz.Community.Ledger.Row314Shared32DirectPage1009
import Collatz.Community.Ledger.Row314Shared32DirectPage1026
import Collatz.Community.Ledger.Row314Shared32DirectPage1041

namespace CollatzConjecture.Row314Shared32DirectJoin41
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector41_2187 : Span 41 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 41 2187
    Row314Shared32DirectPage0124.sector41_6561 Row314Shared32DirectPage0554.sector2228_6561 Row314Shared32DirectPage0651.sector4415_6561
private theorem sector1499_2187 : Span 1499 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1499 2187
    Row314Shared32DirectPage0979.sector1499_6561 Row314Shared32DirectPage0564.sector3686_6561 Row314Shared32DirectPage0569.sector5873_6561
private theorem sector41_729 : Span 41 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 41 729
    sector41_2187 Row314Shared32DirectPage1009.sector770_2187 sector1499_2187
private theorem sector284_2187 : Span 284 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 284 2187
    Row314Shared32DirectPage0613.sector284_6561 Row314Shared32DirectPage0143.sector2471_6561 Row314Shared32DirectPage0533.sector4658_6561
private theorem sector284_729 : Span 284 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 284 729
    sector284_2187 Row314Shared32DirectPage0901.sector1013_2187 Row314Shared32DirectPage0210.sector1742_2187
private theorem sector41_243 : Span 41 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 41 243
    sector41_729 sector284_729 Row314Shared32DirectPage0326.sector527_729
private theorem sector122_729 : Span 122 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 122 729
    Row314Shared32DirectPage0995.sector122_2187 Row314Shared32DirectPage0724.sector851_2187 Row314Shared32DirectPage0538.sector1580_2187
private theorem sector365_729 : Span 365 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 365 729
    Row314Shared32DirectPage0165.sector365_2187 Row314Shared32DirectPage0778.sector1094_2187 Row314Shared32DirectPage0118.sector1823_2187
private theorem sector608_729 : Span 608 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 608 729
    Row314Shared32DirectPage0255.sector608_2187 Row314Shared32DirectPage0509.sector1337_2187 Row314Shared32DirectPage0513.sector2066_2187
private theorem sector122_243 : Span 122 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 122 243
    sector122_729 sector365_729 sector608_729
private theorem sector932_2187 : Span 932 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 932 2187
    Row314Shared32DirectPage0480.sector932_6561 Row314Shared32DirectPage0315.sector3119_6561 Row314Shared32DirectPage1026.sector5306_6561
private theorem sector203_729 : Span 203 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 203 729
    Row314Shared32DirectPage0834.sector203_2187 sector932_2187 Row314Shared32DirectPage0781.sector1661_2187
private theorem sector446_729 : Span 446 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 446 729
    Row314Shared32DirectPage0253.sector446_2187 Row314Shared32DirectPage0302.sector1175_2187 Row314Shared32DirectPage0164.sector1904_2187
private theorem sector689_729 : Span 689 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 689 729
    Row314Shared32DirectPage0648.sector689_2187 Row314Shared32DirectPage1041.sector1418_2187 Row314Shared32DirectPage0880.sector2147_2187
private theorem sector203_243 : Span 203 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 203 243
    sector203_729 sector446_729 sector689_729
theorem sector41_81 : Span 41 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 41 81
    sector41_243 sector122_243 sector203_243
#print axioms sector41_81
end CollatzConjecture.Row314Shared32DirectJoin41
