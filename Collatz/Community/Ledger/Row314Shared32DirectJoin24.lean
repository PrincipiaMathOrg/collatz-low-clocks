import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0004
import Collatz.Community.Ledger.Row314Shared32DirectPage0134
import Collatz.Community.Ledger.Row314Shared32DirectPage0135
import Collatz.Community.Ledger.Row314Shared32DirectPage0178
import Collatz.Community.Ledger.Row314Shared32DirectPage0189
import Collatz.Community.Ledger.Row314Shared32DirectPage0212
import Collatz.Community.Ledger.Row314Shared32DirectPage0259
import Collatz.Community.Ledger.Row314Shared32DirectPage0278
import Collatz.Community.Ledger.Row314Shared32DirectPage0290
import Collatz.Community.Ledger.Row314Shared32DirectPage0361
import Collatz.Community.Ledger.Row314Shared32DirectPage0364
import Collatz.Community.Ledger.Row314Shared32DirectPage0365
import Collatz.Community.Ledger.Row314Shared32DirectPage0420
import Collatz.Community.Ledger.Row314Shared32DirectPage0428
import Collatz.Community.Ledger.Row314Shared32DirectPage0460
import Collatz.Community.Ledger.Row314Shared32DirectPage0487
import Collatz.Community.Ledger.Row314Shared32DirectPage0504
import Collatz.Community.Ledger.Row314Shared32DirectPage0525
import Collatz.Community.Ledger.Row314Shared32DirectPage0572
import Collatz.Community.Ledger.Row314Shared32DirectPage0573
import Collatz.Community.Ledger.Row314Shared32DirectPage0580
import Collatz.Community.Ledger.Row314Shared32DirectPage0585
import Collatz.Community.Ledger.Row314Shared32DirectPage0773
import Collatz.Community.Ledger.Row314Shared32DirectPage0787
import Collatz.Community.Ledger.Row314Shared32DirectPage0812
import Collatz.Community.Ledger.Row314Shared32DirectPage0814
import Collatz.Community.Ledger.Row314Shared32DirectPage0832
import Collatz.Community.Ledger.Row314Shared32DirectPage0909
import Collatz.Community.Ledger.Row314Shared32DirectPage0930

namespace CollatzConjecture.Row314Shared32DirectJoin24
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector24_729 : Span 24 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 24 729
    Row314Shared32DirectPage0787.sector24_2187 Row314Shared32DirectPage0585.sector753_2187 Row314Shared32DirectPage0930.sector1482_2187
private theorem sector267_729 : Span 267 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 267 729
    Row314Shared32DirectPage0135.sector267_2187 Row314Shared32DirectPage0290.sector996_2187 Row314Shared32DirectPage0773.sector1725_2187
private theorem sector510_729 : Span 510 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 510 729
    Row314Shared32DirectPage0004.sector510_2187 Row314Shared32DirectPage0428.sector1239_2187 Row314Shared32DirectPage0178.sector1968_2187
private theorem sector24_243 : Span 24 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 24 243
    sector24_729 sector267_729 sector510_729
private theorem sector834_2187 : Span 834 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 834 2187
    Row314Shared32DirectPage0365.sector834_6561 Row314Shared32DirectPage0572.sector3021_6561 Row314Shared32DirectPage0812.sector5208_6561
private theorem sector105_729 : Span 105 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 105 729
    Row314Shared32DirectPage0364.sector105_2187 sector834_2187 Row314Shared32DirectPage0487.sector1563_2187
private theorem sector348_729 : Span 348 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 348 729
    Row314Shared32DirectPage0573.sector348_2187 Row314Shared32DirectPage0832.sector1077_2187 Row314Shared32DirectPage0525.sector1806_2187
private theorem sector591_729 : Span 591 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 591 729
    Row314Shared32DirectPage0504.sector591_2187 Row314Shared32DirectPage0580.sector1320_2187 Row314Shared32DirectPage0278.sector2049_2187
private theorem sector105_243 : Span 105 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 105 243
    sector105_729 sector348_729 sector591_729
private theorem sector186_729 : Span 186 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 186 729
    Row314Shared32DirectPage0134.sector186_2187 Row314Shared32DirectPage0460.sector915_2187 Row314Shared32DirectPage0189.sector1644_2187
private theorem sector429_2187 : Span 429 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 429 2187
    Row314Shared32DirectPage0361.sector429_6561 Row314Shared32DirectPage0420.sector2616_6561 Row314Shared32DirectPage0814.sector4803_6561
private theorem sector429_729 : Span 429 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 429 729
    sector429_2187 Row314Shared32DirectPage0259.sector1158_2187 Row314Shared32DirectPage0460.sector1887_2187
private theorem sector672_729 : Span 672 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 672 729
    Row314Shared32DirectPage0773.sector672_2187 Row314Shared32DirectPage0212.sector1401_2187 Row314Shared32DirectPage0909.sector2130_2187
private theorem sector186_243 : Span 186 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 186 243
    sector186_729 sector429_729 sector672_729
theorem sector24_81 : Span 24 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 24 81
    sector24_243 sector105_243 sector186_243
#print axioms sector24_81
end CollatzConjecture.Row314Shared32DirectJoin24
