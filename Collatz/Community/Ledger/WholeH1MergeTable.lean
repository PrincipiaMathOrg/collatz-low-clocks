import Collatz.Community.Ledger.WholeH1MergeRows0
import Collatz.Community.Ledger.WholeH1MergeRows1
import Collatz.Community.Ledger.WholeH1MergeRows2
import Collatz.Community.Ledger.WholeH1MergeRows3
import Collatz.Community.Ledger.WholeH1MergeRows4
import Collatz.Community.Ledger.WholeH1MergeRows5
import Collatz.Community.Ledger.WholeH1MergeRows6
import Collatz.Community.Ledger.WholeH1MergeRows7

/-!
# Every whole-H1 16-bit prefix contains a merged cylinder and a cheap 2349-bit zero child

Part `lean-6e7d5babff67`, claim (2) of n-4c4814bfe2, on the whole original row
`B(q) = WalletWholeH1.b q = 82 + 576 q` (parent `h = 2 q`).

For **every** `q`-prefix `i < 2^16`:
* `cylinder`: a class `q ≡ c (mod 2^K)`, `c ≡ i (mod 2^16)`, `24 ≤ K ≤ 240`, on which both
  physical arms `B`, `9B - 1` merge at the common clock `K + 6`
  (`OriginalPaidRayResidual.Merged`), hence `paid_not_source`: `Row314CommonRank.Paid W h`
  for every weight `W` and `¬ Row314BinaryOutside.Source L h` for every `L`, at `h = 2 q`;
* `stride`: the same along any odd progression `q = i + 2^16 (seed + s t)` inside the prefix;
* `physical`: a class `q = q0 + 2^2349 n` (`q0 ≡ i mod 2^16`, least member included) on which
  both arms equal one `w > 0` at raw clock 2355 with `WalletSuffixKernel.M * w < B`.

The 65,536-row table is replayed by the kernel in `WholeH1MergeRows0..7`.
-/

namespace CollatzConjecture.WholeH1MergeTable

open WholeH1MergeCore
open WalletWholeH1 (b)

theorem good (i : ℕ) (hi : i < 65536) : Good i := by
  by_cases h0 : i < 8192
  · exact WholeH1MergeRows0.good i (by omega) h0
  by_cases h1 : i < 16384
  · exact WholeH1MergeRows1.good i (by omega) h1
  by_cases h2 : i < 24576
  · exact WholeH1MergeRows2.good i (by omega) h2
  by_cases h3 : i < 32768
  · exact WholeH1MergeRows3.good i (by omega) h3
  by_cases h4 : i < 40960
  · exact WholeH1MergeRows4.good i (by omega) h4
  by_cases h5 : i < 49152
  · exact WholeH1MergeRows5.good i (by omega) h5
  by_cases h6 : i < 57344
  · exact WholeH1MergeRows6.good i (by omega) h6
  exact WholeH1MergeRows7.good i (by omega) hi

theorem cylinder (i : ℕ) (hi : i < 65536) : ∃ c K, 24 ≤ K ∧ K ≤ 240 ∧ c < 2 ^ K ∧ c % 65536 = i ∧
    ∀ m, OriginalPaidRayResidual.Merged (b (c + 2 ^ K * m)) :=
  good_cylinder (good i hi)

theorem stride (i : ℕ) (hi : i < 65536) (seed s : ℕ) (hs : Odd s) :
    ∃ K ≤ 240, ∃ r < 2 ^ (K - 16), ∀ n,
      OriginalPaidRayResidual.Merged (b (i + 65536 * (seed + s * (r + 2 ^ (K - 16) * n)))) :=
  good_stride (good i hi) hi seed s hs

theorem paid_not_source (i : ℕ) (hi : i < 65536) : ∃ c K, K ≤ 240 ∧ c % 65536 = i ∧ ∀ m W L,
    Row314CommonRank.Paid W (2 * (c + 2 ^ K * m)) ∧
      ¬ Row314BinaryOutside.Source L (2 * (c + 2 ^ K * m)) :=
  good_paid (good i hi)

theorem physical (i : ℕ) (hi : i < 65536) : ∃ q0, q0 % 65536 = i ∧ ∀ n, ∃ w, 0 < w ∧
    WalletSuffixKernel.M * w < b (q0 + 2 ^ 2349 * n) ∧
    shortcutStep^[2355] (b (q0 + 2 ^ 2349 * n)) = w ∧
    shortcutStep^[2355] (9 * b (q0 + 2 ^ 2349 * n) - 1) = w :=
  good_physical (good i hi)

#print axioms cylinder
#print axioms stride
#print axioms paid_not_source
#print axioms physical

end CollatzConjecture.WholeH1MergeTable
