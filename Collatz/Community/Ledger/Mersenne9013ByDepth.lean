import Mathlib
import Collatz.Community.Ledger.Mersenne9013SignedForest

/-!
# Row 9013 signed forest: `byDepth k` for `1 ≤ k ≤ 15` (n-ec0b39c272, n-c0bca94b4a)

Kernel evaluation of the landed screen `Mersenne9013Forest.byDepth`: every depth `1 ≤ k ≤ 15`
is empty except `k = 10`, which holds only the realized shallow candidate `(10, 23, 8802998)`.
Mathematics: @JulianJuan (n-ec0b39c272); screen: `Mersenne9013SignedForest`.
-/

namespace CollatzConjecture.Mersenne9013ByDepth
open Mersenne9013Forest
set_option maxRecDepth 200000

theorem byDepth_1 : byDepth 1 = [] := by decide +kernel

theorem byDepth_2 : byDepth 2 = [] := by decide +kernel

theorem byDepth_3 : byDepth 3 = [] := by decide +kernel

theorem byDepth_4 : byDepth 4 = [] := by decide +kernel

theorem byDepth_5 : byDepth 5 = [] := by decide +kernel

theorem byDepth_6 : byDepth 6 = [] := by decide +kernel

theorem byDepth_7 : byDepth 7 = [] := by decide +kernel

theorem byDepth_8 : byDepth 8 = [] := by decide +kernel

theorem byDepth_9 : byDepth 9 = [] := by decide +kernel

theorem byDepth_10 : byDepth 10 = [(10, 23, 8802998)] := by decide +kernel

theorem byDepth_11 : byDepth 11 = [] := by decide +kernel

theorem byDepth_12 : byDepth 12 = [] := by decide +kernel

theorem byDepth_13 : byDepth 13 = [] := by decide +kernel

theorem byDepth_14 : byDepth 14 = [] := by decide +kernel

theorem byDepth_15 : byDepth 15 = [] := by decide +kernel

end CollatzConjecture.Mersenne9013ByDepth
