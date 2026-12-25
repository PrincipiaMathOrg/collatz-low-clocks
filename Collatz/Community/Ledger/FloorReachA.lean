import Mathlib
import Collatz.Community.Ledger.FloorReach

/-! Kernel check: every `n` in `[1, 6601)` reaches `1` within 200 shortcut steps. -/

namespace CollatzConjecture.FloorReachA

open CollatzConjecture.FloorReach

set_option maxRecDepth 100000 in
theorem c0 : allR 200 1 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c1 : allR 200 601 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c2 : allR 200 1201 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3 : allR 200 1801 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4 : allR 200 2401 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c5 : allR 200 3001 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c6 : allR 200 3601 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c7 : allR 200 4201 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c8 : allR 200 4801 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c9 : allR 200 5401 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c10 : allR 200 6001 600 = true := by decide +kernel

end CollatzConjecture.FloorReachA
