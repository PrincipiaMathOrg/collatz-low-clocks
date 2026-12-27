import Collatz.Community.Ledger.Row314Exact30SharedSourceReplay
import Collatz.Community.Ledger.Row314Exact30ByteControls

namespace CollatzConjecture.Row314Exact30SharedSourceBench

set_option profiler true in
set_option profiler.threshold 0 in
theorem contacts : Row314Exact30ByteControls.controls.all Row314Exact30SharedSourceReplay.check = true := by
  decide +kernel

#print axioms contacts
end CollatzConjecture.Row314Exact30SharedSourceBench
