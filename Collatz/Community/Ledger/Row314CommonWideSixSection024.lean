import Collatz.Community.Ledger.Row314CommonTernaryUnion
import Collatz.Community.Ledger.Row314CommonWideSixSource
import Collatz.Community.Ledger.Row314CommonWindowSection024
import Collatz.Community.Ledger.Row314Raw53WideSixPage069

namespace CollatzConjecture.Row314CommonWideSixSection024
open Row314CommonRawCountedSource (Book)
open Row314CommonTernaryCounting (shape volume)
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

def wide : Book 24 81 :=
(.fork (.fork (.fork (.fork (.fork .gap .gap (.fork (.fork (.fork .gap .gap (.fork .gap (.fork .gap (.fork (.full (Row314CommonWideSixSource.slot Row314Raw53WideSixPage069.charts Row314Raw53WideSixPage069.verified ⟨1, by decide +kernel⟩ 2493204 14348907 3653631 11387 rfl (by decide +kernel))) .gap .gap) .gap) .gap)) .gap .gap) .gap .gap)) .gap .gap) .gap .gap) .gap .gap) .gap .gap)

def combined : Book 24 81 := Row314CommonTernaryUnion.join 11 Row314CommonWindowSection024.combined wide

theorem wide_size : volume 11 (shape wide) = 1 := by decide +kernel
theorem combined_size : volume 11 (shape combined) = 570 := by decide +kernel

end CollatzConjecture.Row314CommonWideSixSection024
#print axioms CollatzConjecture.Row314CommonWideSixSection024.wide_size
#print axioms CollatzConjecture.Row314CommonWideSixSection024.combined_size
