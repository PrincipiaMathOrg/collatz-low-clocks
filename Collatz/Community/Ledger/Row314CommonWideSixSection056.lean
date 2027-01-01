import Collatz.Community.Ledger.Row314CommonTernaryUnion
import Collatz.Community.Ledger.Row314CommonWideSixSource
import Collatz.Community.Ledger.Row314CommonWindowSection056
import Collatz.Community.Ledger.Row314Raw53WideSixPage128

namespace CollatzConjecture.Row314CommonWideSixSection056
open Row314CommonRawCountedSource (Book)
open Row314CommonTernaryCounting (shape volume)
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

def wide : Book 56 81 :=
(.fork .gap .gap (.fork .gap .gap (.fork .gap (.fork .gap .gap (.fork .gap (.fork (.fork .gap (.fork .gap .gap (.fork .gap (.fork .gap .gap (.full (Row314CommonWideSixSource.slot Row314Raw53WideSixPage128.charts Row314Raw53WideSixPage128.verified ⟨63, by decide +kernel⟩ 4145798 4782969 2503979 56805 rfl (by decide +kernel)))) .gap)) .gap) .gap .gap) .gap)) .gap)))

def combined : Book 56 81 := Row314CommonTernaryUnion.join 11 Row314CommonWindowSection056.combined wide

theorem wide_size : volume 11 (shape wide) = 3 := by decide +kernel
theorem combined_size : volume 11 (shape combined) = 3351 := by decide +kernel

end CollatzConjecture.Row314CommonWideSixSection056
#print axioms CollatzConjecture.Row314CommonWideSixSection056.wide_size
#print axioms CollatzConjecture.Row314CommonWideSixSection056.combined_size
