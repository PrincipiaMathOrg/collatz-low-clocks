-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone.
import Collatz.Community.Ledger.R201ReceiptsPart1
import Collatz.Community.Ledger.R201ReceiptsPart2
import Collatz.Community.Ledger.R201ReceiptsPart3
import Collatz.Community.Ledger.R201ReceiptsPart4
import Collatz.Community.Ledger.R201ReceiptsPart5
import Collatz.Community.Ledger.R201ReceiptsPart6
import Collatz.Community.Ledger.R201ReceiptsPart7
import Collatz.Community.Ledger.R201ReceiptsPart8

namespace CollatzConjecture.R201Receipts
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

/-- hfloor discharged: every R=201 helper value is Floor LowDonors. -/
theorem hfloor : ∀ f ∈ R201Forest.helpers, ∀ z,
    Floor LowDonors (R201Forest.eval f z) := by
  intro f hf z
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp hf
  rw [R201Forest.helpers_length] at hi
  by_cases h1 : i < 324
  · exact hfloor_part1 f (mem_take_drop (by rw [R201Forest.helpers_length]; omega) hfi (by omega) (by omega)) z
  ·
    by_cases h2 : i < 648
    · exact hfloor_part2 f (mem_take_drop (by rw [R201Forest.helpers_length]; omega) hfi (by omega) (by omega)) z
    ·
      by_cases h3 : i < 972
      · exact hfloor_part3 f (mem_take_drop (by rw [R201Forest.helpers_length]; omega) hfi (by omega) (by omega)) z
      ·
        by_cases h4 : i < 1296
        · exact hfloor_part4 f (mem_take_drop (by rw [R201Forest.helpers_length]; omega) hfi (by omega) (by omega)) z
        ·
          by_cases h5 : i < 1620
          · exact hfloor_part5 f (mem_take_drop (by rw [R201Forest.helpers_length]; omega) hfi (by omega) (by omega)) z
          ·
            by_cases h6 : i < 1944
            · exact hfloor_part6 f (mem_take_drop (by rw [R201Forest.helpers_length]; omega) hfi (by omega) (by omega)) z
            ·
              by_cases h7 : i < 2268
              · exact hfloor_part7 f (mem_take_drop (by rw [R201Forest.helpers_length]; omega) hfi (by omega) (by omega)) z
              ·
                exact hfloor_part8 f (mem_take_drop (by rw [R201Forest.helpers_length]; omega) hfi (by omega) (by omega)) z

#print axioms hfloor
end CollatzConjecture.R201Receipts
