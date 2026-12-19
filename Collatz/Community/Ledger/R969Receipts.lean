-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone.
import Collatz.Community.Ledger.R969ReceiptsPart1
import Collatz.Community.Ledger.R969ReceiptsPart2
import Collatz.Community.Ledger.R969ReceiptsPart3
import Collatz.Community.Ledger.R969ReceiptsPart4

namespace CollatzConjecture.R969Receipts
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

/-- hfloor discharged: every R=969 helper value is Floor LowDonors. -/
theorem hfloor : ∀ f ∈ R969Forest.helpers, ∀ z,
    Floor LowDonors (R969Forest.eval f z) := by
  intro f hf z
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp hf
  rw [R969Forest.helpers_length] at hi
  by_cases h1 : i < 292
  · exact hfloor_part1 f
      (mem_take_drop (by rw [R969Forest.helpers_length]; omega) hfi
        (by omega) (by omega)) z
  · by_cases h2 : i < 584
    · exact hfloor_part2 f
        (mem_take_drop (by rw [R969Forest.helpers_length]; omega) hfi
          (by omega) (by omega)) z
    · by_cases h3 : i < 876
      · exact hfloor_part3 f
          (mem_take_drop (by rw [R969Forest.helpers_length]; omega) hfi
            (by omega) (by omega)) z
      · exact hfloor_part4 f
          (mem_take_drop (by rw [R969Forest.helpers_length]; omega) hfi
            (by omega) (by omega)) z

#print axioms hfloor
end CollatzConjecture.R969Receipts
