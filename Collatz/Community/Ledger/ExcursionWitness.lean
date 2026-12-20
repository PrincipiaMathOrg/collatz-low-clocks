import Collatz.Ledger.MixedResiduesMore

namespace ExcursionWitness

open CollatzConjecture

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Mersenne S-point B = 411686218 (k = 2858932 = 436 + 512*5583):
    peak 237318849425546 at step 114, gain > 19 bits since
    peak > 2^19 * B, and reaches 1 at step 311. -/
theorem excursion_witness :
    shortcutStep^[114] 411686218 = 237318849425546 ∧
    2 ^ 19 * 411686218 < 237318849425546 ∧
    shortcutStep^[311] 411686218 = 1 := by
  decide

#print axioms excursion_witness

end ExcursionWitness
