import Collatz.Community.Ledger.FailedCofactorTableBatch00
import Collatz.Community.Ledger.FailedCofactorTableBatch01
import Collatz.Community.Ledger.FailedCofactorTableBatch02
import Collatz.Community.Ledger.FailedCofactorTableBatch03
import Collatz.Community.Ledger.FailedCofactorTableBatch04
import Collatz.Community.Ledger.FailedCofactorTableBatch05
import Collatz.Community.Ledger.FailedCofactorTableBatch06
import Collatz.Community.Ledger.FailedCofactorTableBatch07
import Collatz.Community.Ledger.FailedCofactorTableBatch08
import Collatz.Community.Ledger.FailedCofactorTableBatch09

/-!
# The two native request rays on the held alternate-purchase chart

The imported plain Lean batches exhaust the canonical chunk indices.
-/
namespace CollatzConjecture.FailedCofactorTableScan
open TriplingOneFamilySparseRequests (RequestRay parent)

private theorem indexed (i : Nat) (hi : i < 295) : checkChunk i=true := by
  by_cases h0 : i < 32
  · exact batch_00 i (by omega) h0
  by_cases h1 : i < 64
  · exact batch_01 i (by omega) h1
  by_cases h2 : i < 96
  · exact batch_02 i (by omega) h2
  by_cases h3 : i < 128
  · exact batch_03 i (by omega) h3
  by_cases h4 : i < 160
  · exact batch_04 i (by omega) h4
  by_cases h5 : i < 192
  · exact batch_05 i (by omega) h5
  by_cases h6 : i < 224
  · exact batch_06 i (by omega) h6
  by_cases h7 : i < 256
  · exact batch_07 i (by omega) h7
  by_cases h8 : i < 288
  · exact batch_08 i (by omega) h8
  exact batch_09 i (by omega) hi

/-- Only the two literal native requests can meet the target chart. -/
theorem target_rays {r : RequestRay} (mem : r ∈ TriplingMersenneSupport.paperRequests) {k t : Nat}
    (eq : parent r k = 47019283786+61917364224*t) :
    r = ⟨615,576,154,144⟩ ∨ r = ⟨12799,6912,136522,73728⟩ :=
  target_rays_of_indexed indexed mem eq

#print axioms target_rays

end CollatzConjecture.FailedCofactorTableScan
