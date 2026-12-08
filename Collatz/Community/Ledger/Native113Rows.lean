import Collatz.Community.Ledger.Cap169ProfileCore

/-! Smaller113 native integration of C4's public115 argument.
Original row, profile, physical-growth, marked-population, lattice and
cycle authors retain all mathematical/source credit. GPT-6.1-Sol.
Only dependency selection and exact data regeneration are new here.
Frozen smaller certificate SHA256: 245e5bc1dd3cd77abd9fdc178f3074a00b0112d6ec5ff20ddbf5bb30cf17e023.
No native or mathematical count claim until the final source passes.
-/
namespace CollatzConjecture.Native113
def knownRows : List Cap169Profile.Row := [(2,76,84),(2,85,91),(2,220,226),(2,354,362),(2,570,577),(3,134,144)]
theorem rows_count : knownRows.length=6 := by decide
#print axioms rows_count
end CollatzConjecture.Native113
