import Collatz.Community.Ledger.OneFamilySparsePairChargeTable

namespace CollatzConjecture.OneFamilySparsePairChargePacked
open OneFamilySparsePairChargeTable (Reading)

/-- The bit widths are 15, 49, 6, 5, 5, 30, 26 and 26 in the field order of Reading. -/
def readOne (n : ℕ) : Reading :=
  ⟨n%2^15, (n>>>15)%2^49, (n>>>64)%2^6, (n>>>70)%2^5,
   (n>>>75)%2^5, (n>>>80)%2^30, (n>>>110)%2^26, (n>>>136)%2^26⟩

def readMany : ℕ → ℕ → List Reading
  | 0, _ => []
  | k+1, n => readOne n :: readMany k (n>>>162)

@[simp] theorem readMany_length (k n : ℕ) : (readMany k n).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [readMany,ih]

end CollatzConjecture.OneFamilySparsePairChargePacked
