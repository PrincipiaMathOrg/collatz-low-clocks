import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilySparse15280Owner

namespace CollatzConjecture.OneFamilySparseFiveShellsResidual

open OneFamilySparseFourShellsPaths (buyer8554 buyer8785 buyer9466 buyer9469)
open HeightOneSparseJacobiOriginal (Accepts)

/-- The five complete progressions use the natural parameter of the original buyer. -/
def Hits (c : ℕ) : Prop :=
  (∃ j : ℕ, c = buyer8554 (3657232 + 4782969*j)) ∨
  (∃ j : ℕ, c = buyer8785 (11688846 + 14348907*j)) ∨
  (∃ j : ℕ, c = buyer9466 (12591 + 59049*j)) ∨
  (∃ j : ℕ, c = buyer9469 (529210 + 531441*j)) ∨
  ∃ j : ℕ, c = OneFamilySparse15280.buyer (465939 + 531441*j)

/-- The five literal charge coefficients are all read at the original physical degree c. -/
def Accepted (c : ℕ) : Prop :=
  Accepts c (buyer8554 3657232) (2^20 * 3^20) ∨
  Accepts c (buyer8785 11688846) (2^21 * 3^20) ∨
  Accepts c (buyer9466 12591) (2^25 * 3^14) ∨
  Accepts c (buyer9469 529210) (2^25 * 3^16) ∨
  Accepts c (OneFamilySparse15280.buyer 465939) (2^18 * 3^20)

theorem accepted_iff (c : ℕ) : Accepted c ↔ Hits c := by
  simp only [Accepted, Hits, HeightOneSparseJacobiOriginal.actual_membership,
    buyer8554, buyer8785, buyer9466, buyer9469, OneFamilySparse15280.buyer,
    Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  <;> rfl

#print axioms accepted_iff
end CollatzConjecture.OneFamilySparseFiveShellsResidual
