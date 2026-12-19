import Collatz.Community.Ledger.Row314WideBatchFrontier

/-! # Batch callers off the Risk row are already covered (part lean-90e55e230f36)

`Row314CrossedCarryCore.Risk u` forces `u ≡ 710 (mod 729)`. Every other caller `index u` of the
physical Batch chart is `Row314WideBatchFrontier.Covered`: `narrow_covered`, paid by `covered` using
`Row314CrossedFamilyPurchases.shield_transfer` for the helper's Shield.

In particular all 19 proposed classes with `u ≡ 6 (mod 9)` (1824 mod 2187; 249, 2220, …, 6342 mod
6561; 2904, 17547 mod 19683) are already removed from the Batch callback. Proving Shield on both
sides there does not shrink the remaining obligation. -/

namespace CollatzConjecture.Row314BatchOffRiskCovered
open Row314CrossedFamilyPurchases (index)

theorem not_risk {u : ℕ} (off : u % 729 ≠ 710) : ¬Row314CrossedCarryCore.Risk u := by
  rintro ⟨z, rfl, _⟩
  omega

theorem covered {u : ℕ} (off : u % 729 ≠ 710) : Row314WideBatchFrontier.Covered (index u) :=
  Row314WideBatchFrontier.narrow_covered (not_risk off)

/-- The `u ≡ 6 (mod 9)` classes of the proposed Shield-both list. -/
theorem covered_six {u : ℕ} (six : u % 9 = 6) : Row314WideBatchFrontier.Covered (index u) :=
  covered (by omega)

#print axioms covered_six
end CollatzConjecture.Row314BatchOffRiskCovered
