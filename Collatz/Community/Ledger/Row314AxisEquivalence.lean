import Collatz.Community.Ledger.Row314OffShieldSupports
import Collatz.Community.Ledger.WalletOuterSource

/-!
# The 81-fold / 27-fold / common-axis equivalence without hypotheses

Part lean-cdf665c473da, from n-235cfa8c6e. `Row314OffShieldSupports` proves the statements below
from `Unmarked81`, the absence of discounted terminals on the 81-fold line. That input is
`WalletOuterSource.unmarked` (kelvinleung, n-0148da5761), so it is discharged here.

Nothing here proves `H` at a Shield point of the common axis.
-/

namespace CollatzConjecture.Row314AxisEquivalence

open Row314FundedBasin (Path)
open Row314PrepaidFrontier (old)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314Axis81Shield (B81)
open Row314OffShieldSupports (H Unmarked81 B27 B3)

set_option exponentiation.threshold 4096
set_option maxRecDepth 20000

/-- No discounted terminal on the 81-fold line. -/
theorem unmarked81 : Unmarked81 := fun v => WalletOuterSource.unmarked (fun _ => False) v

/-- `H` on the 81-fold line off the phase `22 mod 27`. -/
theorem off81 {v : ℕ} (hv : v % 27 ≠ 22) : H (B81 v) :=
  Row314OffShieldSupports.off81 unmarked81 hv

/-- `H` on the 27-fold line off the phase `7 mod 9`. -/
theorem off27 {u : ℕ} (hu : u % 9 ≠ 7) : H (B27 u) :=
  Row314OffShieldSupports.off27 unmarked81 hu

/-- **The three equivalences of n-235cfa8c6e.** -/
theorem equivalence :
    ((∀ v, H (B81 v)) ↔ ∀ u, H (B27 u)) ∧ ((∀ u, H (B27 u)) ↔ ∀ w, H (B3 w)) ∧
      ((∀ w, H (B3 w)) ↔ ∀ w, Shield (B3 w) → H (B3 w)) :=
  Row314OffShieldSupports.equivalence unmarked81

/-- Original strict paths on the 81-fold line off the phase `22 mod 27`. -/
theorem path81 {v : ℕ} (hv : v % 27 ≠ 22) :
    Path old (old (B81 v)) (B81 v) (9 * B81 v - 1) :=
  (Row314OffShieldSupports.H_iff_path _).mp (off81 hv)

/-- Original strict paths on the 27-fold line off the phase `7 mod 9`. -/
theorem path27 {u : ℕ} (hu : u % 9 ≠ 7) :
    Path old (old (B27 u)) (B27 u) (9 * B27 u - 1) :=
  (Row314OffShieldSupports.H_iff_path _).mp (off27 hu)

/-- The whole 81-fold line has original paths iff the Shield points of the common axis do. -/
theorem path_equivalence :
    (∀ v, Path old (old (B81 v)) (B81 v) (9 * B81 v - 1)) ↔
      ∀ w, Shield (B3 w) → Path old (old (B3 w)) (B3 w) (9 * B3 w - 1) :=
  Row314OffShieldSupports.path_equivalence unmarked81

end CollatzConjecture.Row314AxisEquivalence

#print axioms CollatzConjecture.Row314AxisEquivalence.unmarked81
#print axioms CollatzConjecture.Row314AxisEquivalence.equivalence
#print axioms CollatzConjecture.Row314AxisEquivalence.path81
#print axioms CollatzConjecture.Row314AxisEquivalence.path27
#print axioms CollatzConjecture.Row314AxisEquivalence.path_equivalence
