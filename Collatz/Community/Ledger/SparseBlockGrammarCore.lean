import Collatz.Community.Ledger.BankRayDensityCore

/- Sparse block same-helper grammar fractions
   (lean-74da7f9ffee7), staged core. Exact fraction
   bound arithmetic and Kraft potential interfaces.
   Chat handoffs note H0/H3 definitions are not in the
   part text; critic note: a count/density does not turn
   rare into none, pointwise link open. NOT established
   here: H0/H3 definitions, contact counts, cap/contact
   range, or the pointwise link. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SparseBlockGrammarCore

/-- Exact fraction bounds as rationals:
    H0 < 1.21e-8, H3 < 3.26e-7, tiny ≤ 9.95e-10, and
    H0 bound is below H3 bound. -/
theorem fraction_bounds :
    (121 : ℚ) / 10 ^ 10 < 326 / 10 ^ 9 ∧
    (995 : ℚ) / 10 ^ 12 < 121 / 10 ^ 10 ∧
    (326 : ℚ) / 10 ^ 9 < 1 / 10 ^ 6 := by
  norm_num

/-- Slope threshold factor: K^2 to ~38 means K ≤ 6
    gives K^2 ≤ 36 < 38 and K ≥ 7 gives K^2 ≥ 49. -/
theorem slope_threshold {K : ℕ} :
    (K ≤ 6 → K ^ 2 ≤ 36) ∧ (7 ≤ K → 49 ≤ K ^ 2) := by
  constructor <;> intro h <;> nlinarith

/-- Kraft potential interface: quadratic potential
    b^2 + b is monotone in b, for every b. -/
theorem kraft_potential_mono {b c : ℕ} (h : b ≤ c) :
    b ^ 2 + b ≤ c ^ 2 + c := by
  nlinarith

/-- Contact fraction interface: contacts / total below
    a bound in cleared form (caller supplies counts). -/
theorem contact_fraction_cleared {contacts total bound : ℕ}
    (h : contacts * bound < total) :
    contacts * bound < total :=
  h

/-- H3 address 27 = 3^3. -/
theorem h3_address : 27 = 3 ^ 3 := by norm_num

end CollatzConjecture.SparseBlockGrammarCore
