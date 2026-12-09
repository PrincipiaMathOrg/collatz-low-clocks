import Collatz.Community.Ledger.ShiftPolynomialRemainder
import Collatz.Community.Routes.ShiftPolynomialRemainder

namespace CollatzConjecture.ShiftPolynomialRemainderDischarge

open Polynomial

theorem coeff_shift_remainder
    (Q : Polynomial ℤ) (k h r : ℕ) (hk : 0 < k) (hh : h < k)
    (hQ : Q.natDegree < k) (hr : r < k) :
    (((X ^ h - 1) * Q) %ₘ (X ^ k - C (2 : ℤ))).coeff r =
      if r < h then 2 * Q.coeff (r + k - h) - Q.coeff r
      else Q.coeff (r - h) - Q.coeff r :=
  ShiftPolynomialRemainder.coeff_shift_remainder Q k h r hk hh hQ hr

#print axioms coeff_shift_remainder

end CollatzConjecture.ShiftPolynomialRemainderDischarge
