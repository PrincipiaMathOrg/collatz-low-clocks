import Mathlib

/-!
# Gram identities for arbitrary forcing columns

These identities require no cycle-specific hypotheses and allow empty row or
forcing-column index types. The realization equation is kept explicit over a
commutative ring; over a field it follows from the nonsingular inverse.
-/

namespace CollatzConjecture.ForcingGram

variable {n p K : Type*} [Fintype n] [DecidableEq n] [Fintype p]

section Ring

variable [CommRing K]

theorem gram_factorization (A : Matrix n n K) (U R : Matrix n p K)
    (hAU : A * U = R) :
    A * A.transpose + R * R.transpose =
      A * (1 + U * U.transpose) * A.transpose := by
  subst R
  simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.mul_assoc]

theorem det_gram_factorization (A : Matrix n n K) (U R : Matrix n p K)
    (hAU : A * U = R) :
    Matrix.det (A * A.transpose + R * R.transpose) =
      (Matrix.det A) ^ 2 * Matrix.det (1 + U * U.transpose) := by
  rw [gram_factorization A U R hAU, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

omit [DecidableEq n] in
theorem fromCols_mul_transpose (A : Matrix n n K) (R : Matrix n p K) :
    Matrix.fromCols A R * (Matrix.fromCols A R).transpose =
      A * A.transpose + R * R.transpose := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

theorem fromCols_gram_factorization (A : Matrix n n K) (U R : Matrix n p K)
    (hAU : A * U = R) :
    Matrix.fromCols A R * (Matrix.fromCols A R).transpose =
      A * (1 + U * U.transpose) * A.transpose := by
  rw [fromCols_mul_transpose]
  exact gram_factorization A U R hAU

theorem det_fromCols_gram (A : Matrix n n K) (U R : Matrix n p K)
    (hAU : A * U = R) :
    Matrix.det (Matrix.fromCols A R * (Matrix.fromCols A R).transpose) =
      (Matrix.det A) ^ 2 * Matrix.det (1 + U * U.transpose) := by
  rw [fromCols_mul_transpose]
  exact det_gram_factorization A U R hAU

end Ring

section Field

variable [Field K]

omit [Fintype p] in
theorem inv_realization (A : Matrix n n K) (R : Matrix n p K)
    (hA : Matrix.det A ≠ 0) :
    A * (A⁻¹ * R) = R := by
  exact Matrix.mul_nonsing_inv_cancel_left A R (isUnit_iff_ne_zero.mpr hA)

theorem det_gram_inv (A : Matrix n n K) (R : Matrix n p K)
    (hA : Matrix.det A ≠ 0) :
    Matrix.det (A * A.transpose + R * R.transpose) =
      (Matrix.det A) ^ 2 *
        Matrix.det (1 + (A⁻¹ * R) * (A⁻¹ * R).transpose) := by
  exact det_gram_factorization A (A⁻¹ * R) R (inv_realization A R hA)

theorem det_fromCols_gram_inv (A : Matrix n n K) (R : Matrix n p K)
    (hA : Matrix.det A ≠ 0) :
    Matrix.det (Matrix.fromCols A R * (Matrix.fromCols A R).transpose) =
      (Matrix.det A) ^ 2 *
        Matrix.det (1 + (A⁻¹ * R) * (A⁻¹ * R).transpose) := by
  exact det_fromCols_gram A (A⁻¹ * R) R (inv_realization A R hA)

end Field

end CollatzConjecture.ForcingGram
