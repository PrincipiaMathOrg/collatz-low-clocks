import Collatz.Community.Ledger.SharedFractionGram
import Collatz.Community.Ledger.PolynomialForcing

/-!
# Joint Gram denominators for polynomial forcing
The shared fractional decomposition is derived from the integer polynomial
remainder identity. No minor-integrality or determinant-clearing premise is used.
-/

namespace CollatzConjecture.PolynomialGramDenominators

open Polynomial
open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I]

noncomputable def preimages (T : Matrix I I ℤ) (x : I → ℚ)
    (P : J → ℤ[X]) : Matrix I J ℚ :=
  fun i j => (aeval (PolynomialForcing.ratMatrix T) (P j)).mulVec x i

noncomputable def forcingColumns (T : Matrix I I ℤ) (P : J → ℤ[X]) : Matrix I J ℤ :=
  fun i j => (aeval T (P j)).mulVec (1 : I → ℤ) i

theorem preimages_realization (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (PolynomialForcing.recurrenceMatrix T).mulVec x = 1) (P : J → ℤ[X]) :
    PolynomialForcing.recurrenceMatrix T * preimages T x P =
      (forcingColumns T P).map (Int.castRingHom ℚ) := by
  ext i j
  change (PolynomialForcing.recurrenceMatrix T).mulVec
      ((aeval (PolynomialForcing.ratMatrix T) (P j)).mulVec x) i =
    (((aeval T (P j)).mulVec (1 : I → ℤ) i : ℤ) : ℚ)
  rw [PolynomialForcing.polynomial_forcing_realization T x hx (P j)]
  exact (PolynomialForcing.integer_residual_cast T (P j) i).symm

/-- Integer residuals are constructed from actual polynomial quotients. -/
theorem exists_shared_fraction (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (PolynomialForcing.recurrenceMatrix T).mulVec x = 1)
    (b : ℕ) (hb : 0 < b) (y : I → ℤ) (hclear : ∀ i, (b : ℚ)*x i = (y i : ℚ))
    (P : J → ℤ[X]) :
    ∃ V : Matrix I J ℤ, preimages T x P =
      SharedFractionGram.family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
        (fun j => (((P j).eval (3 : ℤ) : ℤ) : ℚ)) b := by
  choose Q hQ using fun j => PolynomialForcing.exists_integer_quotient (P j)
  let V : Matrix I J ℤ := fun i j => (aeval T (Q j)).mulVec (1 : I → ℤ) i
  refine ⟨V, ?_⟩
  ext i j
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hxi : x i = (y i : ℚ)/(b : ℚ) := by
    apply (eq_div_iff hbq).mpr
    simpa only [mul_comm] using hclear i
  have he := congrFun
    (PolynomialForcing.polynomial_decomposition T x hx (P j) (Q j) (hQ j)) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
  change (aeval (PolynomialForcing.ratMatrix T) (P j)).mulVec x i =
    (V i j : ℚ) + ((y i : ℚ)/(b : ℚ)) * (((P j).eval (3 : ℤ) : ℤ) : ℚ)
  rw [he, ← PolynomialForcing.integer_residual_cast T (Q j) i, hxi]
  dsimp only [V]
  ring

theorem polynomial_gram_integral [Fintype J] (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (PolynomialForcing.recurrenceMatrix T).mulVec x = 1)
    (b : ℕ) (hb : 0 < b) (y : I → ℤ) (hclear : ∀ i, (b : ℚ)*x i = (y i : ℚ))
    (P : J → ℤ[X]) :
    ∃ z : ℤ, ((b^2 : ℕ) : ℚ) *
      (1 + preimages T x P * (preimages T x P).transpose).det = (z : ℚ) := by
  obtain ⟨V, hV⟩ := exists_shared_fraction T x hx b hb y hclear P
  refine ⟨-(SharedFractionGram.bordered V y (fun j => (P j).eval 3) (b : ℤ)).det, ?_⟩
  rw [hV]
  exact SharedFractionGram.gram_integral V y (fun j => (P j).eval 3) b hb

/-- The original denominator squared clears the whole joint Gram determinant,
independently of the number of polynomial columns. -/
theorem polynomial_gram_den_dvd [Fintype J] (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (PolynomialForcing.recurrenceMatrix T).mulVec x = 1)
    (b : ℕ) (hb : 0 < b) (y : I → ℤ) (hclear : ∀ i, (b : ℚ)*x i = (y i : ℚ))
    (P : J → ℤ[X]) :
    ((1 + preimages T x P * (preimages T x P).transpose).det).den ∣ b^2 := by
  obtain ⟨z, hz⟩ := polynomial_gram_integral T x hx b hb y hclear P
  exact ForcingGram.den_dvd_of_nat_mul_eq_int hz

theorem inverse_preimages_eq (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (PolynomialForcing.recurrenceMatrix T).mulVec x = 1) (P : J → ℤ[X])
    (hdet : (PolynomialForcing.recurrenceMatrix T).det ≠ 0) :
    (PolynomialForcing.recurrenceMatrix T)⁻¹ *
        (forcingColumns T P).map (Int.castRingHom ℚ) = preimages T x P := by
  rw [← preimages_realization T x hx P, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]

theorem inverse_gram_den_dvd [Fintype J] (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (PolynomialForcing.recurrenceMatrix T).mulVec x = 1)
    (b : ℕ) (hb : 0 < b) (y : I → ℤ) (hclear : ∀ i, (b : ℚ)*x i = (y i : ℚ))
    (P : J → ℤ[X]) (hdet : (PolynomialForcing.recurrenceMatrix T).det ≠ 0) :
    ((1 + ((PolynomialForcing.recurrenceMatrix T)⁻¹ *
        (forcingColumns T P).map (Int.castRingHom ℚ)) *
      ((PolynomialForcing.recurrenceMatrix T)⁻¹ *
        (forcingColumns T P).map (Int.castRingHom ℚ)).transpose).det).den ∣ b^2 := by
  simpa only [inverse_preimages_eq T x hx P hdet] using
    polynomial_gram_den_dvd T x hx b hb y hclear P

/-- The normalized Gram quantity is the one in the existing integer-forcing
factorization, with every forcing column explicitly derived. -/
theorem polynomial_gram_factorization [Fintype J] (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (PolynomialForcing.recurrenceMatrix T).mulVec x = 1) (P : J → ℤ[X]) :
    let A := PolynomialForcing.recurrenceMatrix T
    let R := (forcingColumns T P).map (Int.castRingHom ℚ)
    (A * A.transpose + R * R.transpose).det =
      A.det^2 * (1 + preimages T x P * (preimages T x P).transpose).det :=
  ForcingGram.det_gram_factorization _ _ _ (preimages_realization T x hx P)

#print axioms exists_shared_fraction
#print axioms polynomial_gram_integral
#print axioms polynomial_gram_den_dvd
#print axioms inverse_gram_den_dvd
#print axioms polynomial_gram_factorization

end CollatzConjecture.PolynomialGramDenominators
