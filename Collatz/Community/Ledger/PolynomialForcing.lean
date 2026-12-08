import Mathlib
import Collatz.Community.Ledger.ForcingGramDenominators

/-!
# Polynomial forcing closure in the rational cycle lattice

Finite polynomial evaluation identities with actual integer residual witnesses.
All index types may be empty. Clearing multipliers may be zero.
-/

namespace CollatzConjecture.PolynomialForcing

open Polynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The rational matrix obtained by casting the integer data. -/
def ratMatrix (T : Matrix I I ℤ) : Matrix I I ℚ :=
  T.map (Int.castRingHom ℚ)

/-- The recurrence matrix T - 3I, with the cast performed first. -/
def recurrenceMatrix (T : Matrix I I ℤ) : Matrix I I ℚ :=
  ratMatrix T - 3

/-- Monic division at 3 produces an integer polynomial quotient. -/
theorem exists_integer_quotient (P : ℤ[X]) :
    ∃ Q : ℤ[X], P - C (P.eval 3) = (X - C 3) * Q :=
  X_sub_C_dvd_sub_C_eval

/-- Integer constants act on rational vectors by their scalar cast. -/
theorem aeval_C_mulVec (M : Matrix I I ℚ) (c : ℤ) (x : I → ℚ) :
    (aeval M (C c)).mulVec x = (c : ℚ) • x := by
  simp [Matrix.intCast_mulVec]

/-- Evaluating at an integer matrix and then casting is rational evaluation. -/
theorem ratMatrix_aeval (T : Matrix I I ℤ) (P : ℤ[X]) :
    ratMatrix (aeval T P) = aeval (ratMatrix T) P := by
  exact (aeval_algHom_apply ((Algebra.ofId ℤ ℚ).mapMatrix) T P).symm

/-- The polynomial remainder acts through the actual forcing vector. -/
theorem polynomial_decomposition (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (recurrenceMatrix T).mulVec x = 1)
    (P Q : ℤ[X]) (hQ : P - C (P.eval 3) = (X - C 3) * Q) :
    (aeval (ratMatrix T) P).mulVec x =
      ((P.eval (3 : ℤ) : ℤ) : ℚ) • x + (aeval (ratMatrix T) Q).mulVec 1 := by
  have hp : P = C (P.eval 3) + Q * (X - C 3) := by
    rw [mul_comm] at hQ
    exact (sub_eq_iff_eq_add).mp hQ |>.trans (add_comm _ _)
  have he := congrArg (fun p : ℤ[X] => (aeval (ratMatrix T) p).mulVec x) hp
  have hx' : (ratMatrix T - 3).mulVec x = 1 := hx
  simpa [map_add, map_mul, map_ofNat, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    aeval_C_mulVec, recurrenceMatrix, hx'] using he

/-- The decomposition exists for every integer polynomial. -/
theorem exists_polynomial_decomposition (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (recurrenceMatrix T).mulVec x = 1) (P : ℤ[X]) :
    ∃ Q : ℤ[X], P - C (P.eval 3) = (X - C 3) * Q ∧
      (aeval (ratMatrix T) P).mulVec x =
        ((P.eval (3 : ℤ) : ℤ) : ℚ) • x + (aeval (ratMatrix T) Q).mulVec 1 := by
  obtain ⟨Q, hQ⟩ := exists_integer_quotient P
  exact ⟨Q, hQ, polynomial_decomposition T x hx P Q hQ⟩

/-- Every polynomial in T commutes with the recurrence matrix. -/
theorem recurrence_commutes_aeval (T : Matrix I I ℤ) (P : ℤ[X]) :
    recurrenceMatrix T * aeval (ratMatrix T) P =
      aeval (ratMatrix T) P * recurrenceMatrix T := by
  have hp : (X - C 3) * P = P * (X - C 3) := mul_comm _ _
  have he := congrArg (aeval (ratMatrix T)) hp
  simpa only [map_mul, map_sub, aeval_X, aeval_C, map_ofNat, recurrenceMatrix] using he

/-- Polynomial forcing columns have the stated realized preimage. -/
theorem polynomial_forcing_realization (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (recurrenceMatrix T).mulVec x = 1) (P : ℤ[X]) :
    (recurrenceMatrix T).mulVec ((aeval (ratMatrix T) P).mulVec x) =
      (aeval (ratMatrix T) P).mulVec 1 := by
  rw [Matrix.mulVec_mulVec, recurrence_commutes_aeval,
    ← Matrix.mulVec_mulVec, hx]

/-- Under the exact nonsingularity hypothesis this is the canonical preimage. -/
theorem polynomial_forcing_inverse (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (recurrenceMatrix T).mulVec x = 1) (P : ℤ[X])
    (hdet : (recurrenceMatrix T).det ≠ 0) :
    ((recurrenceMatrix T)⁻¹).mulVec ((aeval (ratMatrix T) P).mulVec 1) =
      (aeval (ratMatrix T) P).mulVec x := by
  rw [← polynomial_forcing_realization T x hx P, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- Integer polynomial evaluation supplies an actual integer residual vector. -/
theorem integer_residual_cast (T : Matrix I I ℤ) (Q : ℤ[X]) (i : I) :
    (((aeval T Q).mulVec (1 : I → ℤ) i : ℤ) : ℚ) =
      (aeval (ratMatrix T) Q).mulVec (1 : I → ℚ) i := by
  have h := (Int.castRingHom ℚ).map_mulVec (aeval T Q) (1 : I → ℤ) i
  change _ = ((ratMatrix (aeval T Q)).mulVec _) i at h
  rw [ratMatrix_aeval] at h
  simpa using h

/-- Clearing the original state clears every polynomial preimage, with an
explicit integer witness derived from integer matrix evaluation. -/
theorem polynomial_preimage_integer_witness (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (recurrenceMatrix T).mulVec x = 1)
    (b : ℕ) (y : I → ℤ) (hby : ∀ i, (b : ℚ) * x i = (y i : ℚ))
    (P Q : ℤ[X]) (hQ : P - C (P.eval 3) = (X - C 3) * Q) (i : I) :
    (b : ℚ) * (aeval (ratMatrix T) P).mulVec x i =
      ((P.eval 3 * y i + (b : ℤ) * (aeval T Q).mulVec 1 i : ℤ) : ℚ) := by
  have he := congrFun (polynomial_decomposition T x hx P Q hQ) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
  calc
    (b : ℚ) * (aeval (ratMatrix T) P).mulVec x i =
        ((P.eval (3 : ℤ) : ℤ) : ℚ) * ((b : ℚ) * x i) +
          (b : ℚ) * (aeval (ratMatrix T) Q).mulVec 1 i := by rw [he]; ring
    _ = ((P.eval (3 : ℤ) : ℤ) : ℚ) * (y i : ℚ) +
          (b : ℚ) * (((aeval T Q).mulVec (1 : I → ℤ) i : ℤ) : ℚ) := by
      rw [hby i, integer_residual_cast]
    _ = _ := by push_cast; ring

/-- Every coordinate has reduced denominator dividing the original clearing
multiplier, including multiplier zero. -/
theorem polynomial_preimage_den_dvd (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (recurrenceMatrix T).mulVec x = 1)
    (b : ℕ) (y : I → ℤ) (hby : ∀ i, (b : ℚ) * x i = (y i : ℚ))
    (P : ℤ[X]) (i : I) :
    ((aeval (ratMatrix T) P).mulVec x i).den ∣ b := by
  obtain ⟨Q, hQ⟩ := exists_integer_quotient P
  exact ForcingGram.den_dvd_of_nat_mul_eq_int
    (polynomial_preimage_integer_witness T x hx b y hby P Q hQ i)

/-- The actual canonical inverse preimage obeys the same denominator bound. -/
theorem polynomial_inverse_preimage_den_dvd (T : Matrix I I ℤ) (x : I → ℚ)
    (hx : (recurrenceMatrix T).mulVec x = 1)
    (b : ℕ) (y : I → ℤ) (hby : ∀ i, (b : ℚ) * x i = (y i : ℚ))
    (P : ℤ[X]) (hdet : (recurrenceMatrix T).det ≠ 0) (i : I) :
    (((recurrenceMatrix T)⁻¹).mulVec
      ((aeval (ratMatrix T) P).mulVec 1) i).den ∣ b := by
  rw [polynomial_forcing_inverse T x hx P hdet]
  exact polynomial_preimage_den_dvd T x hx b y hby P i

end CollatzConjecture.PolynomialForcing
