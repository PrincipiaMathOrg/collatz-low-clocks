import Collatz.Community.Ledger.ForcingGramIdentity

namespace CollatzConjecture.ForcingGram

/-- If a natural multiplier makes a rational number integral, its reduced
denominator divides that multiplier. The zero multiplier is allowed. -/
theorem den_dvd_of_nat_mul_eq_int {q : ℚ} {N : ℕ} {z : ℤ}
    (h : (N : ℚ) * q = (z : ℚ)) : q.den ∣ N := by
  by_cases hN : N = 0
  · simp [hN]
  · have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
    have hq : q = (z : ℚ) / (N : ℚ) := by
      apply (eq_div_iff hNq).2
      simpa [mul_comm] using h
    rw [hq]
    change (((z : ℚ) / ((N : ℤ) : ℚ)).den) ∣ N
    rw [Rat.intCast_div_eq_divInt, Rat.den_divInt]
    simpa [hN, Int.gcd] using
      Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N z.natAbs)

/-- The square of an integer determinant has the same natural magnitude
whether its sign is positive or negative. -/
theorem den_dvd_natAbs_sq_of_sq_mul_eq_int {q : ℚ} {a z : ℤ}
    (h : (a : ℚ) ^ 2 * q = (z : ℚ)) : q.den ∣ a.natAbs ^ 2 := by
  have hsq : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by
    simp only [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hsq' : ((a.natAbs ^ 2 : ℕ) : ℚ) = (a : ℚ) ^ 2 := by
    have hc := congrArg (fun t : ℤ => (t : ℚ)) hsq
    simpa only [Int.cast_natCast, Int.cast_pow] using hc
  apply den_dvd_of_nat_mul_eq_int (z := z)
  rw [hsq']
  exact h

section IntegerMatrices

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- The rational Gram determinant has an explicit integral numerator after
multiplication by the square of the integer determinant. -/
theorem det_gram_integral_identity (A : Matrix n n ℤ) (R : Matrix n p ℤ)
    (U : Matrix n p ℚ)
    (hAU : A.map (Int.castRingHom ℚ) * U = R.map (Int.castRingHom ℚ)) :
    ((Matrix.det A : ℤ) : ℚ) ^ 2 * Matrix.det (1 + U * U.transpose) =
      ((Matrix.det (A * A.transpose + R * R.transpose) : ℤ) : ℚ) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hAcast : ((Matrix.det A : ℤ) : ℚ) = Matrix.det (A.map f) :=
    f.map_det A
  have hGcast :
      ((Matrix.det (A * A.transpose + R * R.transpose) : ℤ) : ℚ) =
        Matrix.det ((A * A.transpose + R * R.transpose).map f) :=
    f.map_det (A * A.transpose + R * R.transpose)
  have hmap :
      (A * A.transpose + R * R.transpose).map f =
        A.map f * (A.map f).transpose + R.map f * (R.map f).transpose := by
    simp only [Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.transpose_map]
  rw [hmap] at hGcast
  have hfactor := det_gram_factorization (A.map f) U (R.map f) hAU
  calc
    ((Matrix.det A : ℤ) : ℚ) ^ 2 * Matrix.det (1 + U * U.transpose) =
        (Matrix.det (A.map f)) ^ 2 * Matrix.det (1 + U * U.transpose) := by
          rw [hAcast]
    _ = Matrix.det (A.map f * (A.map f).transpose +
        R.map f * (R.map f).transpose) := hfactor.symm
    _ = ((Matrix.det (A * A.transpose + R * R.transpose) : ℤ) : ℚ) :=
      hGcast.symm

/-- The same integral Gram identity expressed with the natural multiplier
N = natAbs(det A)^2, without a sign or nonzero assumption. -/
theorem det_gram_natAbs_identity (A : Matrix n n ℤ) (R : Matrix n p ℤ)
    (U : Matrix n p ℚ)
    (hAU : A.map (Int.castRingHom ℚ) * U = R.map (Int.castRingHom ℚ)) :
    (((Matrix.det A).natAbs ^ 2 : ℕ) : ℚ) * Matrix.det (1 + U * U.transpose) =
      ((Matrix.det (A * A.transpose + R * R.transpose) : ℤ) : ℚ) := by
  have hsq : (((Matrix.det A).natAbs ^ 2 : ℕ) : ℤ) = (Matrix.det A) ^ 2 := by
    simp only [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hsq' : (((Matrix.det A).natAbs ^ 2 : ℕ) : ℚ) =
      ((Matrix.det A : ℤ) : ℚ) ^ 2 := by
    have hc := congrArg (fun t : ℤ => (t : ℚ)) hsq
    simpa only [Int.cast_natCast, Int.cast_pow] using hc
  rw [hsq']
  exact det_gram_integral_identity A R U hAU

/-- Integer data clearing A*U=R constrain the reduced denominator by det(A)^2.
There is no restriction on the number of columns or on empty dimensions. -/
theorem det_gram_den_dvd (A : Matrix n n ℤ) (R : Matrix n p ℤ)
    (U : Matrix n p ℚ)
    (hAU : A.map (Int.castRingHom ℚ) * U = R.map (Int.castRingHom ℚ)) :
    (Matrix.det (1 + U * U.transpose)).den ∣ (Matrix.det A).natAbs ^ 2 := by
  exact den_dvd_of_nat_mul_eq_int (det_gram_natAbs_identity A R U hAU)

/-- The canonical rational inverse solution satisfies the same denominator bound. -/
theorem det_gram_inv_den_dvd (A : Matrix n n ℤ) (R : Matrix n p ℤ)
    (hA : Matrix.det A ≠ 0) :
    (Matrix.det (1 +
      ((A.map (Int.castRingHom ℚ))⁻¹ * R.map (Int.castRingHom ℚ)) *
      ((A.map (Int.castRingHom ℚ))⁻¹ * R.map (Int.castRingHom ℚ)).transpose)).den ∣
        (Matrix.det A).natAbs ^ 2 := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hAcast : ((Matrix.det A : ℤ) : ℚ) = Matrix.det (A.map f) :=
    f.map_det A
  have hArat : Matrix.det (A.map f) ≠ 0 := by
    rw [← hAcast]
    exact_mod_cast hA
  exact det_gram_den_dvd A R ((A.map f)⁻¹ * R.map f)
    (inv_realization (A.map f) (R.map f) hArat)

end IntegerMatrices

end CollatzConjecture.ForcingGram
