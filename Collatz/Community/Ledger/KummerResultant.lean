import Mathlib

namespace CollatzConjecture.KummerResultant

open Polynomial

noncomputable def binomial (k : ℕ) : ℤ[X] := X ^ k - C 2

theorem binomial_natDegree (k : ℕ) : (binomial k).natDegree = k := by
  exact natDegree_X_pow_sub_C (2 : ℤ)

theorem binomial_monic (k : ℕ) (hk : 0 < k) : (binomial k).Monic :=
  monic_X_pow_sub_C (2 : ℤ) hk.ne'

theorem binomial_irreducible_int (k : ℕ) (hk : 0 < k) :
    Irreducible (binomial k) := by
  have hm := binomial_monic k hk
  have hdegree : (binomial k).degree = (k : WithBot ℕ) := by
    exact degree_X_pow_sub_C hk (2 : ℤ)
  refine irreducible_of_eisenstein_criterion
    (P := Ideal.span {(2 : ℤ)}) ?_ ?_ ?_ ?_ ?_ hm.isPrimitive
  · exact (Ideal.span_singleton_prime (show (2 : ℤ) ≠ 0 by norm_num)).mpr
      (by norm_num [Int.prime_iff_natAbs_prime])
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hdegree] at hn
    have hnk : n < k := by simpa using hn
    have hkn : k ≠ n := by omega
    rw [Ideal.mem_span_singleton]
    by_cases hn0 : n = 0
    · subst n
      simp [binomial, coeff_X_pow, hk.ne]
    · simp [binomial, coeff_X_pow, ne_of_lt hnk, hn0]
  · simpa [hdegree] using hk
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [binomial, coeff_X_pow, hk.ne]

theorem binomial_irreducible_rat (k : ℕ) (hk : 0 < k) :
    Irreducible ((binomial k).map (Int.castRingHom ℚ)) := by
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (binomial_monic k hk).isPrimitive).mp (binomial_irreducible_int k hk)

theorem resultant_ne_zero_of_natDegree_lt (k : ℕ) (hk : 0 < k)
    (R : ℤ[X]) (hR : R ≠ 0) (hdeg : R.natDegree < k) :
    (binomial k).resultant R ≠ 0 := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hinj : Function.Injective f := Int.cast_injective
  have hRmap : R.map f ≠ 0 := by
    intro hzero
    apply hR
    apply Polynomial.map_injective f hinj
    simpa only [Polynomial.map_zero] using hzero
  have hcop : IsCoprime ((binomial k).map f) (R.map f) := by
    refine (dvd_or_isCoprime _ _ (binomial_irreducible_rat k hk)).resolve_left ?_
    intro hdiv
    have hle := natDegree_le_of_dvd hdiv hRmap
    change ((binomial k).map f).natDegree ≤ (R.map f).natDegree at hle
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      binomial_natDegree] at hle
    exact (not_le_of_gt hdeg) hle
  have hresQ := Polynomial.resultant_ne_zero ((binomial k).map f) (R.map f) hcop
  have hmap :
      ((binomial k).map f).resultant (R.map f) =
        f ((binomial k).resultant R) := by
    simpa only [natDegree_map_eq_of_injective hinj] using
      Polynomial.resultant_map_map (binomial k) R
        (binomial k).natDegree R.natDegree f
  intro hzero
  apply hresQ
  rw [hmap, hzero, map_zero]

/-- Low degree and Eisenstein irreducibility rule out cancellation of a product
when reduced modulo X^k-2. No nonzero-remainder input is assumed. -/
theorem mul_modByMonic_ne_zero (k : ℕ) (hk : 0 < k)
    (P Q : ℤ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPdeg : P.natDegree < k) (hQdeg : Q.natDegree < k) :
    (P * Q) %ₘ binomial k ≠ 0 := by
  intro hzero
  have hdiv : binomial k ∣ P * Q :=
    (modByMonic_eq_zero_iff_dvd (binomial_monic k hk)).mp hzero
  rcases (binomial_irreducible_int k hk).prime.dvd_mul.mp hdiv with hdivP | hdivQ
  · have hle := natDegree_le_of_dvd hdivP hP
    rw [binomial_natDegree] at hle
    omega
  · have hle := natDegree_le_of_dvd hdivQ hQ
    rw [binomial_natDegree] at hle
    omega

/-- Specialization of the integral resultant Bezout identity to a modular
root of X^k-2. The divisibility retains all prime powers. -/
theorem gcd_eval_dvd_resultant (k : ℕ) (hk : 0 < k)
    (R : ℤ[X]) (D : ℕ) (z : ℤ)
    (hroot : Int.ModEq (D : ℤ) (z ^ k) 2) :
    Nat.gcd D (R.eval z).natAbs ∣ ((binomial k).resultant R).natAbs := by
  let G := Nat.gcd D (R.eval z).natAbs
  have hGD : (G : ℤ) ∣ (D : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left D (R.eval z).natAbs)
  have hGR : (G : ℤ) ∣ R.eval z :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right D (R.eval z).natAbs)
  have hDF : (D : ℤ) ∣ (binomial k).eval z := by
    simpa only [binomial, eval_sub, eval_pow, eval_X, eval_C] using
      Int.modEq_iff_dvd.mp hroot.symm
  have hGF : (G : ℤ) ∣ (binomial k).eval z := hGD.trans hDF
  obtain ⟨S, T, _, _, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (binomial k) R
      (m := (binomial k).natDegree) (n := R.natDegree) le_rfl le_rfl
      (Or.inl (by simpa only [binomial_natDegree] using hk.ne'))
  have heval := congrArg (fun P : ℤ[X] => P.eval z) hbez
  simp only [eval_add, eval_mul, eval_C] at heval
  have hres : (G : ℤ) ∣ (binomial k).resultant R := by
    have hsum := dvd_add (dvd_mul_of_dvd_left hGF (S.eval z))
      (dvd_mul_of_dvd_left hGR (T.eval z))
    rwa [heval] at hsum
  exact Int.natCast_dvd.mp hres

theorem gcd_eval_le_resultant (k : ℕ) (hk : 0 < k)
    (R : ℤ[X]) (hR : R ≠ 0) (hdeg : R.natDegree < k)
    (D : ℕ) (z : ℤ) (hroot : Int.ModEq (D : ℤ) (z ^ k) 2) :
    Nat.gcd D (R.eval z).natAbs ≤ ((binomial k).resultant R).natAbs := by
  exact Nat.le_of_dvd
    (Int.natAbs_pos.mpr (resultant_ne_zero_of_natDegree_lt k hk R hR hdeg))
    (gcd_eval_dvd_resultant k hk R D z hroot)

end CollatzConjecture.KummerResultant
