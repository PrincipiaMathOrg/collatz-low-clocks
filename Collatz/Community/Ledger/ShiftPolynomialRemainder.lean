import Mathlib

/-!
# Coefficients of a shifted polynomial modulo X^k - 2

An explicit quotient removes the single possible wrap. No norm or
cycle-realization hypothesis is used.
-/

namespace CollatzConjecture.ShiftPolynomialRemainder

open Polynomial
open scoped BigOperators

noncomputable def tailPart (Q : Polynomial ℤ) (k h : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range h, monomial j (Q.coeff (j + k - h))

theorem coeff_tailPart (Q : Polynomial ℤ) (k h n : ℕ) :
    (tailPart Q k h).coeff n =
      if n < h then Q.coeff (n + k - h) else 0 := by
  classical
  simp [tailPart, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]

noncomputable def candidate (Q : Polynomial ℤ) (k h : ℕ) : Polynomial ℤ :=
  ((X ^ h - 1) * Q) - (X ^ k - C (2 : ℤ)) * tailPart Q k h

theorem coeff_candidate (Q : Polynomial ℤ) (k h n : ℕ) :
    (candidate Q k h).coeff n =
      (if h ≤ n then Q.coeff (n - h) else 0) - Q.coeff n -
        (if k ≤ n then (tailPart Q k h).coeff (n - k) else 0) +
        2 * (tailPart Q k h).coeff n := by
  simp only [candidate, sub_mul, one_mul, coeff_sub,
    coeff_X_pow_mul', coeff_C_mul]
  ring

theorem candidate_degree_lt (Q : Polynomial ℤ) (k h : ℕ)
    (hh : h < k) (hQ : Q.natDegree < k) :
    (candidate Q k h).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro n hkn
  have hhn : h ≤ n := by omega
  have hzn : Q.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hQ hkn)
  have htailn : (tailPart Q k h).coeff n = 0 := by
    rw [coeff_tailPart, ite_eq_right (by omega : ¬n < h)]
  rw [coeff_candidate, ite_eq_left hhn, hzn, ite_eq_left hkn, htailn]
  by_cases hn : n - k < h
  · rw [coeff_tailPart, ite_eq_left hn]
    have he : n - k + k - h = n - h := by omega
    rw [he]
    ring
  · rw [coeff_tailPart, ite_eq_right hn]
    have hz : Q.coeff (n - h) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz]
    ring

theorem candidate_is_remainder (Q : Polynomial ℤ) (k h : ℕ)
    (hk : 0 < k) (hh : h < k) (hQ : Q.natDegree < k) :
    ((X ^ h - 1) * Q) %ₘ (X ^ k - C (2 : ℤ)) = candidate Q k h := by
  have hmonic : Monic (X ^ k - C (2 : ℤ)) :=
    monic_X_pow_sub_C (2 : ℤ) (Nat.ne_of_gt hk)
  have hdiv : (X ^ k - C (2 : ℤ)) ∣ ((X ^ h - 1) * Q) - candidate Q k h := by
    refine ⟨tailPart Q k h, ?_⟩
    dsimp [candidate]
    ring
  have hmod := modByMonic_eq_of_dvd_sub hmonic hdiv
  have hself : (candidate Q k h) %ₘ (X ^ k - C (2 : ℤ)) = candidate Q k h := by
    apply (modByMonic_eq_self_iff hmonic).mpr
    rw [degree_X_pow_sub_C hk (2 : ℤ)]
    exact candidate_degree_lt Q k h hh hQ
  exact hmod.trans hself

/-- The exact doubled-wrap target of audit N06. -/
theorem coeff_shift_remainder
    (Q : Polynomial ℤ) (k h r : ℕ) (hk : 0 < k) (hh : h < k)
    (hQ : Q.natDegree < k) (hr : r < k) :
    (((X ^ h - 1) * Q) %ₘ (X ^ k - C (2 : ℤ))).coeff r =
      if r < h then 2 * Q.coeff (r + k - h) - Q.coeff r
      else Q.coeff (r - h) - Q.coeff r := by
  rw [candidate_is_remainder Q k h hk hh hQ, coeff_candidate,
    ite_eq_right (by omega : ¬k ≤ r), coeff_tailPart]
  by_cases hsmall : r < h
  · simp only [ite_eq_left hsmall, ite_eq_right (by omega : ¬h ≤ r)]
    ring
  · simp only [ite_eq_right hsmall, ite_eq_left (by omega : h ≤ r)]
    ring

#print axioms coeff_tailPart
#print axioms coeff_candidate
#print axioms candidate_degree_lt
#print axioms candidate_is_remainder
#print axioms coeff_shift_remainder

end CollatzConjecture.ShiftPolynomialRemainder
