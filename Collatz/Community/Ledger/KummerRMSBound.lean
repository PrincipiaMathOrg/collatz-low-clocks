import Mathlib
import Collatz.Community.Ledger.JointFactorCosts
import Collatz.Community.Ledger.KummerResultant
import Collatz.Community.Ledger.KummerParseval

namespace CollatzConjecture.KummerNorm

open Polynomial
open scoped BigOperators

/-- Arithmetic-geometric mean in the integer-power form needed below. -/
theorem prod_le_mean_pow (k : ℕ) (hk : 0 < k) (a : ℕ → ℝ)
    (ha : ∀ i < k, 0 ≤ a i) (E : ℝ)
    (hsum : ∑ i ∈ Finset.range k, a i = (k : ℝ) * E) :
    ∏ i ∈ Finset.range k, a i ≤ E ^ k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hprod : 0 ≤ ∏ i ∈ Finset.range k, a i :=
    Finset.prod_nonneg (fun i hi => ha i (Finset.mem_range.mp hi))
  have hgm := Real.geom_mean_le_arith_mean (Finset.range k) (fun _ => (1 : ℝ)) a
    (by intro i hi; norm_num)
    (by simpa using hkR)
    (fun i hi => ha i (Finset.mem_range.mp hi))
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, one_mul] at hgm
  have hmean : ((k : ℝ) * E) / (k : ℝ) = E := by
    field_simp
  rw [hsum, hmean] at hgm
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hgm k
  have hrootpow :
      ((∏ i ∈ Finset.range k, a i) ^ ((k : ℝ)⁻¹)) ^ k =
        ∏ i ∈ Finset.range k, a i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod,
      inv_mul_cancel₀ hkR.ne', Real.rpow_one]
  rwa [hrootpow] at hp

/-- The integer resultant is the product over all explicit complex conjugates. -/
theorem resultant_eq_prod (k : ℕ) (hk : 0 < k) (R : ℤ[X])
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ k) (t : ℝ) (ht : t ^ k = 2) :
    (((X ^ k - C (2 : ℤ)).resultant R : ℤ) : ℂ) =
      ∏ j ∈ Finset.range k, R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ)) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hdeg : (R.map f).natDegree = R.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective) R
  have htC : (t : ℂ) ^ k = 2 := by exact_mod_cast ht
  have hfactor : (X ^ k - C (2 : ℂ)) =
      ∏ j ∈ Finset.range k, (X - C (ζ ^ j * (t : ℂ))) :=
    X_pow_sub_C_eq_prod hζ hk htC
  have hmapF : (X ^ k - C (2 : ℤ)).map f = (X ^ k - C (2 : ℂ)) := by
    change (X ^ k - (2 : ℤ[X])).map f = X ^ k - (2 : ℂ[X])
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat]
  have hcast := resultant_map_map (X ^ k - C (2 : ℤ)) R k R.natDegree f
  rw [hmapF] at hcast
  calc
    (((X ^ k - C (2 : ℤ)).resultant R : ℤ) : ℂ) =
        (X ^ k - C (2 : ℂ)).resultant (R.map f) k R.natDegree := by
      change f ((X ^ k - C (2 : ℤ)).resultant R
        (X ^ k - C (2 : ℤ)).natDegree R.natDegree) = _
      rw [natDegree_X_pow_sub_C]
      exact hcast.symm
    _ = (∏ j ∈ Finset.range k, (X - C (ζ ^ j * (t : ℂ)))).resultant
        (R.map f)
        (∏ j ∈ Finset.range k, (X - C (ζ ^ j * (t : ℂ)))).natDegree
        R.natDegree := by rw [← hfactor, natDegree_X_pow_sub_C]
    _ = ∏ j ∈ Finset.range k,
        (X - C (ζ ^ j * (t : ℂ))).resultant (R.map f)
          (X - C (ζ ^ j * (t : ℂ))).natDegree R.natDegree :=
      resultant_prod_left _ _ _ _
        (by
          have hx : ∀ j : ℕ, (X - C (ζ ^ j * (t : ℂ)) : ℂ[X]).leadingCoeff = 1 :=
            fun j => (monic_X_sub_C _).leadingCoeff
          simp only [hx, Finset.prod_const_one, ne_eq, one_ne_zero, not_false_eq_true])
        hdeg.le
    _ = ∏ j ∈ Finset.range k, R.eval₂ f (ζ ^ j * (t : ℂ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg.le]
      rw [eval_map]

/-- Parseval plus arithmetic-geometric mean gives the squared RMS norm bound. -/
theorem resultant_sq_le_of_parseval (k : ℕ) (hk : 0 < k) (R : ℤ[X])
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ k) (t E : ℝ) (ht : t ^ k = 2)
    (hparseval :
      ∑ j ∈ Finset.range k,
        ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ))‖ ^ 2 = (k : ℝ) * E) :
    (((X ^ k - C (2 : ℤ)).resultant R).natAbs : ℝ) ^ 2 ≤ E ^ k := by
  have hprod := resultant_eq_prod k hk R ζ hζ t ht
  have hnorm :
      (((X ^ k - C (2 : ℤ)).resultant R).natAbs : ℝ) ^ 2 =
        ∏ j ∈ Finset.range k,
          ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ))‖ ^ 2 := by
    calc
      (((X ^ k - C (2 : ℤ)).resultant R).natAbs : ℝ) ^ 2 =
          ‖(((X ^ k - C (2 : ℤ)).resultant R : ℤ) : ℂ)‖ ^ 2 := by
        rw [Complex.norm_intCast, sq_abs]
        have hsq :
            (((X ^ k - C (2 : ℤ)).resultant R).natAbs : ℤ) ^ 2 =
              ((X ^ k - C (2 : ℤ)).resultant R) ^ 2 := by
          simp only [Int.natCast_natAbs, sq_abs]
        have hsqR := congrArg (fun z : ℤ => (z : ℝ)) hsq
        simpa only [Int.cast_pow, Int.cast_natCast] using hsqR
      _ = ‖∏ j ∈ Finset.range k,
          R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ))‖ ^ 2 := by rw [hprod]
      _ = (∏ j ∈ Finset.range k,
          ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ))‖) ^ 2 := by
        rw [norm_prod]
      _ = _ := (Finset.prod_pow _ _ _).symm
  rw [hnorm]
  exact prod_le_mean_pow k hk
    (fun j => ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ))‖ ^ 2)
    (fun j hj => sq_nonneg _) E hparseval

end CollatzConjecture.KummerNorm

namespace CollatzConjecture.KummerModular

open Polynomial

/-- The exact monic remainder supplies the polynomial divisibility premise. -/
theorem binomial_dvd_sub_remainder (P Q : ℤ[X]) (k : ℕ) :
    X ^ k - C (2 : ℤ) ∣
      P * Q - (P * Q) %ₘ (X ^ k - C (2 : ℤ)) := by
  refine ⟨(P * Q) /ₘ (X ^ k - C (2 : ℤ)), ?_⟩
  have h := (P * Q).modByMonic_add_div (X ^ k - C (2 : ℤ))
  exact (sub_eq_iff_eq_add).2 (h.symm.trans (add_comm _ _))

/-- Evaluate the computed remainder at any modular Kummer root. -/
theorem eval_remainder_modEq (P Q : ℤ[X]) (k D : ℕ) (z : ℤ)
    (hroot : Int.ModEq (D : ℤ) (z ^ k) 2) :
    Int.ModEq (D : ℤ) (P.eval z * Q.eval z)
      (((P * Q) %ₘ (X ^ k - C (2 : ℤ))).eval z) := by
  let R := (P * Q) %ₘ (X ^ k - C (2 : ℤ))
  have hfactor : X ^ k - C (2 : ℤ) ∣
      P * Q - ∏ _i ∈ ({()} : Finset Unit), R.comp (X ^ (1 : ℕ)) := by
    simpa only [Finset.prod_singleton, pow_one, comp_X] using
      binomial_dvd_sub_remainder P Q k
  have h := JointFactorGcd.eval_binomial_factorization_modEq
    ({()} : Finset Unit) (fun _ => R) (fun _ => 1) P Q z k D hroot hfactor
  simpa only [Finset.prod_singleton, pow_one] using h

/-- Every common modular divisor of Q also divides the computed remainder. -/
theorem common_divisor_dvd_remainder (P Q : ℤ[X]) (k D A : ℕ) (z : ℤ)
    (hroot : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hAD : A ∣ D) (hAQ : (A : ℤ) ∣ Q.eval z) :
    A ∣ (((P * Q) %ₘ (X ^ k - C (2 : ℤ))).eval z).natAbs := by
  have hADZ : (A : ℤ) ∣ (D : ℤ) := Int.natCast_dvd_natCast.mpr hAD
  have hmod := Int.ModEq.of_dvd hADZ (eval_remainder_modEq P Q k D z hroot)
  have hdiv : (A : ℤ) ∣ (((P * Q) %ₘ (X ^ k - C (2 : ℤ))).eval z) :=
    hmod.dvd_iff.mp (dvd_mul_of_dvd_right hAQ (P.eval z))
  exact Int.natCast_dvd.mp hdiv

end CollatzConjecture.KummerModular

namespace CollatzConjecture.KummerNorm

open Polynomial

/-- Exact weighted RMS bound; Parseval is a proved dependency. -/
theorem resultant_sq_le_energy (k : ℕ) (hk : 0 < k)
    (R : ℤ[X]) (hRdeg : R.natDegree < k) (t : ℝ) (ht : t ^ k = 2) :
    (((KummerResultant.binomial k).resultant R).natAbs : ℝ) ^ 2 ≤
      KummerParseval.energy k t R ^ k := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ))
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  simpa only [KummerResultant.binomial] using
    resultant_sq_le_of_parseval k hk R ζ hζ t (KummerParseval.energy k t R) ht
      (KummerParseval.eval_parseval k hk ζ hζ t R hRdeg)

/-- The computed product remainder has the required strict degree bound. -/
theorem remainder_natDegree_lt (k : ℕ) (hk : 0 < k) (P Q : ℤ[X]) :
    ((P * Q) %ₘ KummerResultant.binomial k).natDegree < k := by
  have hne : KummerResultant.binomial k ≠ 1 := by
    intro he
    have h := congrArg Polynomial.natDegree he
    rw [KummerResultant.binomial_natDegree, natDegree_one] at h
    omega
  simpa only [KummerResultant.binomial_natDegree] using
    natDegree_modByMonic_lt (P * Q) (KummerResultant.binomial_monic k hk) hne

/-- The norm certificate is nonzero for every allowed pair of polynomials. -/
theorem product_remainder_resultant_ne_zero (k : ℕ) (hk : 0 < k)
    (P Q : ℤ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPdeg : P.natDegree < k) (hQdeg : Q.natDegree < k) :
    (KummerResultant.binomial k).resultant
      ((P * Q) %ₘ KummerResultant.binomial k) ≠ 0 :=
  KummerResultant.resultant_ne_zero_of_natDegree_lt k hk _
    (KummerResultant.mul_modByMonic_ne_zero k hk P Q hP hQ hPdeg hQdeg)
    (remainder_natDegree_lt k hk P Q)

/-- Every common modular divisor divides the full integer norm certificate. -/
theorem common_divisor_dvd_resultant (k : ℕ) (hk : 0 < k)
    (P Q : ℤ[X]) (D A : ℕ) (z : ℤ)
    (hroot : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hAD : A ∣ D) (hAQ : (A : ℤ) ∣ Q.eval z) :
    A ∣ ((KummerResultant.binomial k).resultant
      ((P * Q) %ₘ KummerResultant.binomial k)).natAbs := by
  let R := (P * Q) %ₘ KummerResultant.binomial k
  have hAR : A ∣ (R.eval z).natAbs := by
    simpa only [R, KummerResultant.binomial] using
      KummerModular.common_divisor_dvd_remainder P Q k D A z hroot hAD hAQ
  exact (Nat.dvd_gcd hAD hAR).trans
    (KummerResultant.gcd_eval_dvd_resultant k hk R D z hroot)

/-- No nonzero-remainder, norm, or root-of-unity input remains in this bound. -/
theorem common_divisor_energy_bound (k : ℕ) (hk : 0 < k)
    (P Q : ℤ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPdeg : P.natDegree < k) (hQdeg : Q.natDegree < k)
    (D A : ℕ) (z : ℤ) (hroot : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hAD : A ∣ D) (hAQ : (A : ℤ) ∣ Q.eval z)
    (t : ℝ) (ht : t ^ k = 2) :
    (A : ℝ) ^ 2 ≤
      KummerParseval.energy k t ((P * Q) %ₘ KummerResultant.binomial k) ^ k := by
  let R := (P * Q) %ₘ KummerResultant.binomial k
  have hres := product_remainder_resultant_ne_zero k hk P Q hP hQ hPdeg hQdeg
  have hdiv := common_divisor_dvd_resultant k hk P Q D A z hroot hAD hAQ
  have hle : A ≤ ((KummerResultant.binomial k).resultant R).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hres) hdiv
  have hleR : (A : ℝ) ≤
      (((KummerResultant.binomial k).resultant R).natAbs : ℝ) := by
    exact_mod_cast hle
  exact (pow_le_pow_left₀ (Nat.cast_nonneg A) hleR 2).trans
    (resultant_sq_le_energy k hk R (remainder_natDegree_lt k hk P Q) t ht)

theorem energy_nonneg (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (R : ℤ[X]) :
    0 ≤ KummerParseval.energy k t R := by
  unfold KummerParseval.energy
  exact Finset.sum_nonneg (fun r hr => mul_nonneg (pow_nonneg ht _) (sq_nonneg _))

/-- Nonzero low-degree input has strictly positive weighted energy. -/
theorem energy_pos (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 ≤ t) (ht2 : t ^ k = 2)
    (R : ℤ[X]) (hR : R ≠ 0) (hRdeg : R.natDegree < k) :
    0 < KummerParseval.energy k t R := by
  have hres := KummerResultant.resultant_ne_zero_of_natDegree_lt k hk R hR hRdeg
  have hrespos : 0 < (((KummerResultant.binomial k).resultant R).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hres
  have hbound := resultant_sq_le_energy k hk R hRdeg t ht2
  by_contra! hn
  have he : KummerParseval.energy k t R = 0 :=
    le_antisymm hn (energy_nonneg k t ht R)
  rw [he, zero_pow hk.ne'] at hbound
  nlinarith [sq_pos_of_pos hrespos]

end CollatzConjecture.KummerNorm
