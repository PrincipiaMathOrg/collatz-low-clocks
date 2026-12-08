import Collatz.Community.Ledger.JointFactorCosts
import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.CycleRankFactorCosts

/-!
# Nonzero joint-resultant certificates

Both modular powers are used. No inverse, prime-modulus or squarefree
assumption is required for the common-root divisibility.
-/

namespace CollatzConjecture.JointResultantCertificates

open Polynomial

theorem short_power_relation {R : Type*} [CommRing R]
    (z a b : R) (k s m p q : ℕ)
    (hk : z ^ k = a) (hs : z ^ s = b) (hle : s * q ≤ k * p) :
    b ^ (m * q) * (z ^ m) ^ (k * p - s * q) = a ^ (m * p) := by
  have he : s * q + (k * p - s * q) = k * p := Nat.add_sub_of_le hle
  calc
    b ^ (m * q) * (z ^ m) ^ (k * p - s * q) =
        z ^ (s * (m * q) + m * (k * p - s * q)) := by
      rw [← hs, ← pow_mul, ← pow_mul, pow_add]
    _ = z ^ (k * (m * p)) := by
      congr 1
      calc
        s * (m * q) + m * (k * p - s * q) =
            m * (s * q + (k * p - s * q)) := by ring
        _ = k * (m * p) := by rw [he]; ring
    _ = a ^ (m * p) := by rw [pow_mul, hk]

noncomputable def shortRelation (k s m p q : ℕ) : ℤ[X] :=
  if s * q ≤ k * p then
    C (3 ^ (m * q)) * X ^ (k * p - s * q) - C (2 ^ (m * p))
  else
    C (2 ^ (m * p)) * X ^ (s * q - k * p) - C (3 ^ (m * q))

theorem shortRelation_eval_zero {R : Type*} [CommRing R]
    (z : R) (k s m p q : ℕ) (hk : z ^ k = 2) (hs : z ^ s = 3) :
    (shortRelation k s m p q).eval₂ (Int.castRingHom R) (z ^ m) = 0 := by
  by_cases hle : s * q ≤ k * p
  · simpa [shortRelation, hle, eval₂_pow] using
      (sub_eq_zero.mpr (short_power_relation z 2 3 k s m p q hk hs hle))
  · have hle' : k * p ≤ s * q := le_of_lt (lt_of_not_ge hle)
    simpa [shortRelation, hle, eval₂_pow] using
      (sub_eq_zero.mpr (short_power_relation z 3 2 s k m q p hs hk hle'))

theorem shortRelation_eval_dvd (D k s m p q : ℕ) (z : ℤ)
    (hk : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (D : ℤ) (z ^ s) 3) :
    (D : ℤ) ∣ (shortRelation k s m p q).eval (z ^ m) := by
  have hk' : (z : ZMod D) ^ k = 2 := by
    simpa using (ZMod.intCast_eq_intCast_iff (z ^ k) 2 D).mpr hk
  have hs' : (z : ZMod D) ^ s = 3 := by
    simpa using (ZMod.intCast_eq_intCast_iff (z ^ s) 3 D).mpr hs
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp
  change (Int.castRingHom (ZMod D))
    ((shortRelation k s m p q).eval (z ^ m)) = 0
  rw [← eval₂_at_apply]
  simpa using shortRelation_eval_zero (z : ZMod D) k s m p q hk' hs'

/- The degree parameters remain those of the integer polynomials. Thus the
map identity still applies when the second polynomial becomes constant. -/
theorem monic_resultant_ne_zero_of_constant_map {K : Type*} [Field K]
    (F J : ℤ[X]) (hF : F.Monic) (φ : ℤ →+* K)
    (c : K) (hc : c ≠ 0) (hJ : J.map φ = C c) :
    F.resultant J ≠ 0 := by
  have hm : resultant (F.map φ) (J.map φ) F.natDegree J.natDegree ≠ 0 := by
    rw [hJ, resultant_C_right]
    simp only [coeff_map, coeff_natDegree, hF.leadingCoeff, map_one, one_pow, one_mul]
    exact pow_ne_zero _ hc
  intro he
  apply hm
  rw [resultant_map_map, he, map_zero]

theorem resultant_shortRelation_ne_zero (F : ℤ[X]) (hF : F.Monic)
    (k s m p q : ℕ) (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) :
    F.resultant (shortRelation k s m p q) ≠ 0 := by
  by_cases hle : s * q ≤ k * p
  · apply monic_resultant_ne_zero_of_constant_map F (shortRelation k s m p q) hF
      (Int.castRingHom (ZMod 3)) (-(2 : ZMod 3) ^ (m * p))
    · exact neg_ne_zero.mpr (pow_ne_zero _ (by decide))
    · have hu : m * q ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hm hq)
      have hthree : (Int.castRingHom (ZMod 3)) ((3 : ℤ) ^ (m * q)) = 0 := by
        simp only [map_pow, map_ofNat]
        rw [show (3 : ZMod 3) = 0 by decide, zero_pow hu]
      have htwo : (Int.castRingHom (ZMod 3)) ((2 : ℤ) ^ (m * p)) =
          (2 : ZMod 3) ^ (m * p) := by simp only [map_pow, map_ofNat]
      simp only [shortRelation, hle, ↓reduceIte, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hthree, htwo,
        map_zero, zero_mul, zero_sub, map_neg]
  · apply monic_resultant_ne_zero_of_constant_map F (shortRelation k s m p q) hF
      (Int.castRingHom (ZMod 2)) (-(3 : ZMod 2) ^ (m * q))
    · exact neg_ne_zero.mpr (pow_ne_zero _ (by decide))
    · have hu : m * p ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hm hp)
      have htwo : (Int.castRingHom (ZMod 2)) ((2 : ℤ) ^ (m * p)) = 0 := by
        simp only [map_pow, map_ofNat]
        rw [show (2 : ZMod 2) = 0 by decide, zero_pow hu]
      have hthree : (Int.castRingHom (ZMod 2)) ((3 : ℤ) ^ (m * q)) =
          (3 : ZMod 2) ^ (m * q) := by simp only [map_pow, map_ofNat]
      simp only [shortRelation, hle, ↓reduceIte, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hthree, htwo,
        map_zero, zero_mul, zero_sub, map_neg]

theorem eval_common_dvd_resultant (F J : ℤ[X]) (hF : F.Monic)
    (z d : ℤ) (hf : d ∣ F.eval z) (hj : d ∣ J.eval z) :
    d ∣ F.resultant J := by
  by_cases hd : F.natDegree = 0
  · have he : F = 1 := eq_one_of_monic_natDegree_zero hF hd
    subst F
    simpa using hf
  · obtain ⟨P, Q, _, _, he⟩ :=
      exists_mul_add_mul_eq_C_resultant F J le_rfl le_rfl (Or.inl hd)
    have hv : F.eval z * P.eval z + J.eval z * Q.eval z = F.resultant J := by
      simpa only [eval_add, eval_mul, eval_C] using congrArg (fun H : ℤ[X] => H.eval z) he
    rw [← hv]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hj _)

theorem gcd_dvd_resultant (F : ℤ[X]) (hF : F.Monic)
    (D k s m p q : ℕ) (z : ℤ)
    (hk : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (D : ℤ) (z ^ s) 3) :
    Nat.gcd D (F.eval (z ^ m)).natAbs ∣
      (F.resultant (shortRelation k s m p q)).natAbs := by
  let G := Nat.gcd D (F.eval (z ^ m)).natAbs
  have hGD : (G : ℤ) ∣ (D : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hGF : (G : ℤ) ∣ F.eval (z ^ m) :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hGJ : (G : ℤ) ∣ (shortRelation k s m p q).eval (z ^ m) :=
    hGD.trans (shortRelation_eval_dvd D k s m p q z hk hs)
  exact Int.natCast_dvd.mp
    (eval_common_dvd_resultant F _ hF (z ^ m) G hGF hGJ)

theorem resultant_natAbs_pos (F : ℤ[X]) (hF : F.Monic)
    (k s m p q : ℕ) (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) :
    0 < (F.resultant (shortRelation k s m p q)).natAbs :=
  Int.natAbs_pos.mpr (resultant_shortRelation_ne_zero F hF k s m p q hm hp hq)

theorem gcd_le_resultant (F : ℤ[X]) (hF : F.Monic)
    (D k s m p q : ℕ) (z : ℤ)
    (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (hk : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (D : ℤ) (z ^ s) 3) :
    Nat.gcd D (F.eval (z ^ m)).natAbs ≤
      (F.resultant (shortRelation k s m p q)).natAbs :=
  Nat.le_of_dvd (resultant_natAbs_pos F hF k s m p q hm hp hq)
    (gcd_dvd_resultant F hF D k s m p q z hk hs)

#print axioms short_power_relation
#print axioms shortRelation_eval_zero
#print axioms shortRelation_eval_dvd
#print axioms monic_resultant_ne_zero_of_constant_map
#print axioms resultant_shortRelation_ne_zero
#print axioms eval_common_dvd_resultant
#print axioms gcd_dvd_resultant
#print axioms resultant_natAbs_pos
#print axioms gcd_le_resultant

end CollatzConjecture.JointResultantCertificates

/-!
# Joint-resultant denominator obstruction

This instantiates the existing factor-cost theorem with proved, computable,
nonzero resultant bounds. The actual rank-polynomial divisor and its
factorization remain explicit inputs.
-/

namespace CollatzConjecture.JointResultantCertificates

open Polynomial
open scoped BigOperators

theorem polynomial_factor_resultant_bound {ι : Type*}
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ)
    (P Q : ℤ[X]) (z : ℤ) (k s : ℕ) {D b : ℕ}
    (hD : 0 < D) (hb : b ∣ D) (hAQ : ((D / b : ℕ) : ℤ) ∣ Q.eval z)
    (hk : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (D : ℤ) (z ^ s) 3)
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ k - C 2 ∣ P * Q - ∏ i ∈ t, (F i).comp (X ^ m i)) :
    D / b ≤ ∏ i ∈ t, ((F i).resultant (shortRelation k s (m i) (p i) (q i))).natAbs := by
  classical
  apply (JointFactorGcd.polynomial_factor_bound t F m P Q z k
    hD (Nat.div_dvd_of_dvd hb) hAQ hk hfactor).trans
  apply Finset.prod_le_prod
  intro i hi
  exact gcd_le_resultant (F i) (hF i hi) D k s (m i) (p i) (q i) z
    (hm i hi) (hp i hi) (hq i hi) hk hs

theorem denominator_le_resultant_product {ι : Type*}
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ)
    (P Q : ℤ[X]) (z : ℤ) (k s : ℕ) {D b : ℕ}
    (hD : 0 < D) (hb : b ∣ D) (hAQ : ((D / b : ℕ) : ℤ) ∣ Q.eval z)
    (hk : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (D : ℤ) (z ^ s) 3)
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ k - C 2 ∣ P * Q - ∏ i ∈ t, (F i).comp (X ^ m i)) :
    D ≤ b * ∏ i ∈ t, ((F i).resultant (shortRelation k s (m i) (p i) (q i))).natAbs := by
  have hbound := polynomial_factor_resultant_bound t F m p q P Q z k s
    hD hb hAQ hk hs hF hm hp hq hfactor
  calc
    D = D / b * b := (Nat.div_mul_cancel hb).symm
    _ ≤ (∏ i ∈ t, ((F i).resultant (shortRelation k s (m i) (p i) (q i))).natAbs) * b :=
      Nat.mul_le_mul_right b hbound
    _ = _ := Nat.mul_comm _ _

theorem quotient_log_le_sum_resultants {ι : Type*}
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ)
    (P Q : ℤ[X]) (z : ℤ) (k s : ℕ) {D b : ℕ}
    (hD : 0 < D) (hb : b ∣ D) (hAQ : ((D / b : ℕ) : ℤ) ∣ Q.eval z)
    (hk : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (D : ℤ) (z ^ s) 3)
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ k - C 2 ∣ P * Q - ∏ i ∈ t, (F i).comp (X ^ m i)) :
    Real.log ((D / b : ℕ) : ℝ) ≤ ∑ i ∈ t,
      Real.log (((F i).resultant (shortRelation k s (m i) (p i) (q i))).natAbs : ℝ) := by
  classical
  have hbpos : 0 < b := by
    by_contra! hn
    have hbzero : b = 0 := by omega
    have hDzero : D = 0 := by simpa [hbzero] using hb
    omega
  have hA : (0 : ℕ) < D / b :=
    Nat.div_pos (Nat.le_of_dvd hD hb) hbpos
  exact JointFactorGcd.log_le_sum_cost_of_prod_bound t
    (fun i => ((F i).resultant (shortRelation k s (m i) (p i) (q i))).natAbs)
    (fun i => Real.log (((F i).resultant (shortRelation k s (m i) (p i) (q i))).natAbs : ℝ))
    hA (fun i hi => resultant_natAbs_pos (F i) (hF i hi) k s (m i) (p i) (q i)
      (hm i hi) (hp i hi) (hq i hi))
    (polynomial_factor_resultant_bound t F m p q P Q z k s hD hb hAQ hk hs hF hm hp hq hfactor)
    (fun _ _ => le_rfl)

theorem denominator_ne_one_of_resultant_product_lt {ι : Type*}
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ)
    (P Q : ℤ[X]) (z : ℤ) (k s : ℕ) {D b : ℕ}
    (hD : 0 < D) (hb : b ∣ D) (hAQ : ((D / b : ℕ) : ℤ) ∣ Q.eval z)
    (hk : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (D : ℤ) (z ^ s) 3)
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ k - C 2 ∣ P * Q - ∏ i ∈ t, (F i).comp (X ^ m i))
    (hsmall : (∏ i ∈ t, ((F i).resultant
      (shortRelation k s (m i) (p i) (q i))).natAbs) < D) :
    b ≠ 1 := by
  intro he
  have hbound := denominator_le_resultant_product t F m p q P Q z k s
    hD hb hAQ hk hs hF hm hp hq hfactor
  rw [he, one_mul] at hbound
  omega

theorem cycleRoot_den_ne_one_of_resultant_product_lt {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ)
    (P Q : ℤ[X]) (z : ℤ)
    (hAQ : ((cycleDenominatorNat w / (cycleRoot w).den : ℕ) : ℤ) ∣ Q.eval z)
    (hk : Int.ModEq (cycleDenominatorNat w : ℤ) (z ^ w.length) 2)
    (hs : Int.ModEq (cycleDenominatorNat w : ℤ) (z ^ w.sum) 3)
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ w.length - C 2 ∣
      P * Q - ∏ i ∈ t, (F i).comp (X ^ m i))
    (hsmall : (∏ i ∈ t, ((F i).resultant
      (shortRelation w.length w.sum (m i) (p i) (q i))).natAbs) <
        cycleDenominatorNat w) :
    (cycleRoot w).den ≠ 1 := by
  have hb : (cycleRoot w).den ∣ cycleDenominatorNat w := by
    rw [cycleRoot_den w hd]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hD : 0 < cycleDenominatorNat w := by
    have hcast := cycleDenominatorNat_cast w hd
    omega
  exact denominator_ne_one_of_resultant_product_lt t F m p q P Q z w.length w.sum
    hD hb hAQ hk hs hF hm hp hq hfactor hsmall

#print axioms polynomial_factor_resultant_bound
#print axioms denominator_le_resultant_product
#print axioms quotient_log_le_sum_resultants
#print axioms denominator_ne_one_of_resultant_product_lt
#print axioms cycleRoot_den_ne_one_of_resultant_product_lt

end CollatzConjecture.JointResultantCertificates

/-!
# Joint-resultant bounds for actual cycle words

The canonical rank polynomial, modular lift and numerator divisor are supplied
by CycleRankPolynomial. This file retains only the stated factorization and
the explicit resultant-size comparison.
-/

namespace CollatzConjecture.ActualCycleResultants

open Polynomial
open scoped BigOperators
open JointResultantCertificates

theorem actual_quotient_resultant_bound {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ) (P : ℤ[X])
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ w.length - C 2 ∣ P * CycleRankPolynomial.polynomial w -
      ∏ i ∈ t, (F i).comp (X ^ m i)) :
    cycleDenominatorNat w / (cycleRoot w).den ≤
      ∏ i ∈ t, ((F i).resultant
        (shortRelation w.length w.sum (m i) (p i) (q i))).natAbs := by
  classical
  obtain ⟨a, ha2, ha3, hbound⟩ :=
    CycleRankPolynomial.actual_factor_bound w hd hcop t F m P hfactor
  apply hbound.trans
  apply Finset.prod_le_prod
  intro i hi
  exact gcd_le_resultant (F i) (hF i hi) (cycleDenominatorNat w)
    w.length w.sum (m i) (p i) (q i) a (hm i hi) (hp i hi) (hq i hi) ha2 ha3

theorem actual_denominator_resultant_bound {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ) (P : ℤ[X])
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ w.length - C 2 ∣ P * CycleRankPolynomial.polynomial w -
      ∏ i ∈ t, (F i).comp (X ^ m i)) :
    cycleDenominatorNat w ≤ (cycleRoot w).den *
      ∏ i ∈ t, ((F i).resultant
        (shortRelation w.length w.sum (m i) (p i) (q i))).natAbs := by
  have hb : (cycleRoot w).den ∣ cycleDenominatorNat w := by
    rw [cycleRoot_den w hd]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hbound := actual_quotient_resultant_bound w hd hcop t F m p q P
    hF hm hp hq hfactor
  calc
    cycleDenominatorNat w =
        cycleDenominatorNat w / (cycleRoot w).den * (cycleRoot w).den :=
      (Nat.div_mul_cancel hb).symm
    _ ≤ (∏ i ∈ t, ((F i).resultant
          (shortRelation w.length w.sum (m i) (p i) (q i))).natAbs) * (cycleRoot w).den :=
      Nat.mul_le_mul_right _ hbound
    _ = _ := Nat.mul_comm _ _

theorem actual_cycleRoot_den_ne_one {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ) (P : ℤ[X])
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ w.length - C 2 ∣ P * CycleRankPolynomial.polynomial w -
      ∏ i ∈ t, (F i).comp (X ^ m i))
    (hsmall : (∏ i ∈ t, ((F i).resultant
      (shortRelation w.length w.sum (m i) (p i) (q i))).natAbs) <
        cycleDenominatorNat w) :
    (cycleRoot w).den ≠ 1 := by
  intro he
  have hbound := actual_denominator_resultant_bound w hd hcop t F m p q P
    hF hm hp hq hfactor
  rw [he, one_mul] at hbound
  omega

theorem actual_log_resultant_bound {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (t : Finset ι) (F : ι → ℤ[X]) (m p q : ι → ℕ) (P : ℤ[X])
    (hF : ∀ i ∈ t, (F i).Monic)
    (hm : ∀ i ∈ t, 0 < m i) (hp : ∀ i ∈ t, 0 < p i)
    (hq : ∀ i ∈ t, 0 < q i)
    (hfactor : X ^ w.length - C 2 ∣ P * CycleRankPolynomial.polynomial w -
      ∏ i ∈ t, (F i).comp (X ^ m i)) :
    Real.log ((cycleDenominatorNat w / (cycleRoot w).den : ℕ) : ℝ) ≤
      ∑ i ∈ t, Real.log (((F i).resultant
        (shortRelation w.length w.sum (m i) (p i) (q i))).natAbs : ℝ) := by
  apply CycleRankPolynomial.actual_factor_log_cost w hd hcop t F m
    (fun i => Real.log (((F i).resultant
      (shortRelation w.length w.sum (m i) (p i) (q i))).natAbs : ℝ)) P hfactor
  intro a ha2 ha3 i hi
  have hpos : 0 < Nat.gcd (cycleDenominatorNat w) ((F i).eval (a ^ m i)).natAbs :=
    Nat.gcd_pos_of_pos_left _ (CycleRankPolynomial.denominator_pos w hd)
  have hbound := gcd_le_resultant (F i) (hF i hi) (cycleDenominatorNat w)
    w.length w.sum (m i) (p i) (q i) a (hm i hi) (hp i hi) (hq i hi) ha2 ha3
  exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hbound)

#print axioms actual_quotient_resultant_bound
#print axioms actual_denominator_resultant_bound
#print axioms actual_cycleRoot_den_ne_one
#print axioms actual_log_resultant_bound

end CollatzConjecture.ActualCycleResultants
