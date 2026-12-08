import Mathlib
import Collatz.Community.Ledger.KummerRMSBound
import Collatz.Community.Ledger.KummerEnergyScale
import Collatz.Community.Ledger.CycleRankFactorCosts
import Collatz.Community.Ledger.ShiftPolynomialRemainder

namespace CollatzConjecture.CycleRankEnergy

open Polynomial
open scoped BigOperators

theorem word_length_pos (w : List ℕ) (hd : 0 < cycleDenominator w) :
    0 < w.length :=
  List.length_pos_iff.mpr (CycleRankPolynomial.word_nonempty w hd)

theorem rank_natDegree_lt (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) :
    (CycleRankPolynomial.polynomial w).natDegree < w.length := by
  have h := CycleRankPolynomial.degree_lt w hd
  rw [Polynomial.degree_eq_natDegree (CycleRankPolynomial.polynomial_ne_zero w hd hcop)] at h
  exact_mod_cast h

noncomputable def remainderEnergy (w : List ℕ) (P : ℤ[X]) (t : ℝ) : ℝ :=
  KummerParseval.energy w.length t
    ((P * CycleRankPolynomial.polynomial w) %ₘ KummerResultant.binomial w.length)

/-- The rank polynomial, its modular root and its cancelled divisor are all
derived from the actual word. -/
theorem actual_denominator_energy_bound
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (P : ℤ[X]) (hP : P ≠ 0)
    (hPdeg : P.natDegree < w.length) (t : ℝ) (ht : t ^ w.length = 2) :
    (cycleDenominatorNat w : ℝ) ^ 2 ≤
      ((cycleRoot w).den : ℝ) ^ 2 * (remainderEnergy w P t) ^ w.length := by
  obtain ⟨a, ha2, _, hdiv⟩ := CycleRankPolynomial.exists_lift w hd hcop
  have hAD : cycleDenominatorNat w / (cycleRoot w).den ∣ cycleDenominatorNat w := by
    rw [CycleRankPolynomial.cancelled_factor_eq_gcd w hd]
    exact Nat.gcd_dvd_left _ _
  have hb := KummerNorm.common_divisor_energy_bound
    w.length (word_length_pos w hd) P (CycleRankPolynomial.polynomial w)
    hP (CycleRankPolynomial.polynomial_ne_zero w hd hcop)
    hPdeg (rank_natDegree_lt w hd hcop)
    (cycleDenominatorNat w) (cycleDenominatorNat w / (cycleRoot w).den)
    a ha2 hAD hdiv t ht
  have hprod : (cycleRoot w).den *
      (cycleDenominatorNat w / (cycleRoot w).den) = cycleDenominatorNat w := by
    rw [CycleRankPolynomial.cancelled_factor_eq_gcd w hd, cycleRoot_den w hd]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hreal : (cycleDenominatorNat w : ℝ) = ((cycleRoot w).den : ℝ) *
      ((cycleDenominatorNat w / (cycleRoot w).den : ℕ) : ℝ) := by
    exact_mod_cast hprod.symm
  calc
    (cycleDenominatorNat w : ℝ) ^ 2 =
        ((cycleRoot w).den : ℝ) ^ 2 *
          (((cycleDenominatorNat w / (cycleRoot w).den : ℕ) : ℝ) ^ 2) := by
      rw [hreal]
      ring
    _ ≤ ((cycleRoot w).den : ℝ) ^ 2 * (remainderEnergy w P t) ^ w.length :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem nonintegral_of_energy_lt
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (P : ℤ[X]) (hP : P ≠ 0)
    (hPdeg : P.natDegree < w.length) (t : ℝ) (ht : t ^ w.length = 2)
    (hsmall : (remainderEnergy w P t) ^ w.length <
      (cycleDenominatorNat w : ℝ) ^ 2) :
    (cycleRoot w).den ≠ 1 := by
  intro hint
  have hb := actual_denominator_energy_bound w hd hcop P hP hPdeg t ht
  simp only [hint, Nat.cast_one, one_pow, one_mul] at hb
  exact (not_lt_of_ge hb) hsmall

/-- The low residues receive twice the wrapped coefficient. -/
noncomputable def shiftCoefficient (w : List ℕ) (h r : ℕ) : ℤ :=
  if r < h then
    2 * (CycleRankPolynomial.polynomial w).coeff (r + w.length - h) -
      (CycleRankPolynomial.polynomial w).coeff r
  else
    (CycleRankPolynomial.polynomial w).coeff (r - h) -
      (CycleRankPolynomial.polynomial w).coeff r

noncomputable def shiftEnergy (w : List ℕ) (h : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range w.length, t ^ (2 * r) * (shiftCoefficient w h r : ℝ) ^ 2

theorem remainderEnergy_shift_eq
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (h : ℕ) (hh : h < w.length) (t : ℝ) :
    remainderEnergy w (X ^ h - 1) t = shiftEnergy w h t := by
  unfold remainderEnergy KummerParseval.energy shiftEnergy
  apply Finset.sum_congr rfl
  intro r hr
  have hc :
      (((X ^ h - 1) * CycleRankPolynomial.polynomial w) %ₘ
        KummerResultant.binomial w.length).coeff r = shiftCoefficient w h r := by
    simpa only [KummerResultant.binomial, shiftCoefficient] using
      ShiftPolynomialRemainder.coeff_shift_remainder
        (CycleRankPolynomial.polynomial w) w.length h r
        (word_length_pos w hd) hh (rank_natDegree_lt w hd hcop)
        (Finset.mem_range.mp hr)
  rw [hc]

theorem shift_denominator_energy_bound
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (h : ℕ) (hh0 : 0 < h)
    (hh : h < w.length) (t : ℝ) (ht : t ^ w.length = 2) :
    (cycleDenominatorNat w : ℝ) ^ 2 ≤
      ((cycleRoot w).den : ℝ) ^ 2 * (shiftEnergy w h t) ^ w.length := by
  have hm : (X ^ h - (1 : ℤ[X])).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) hh0.ne'
  have hdeg : (X ^ h - (1 : ℤ[X])).natDegree < w.length := by
    have hnat : (X ^ h - (1 : ℤ[X])).natDegree = h := by
      simpa only [Polynomial.C_1] using
        (Polynomial.natDegree_X_pow_sub_C (n := h) (1 : ℤ))
    rw [hnat]
    exact hh
  have hb := actual_denominator_energy_bound w hd hcop
    (X ^ h - 1) hm.ne_zero hdeg t ht
  rw [remainderEnergy_shift_eq w hd hcop h hh t] at hb
  exact hb

theorem nonintegral_of_shift_energy_lt
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (h : ℕ) (hh0 : 0 < h)
    (hh : h < w.length) (t : ℝ) (ht : t ^ w.length = 2)
    (hsmall : (shiftEnergy w h t) ^ w.length <
      (cycleDenominatorNat w : ℝ) ^ 2) :
    (cycleRoot w).den ≠ 1 := by
  intro hint
  have hb := shift_denominator_energy_bound w hd hcop h hh0 hh t ht
  simp only [hint, Nat.cast_one, one_pow, one_mul] at hb
  exact (not_lt_of_ge hb) hsmall

end CollatzConjecture.CycleRankEnergy

namespace CollatzConjecture.CycleRankEnergyRMS

open scoped BigOperators

private theorem denominator_pos_real (w : List ℕ)
    (hd : 0 < cycleDenominator w) : 0 < (cycleDenominatorNat w : ℝ) := by
  have h : 0 < (cycleDenominatorNat w : ℤ) := by
    rw [cycleDenominatorNat_cast w hd]
    exact hd
  exact_mod_cast h

private theorem positive_energy_of_sq_bound (k : ℕ) (hk : 0 < k)
    {D b E : ℝ} (hD : 0 < D) (hE : 0 ≤ E)
    (h : D ^ 2 ≤ b ^ 2 * E ^ k) : 0 < E := by
  by_contra hp
  have hz : E = 0 := le_antisymm (le_of_not_gt hp) hE
  have hDsq : 0 < D ^ 2 := pow_pos hD _
  have hle : D ^ 2 ≤ 0 := by simpa [hz, hk.ne'] using h
  exact (not_le_of_gt hDsq) hle

private theorem lower_bound_of_sq_bound (k : ℕ) (hk : 0 < k)
    {D b E : ℝ} (hD : 0 < D) (hb : 0 < b) (hE : 0 ≤ E)
    (h : D ^ 2 ≤ b ^ 2 * E ^ k) :
    D / E ^ ((k : ℝ) / 2) ≤ b := by
  exact (KummerEnergyScale.sq_bound_iff_div_le k hD.le hb
    (positive_energy_of_sq_bound k hk hD hE h)).mp h

private theorem remainderEnergy_nonneg (w : List ℕ) (P : Polynomial ℤ)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ CycleRankEnergy.remainderEnergy w P t := by
  unfold CycleRankEnergy.remainderEnergy KummerParseval.energy
  exact Finset.sum_nonneg fun r _ =>
    mul_nonneg (pow_nonneg ht _) (sq_nonneg _)

theorem remainderEnergy_pos
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hPdeg : P.natDegree < w.length) (t : ℝ) (ht0 : 0 < t)
    (ht : t ^ w.length = 2) : 0 < CycleRankEnergy.remainderEnergy w P t := by
  exact positive_energy_of_sq_bound w.length (CycleRankEnergy.word_length_pos w hd)
    (denominator_pos_real w hd) (remainderEnergy_nonneg w P t ht0.le)
    (CycleRankEnergy.actual_denominator_energy_bound w hd hcop P hP hPdeg t ht)

theorem denominator_lower_bound
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hPdeg : P.natDegree < w.length) (t : ℝ) (ht0 : 0 < t)
    (ht : t ^ w.length = 2) :
    (cycleDenominatorNat w : ℝ) /
      (CycleRankEnergy.remainderEnergy w P t) ^ ((w.length : ℝ) / 2) ≤
        ((cycleRoot w).den : ℝ) := by
  apply lower_bound_of_sq_bound w.length (CycleRankEnergy.word_length_pos w hd)
    (denominator_pos_real w hd)
  · exact_mod_cast (cycleRoot w).den_pos
  · exact remainderEnergy_nonneg w P t ht0.le
  · exact CycleRankEnergy.actual_denominator_energy_bound w hd hcop P hP hPdeg t ht

noncomputable def canonicalEnergy (w : List ℕ) (P : Polynomial ℤ) : ℝ :=
  ∑ r ∈ Finset.range w.length,
    (2 : ℝ) ^ (((2 * r : ℕ) : ℝ) / (w.length : ℝ)) *
      (((P * CycleRankPolynomial.polynomial w) %ₘ
        KummerResultant.binomial w.length).coeff r : ℝ) ^ 2

theorem canonicalEnergy_eq_remainderEnergy (w : List ℕ) (P : Polynomial ℤ) :
    canonicalEnergy w P =
      CycleRankEnergy.remainderEnergy w P (KummerEnergyScale.canonicalRoot w.length) := by
  exact (KummerEnergyScale.energy_canonicalRoot w.length _).symm

theorem canonicalEnergy_pos
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hPdeg : P.natDegree < w.length) : 0 < canonicalEnergy w P := by
  rw [canonicalEnergy_eq_remainderEnergy]
  exact remainderEnergy_pos w hd hcop P hP hPdeg _
    (KummerEnergyScale.canonicalRoot_pos _)
    (KummerEnergyScale.canonicalRoot_pow _ (CycleRankEnergy.word_length_pos w hd))

theorem canonical_denominator_lower_bound
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hPdeg : P.natDegree < w.length) :
    (cycleDenominatorNat w : ℝ) / (canonicalEnergy w P) ^ ((w.length : ℝ) / 2) ≤
      ((cycleRoot w).den : ℝ) := by
  rw [canonicalEnergy_eq_remainderEnergy]
  exact denominator_lower_bound w hd hcop P hP hPdeg _
    (KummerEnergyScale.canonicalRoot_pos _)
    (KummerEnergyScale.canonicalRoot_pow _ (CycleRankEnergy.word_length_pos w hd))

theorem canonical_denominator_gt_one
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hPdeg : P.natDegree < w.length)
    (hsmall : (canonicalEnergy w P) ^ ((w.length : ℝ) / 2) <
      (cycleDenominatorNat w : ℝ)) : 1 < (cycleRoot w).den := by
  have hp : 0 < (canonicalEnergy w P) ^ ((w.length : ℝ) / 2) :=
    Real.rpow_pos_of_pos (canonicalEnergy_pos w hd hcop P hP hPdeg) _
  have hr : (1 : ℝ) <
      (cycleDenominatorNat w : ℝ) / (canonicalEnergy w P) ^ ((w.length : ℝ) / 2) :=
    (lt_div_iff₀ hp).2 (by simpa only [one_mul] using hsmall)
  have hb := lt_of_lt_of_le hr
    (canonical_denominator_lower_bound w hd hcop P hP hPdeg)
  exact_mod_cast hb

theorem canonical_nonintegrality
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hPdeg : P.natDegree < w.length)
    (hsmall : (canonicalEnergy w P) ^ ((w.length : ℝ) / 2) <
      (cycleDenominatorNat w : ℝ)) :
    ¬ ∃ z : ℤ, (z : ℚ) = cycleRoot w := by
  intro ⟨z, hz⟩
  have hb := canonical_denominator_gt_one w hd hcop P hP hPdeg hsmall
  have hone : (cycleRoot w).den = 1 := by rw [← hz]; simp
  omega

noncomputable def canonicalShiftEnergy (w : List ℕ) (h : ℕ) : ℝ :=
  ∑ r ∈ Finset.range w.length,
    (2 : ℝ) ^ (((2 * r : ℕ) : ℝ) / (w.length : ℝ)) *
      (CycleRankEnergy.shiftCoefficient w h r : ℝ) ^ 2

theorem canonicalShiftEnergy_eq_shiftEnergy (w : List ℕ) (h : ℕ) :
    canonicalShiftEnergy w h =
      CycleRankEnergy.shiftEnergy w h (KummerEnergyScale.canonicalRoot w.length) := by
  simp only [canonicalShiftEnergy, CycleRankEnergy.shiftEnergy,
    KummerEnergyScale.canonicalRoot_pow_even]

theorem canonical_shift_denominator_lower_bound
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (h : ℕ) (hh0 : 0 < h)
    (hh : h < w.length) :
    (cycleDenominatorNat w : ℝ) / (canonicalShiftEnergy w h) ^ ((w.length : ℝ) / 2) ≤
      ((cycleRoot w).den : ℝ) := by
  rw [canonicalShiftEnergy_eq_shiftEnergy]
  have ht0 := KummerEnergyScale.canonicalRoot_pos w.length
  have ht := KummerEnergyScale.canonicalRoot_pow w.length (CycleRankEnergy.word_length_pos w hd)
  apply lower_bound_of_sq_bound w.length (CycleRankEnergy.word_length_pos w hd)
    (denominator_pos_real w hd)
  · exact_mod_cast (cycleRoot w).den_pos
  · unfold CycleRankEnergy.shiftEnergy
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (pow_nonneg ht0.le _) (sq_nonneg _)
  · exact CycleRankEnergy.shift_denominator_energy_bound w hd hcop h hh0 hh _ ht

end CollatzConjecture.CycleRankEnergyRMS
