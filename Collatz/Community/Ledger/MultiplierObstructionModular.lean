import Mathlib
import Collatz.Community.Ledger.MultiplierObstructionData
import Collatz.Community.Ledger.KummerRMSBound

namespace CollatzConjecture.MultiplierObstructionWitness

open Polynomial
open scoped BigOperators

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

def certificateModulus : Fin 4 → ℕ :=
  ![31570838903012423473107657812839,
    505133422448198702117806553894905,
    2069026498347821785155160579712613889,
    142182418319380681493565228632991582248201355265]

def certificateRoot : Fin 4 → ℕ :=
  ![13248562167645223190923490513960,
    378452423927187739039058843453297,
    1041628511541255583606819192834687058,
    28238505849654686947935309427095529652509223592]

def obstructionModulus : ℕ :=
  Nat.lcm (Nat.lcm (certificateModulus 0) (certificateModulus 1))
    (Nat.lcm (certificateModulus 2) (certificateModulus 3))

set_option maxRecDepth 200000 in
theorem root_certificate (i : Fin 4) :
    (certificateRoot i : ZMod (certificateModulus i)) ^ 253 = 2 := by
  fin_cases i <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem evaluation_certificate (i : Fin 4) :
    (∑ r ∈ Finset.range 253,
      (2 : ZMod (certificateModulus i)) ^ height r *
        (certificateRoot i : ZMod (certificateModulus i)) ^ r) = 0 := by
  fin_cases i <;> decide

theorem rankPolynomial_eval₂_eq_sum (M v : ℕ) :
    rankPolynomial.eval₂ (Int.castRingHom (ZMod M)) (v : ZMod M) =
      ∑ r ∈ Finset.range 253,
        (2 : ZMod M) ^ height r * (v : ZMod M) ^ r := by
  simp only [rankPolynomial, eval₂_finsetSum, eval₂_monomial, map_pow, map_ofNat]

theorem root_certificate_int (i : Fin 4) :
    Int.ModEq (certificateModulus i : ℤ) ((certificateRoot i : ℤ) ^ 253) 2 := by
  apply (ZMod.intCast_eq_intCast_iff _ _ (certificateModulus i)).mp
  simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using root_certificate i

theorem evaluation_certificate_dvd (i : Fin 4) :
    (certificateModulus i : ℤ) ∣ rankPolynomial.eval (certificateRoot i : ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (certificateModulus i)).mp
  have he :
      ((rankPolynomial.eval (certificateRoot i : ℤ) : ℤ) :
        ZMod (certificateModulus i)) =
        rankPolynomial.eval₂ (Int.castRingHom (ZMod (certificateModulus i)))
          (certificateRoot i : ZMod (certificateModulus i)) := by
    change (Int.castRingHom (ZMod (certificateModulus i)))
      (rankPolynomial.eval (certificateRoot i : ℤ)) = _
    rw [← Polynomial.eval₂_at_apply]
    simp only [map_natCast]
  rw [he, rankPolynomial_eval₂_eq_sum]
  exact evaluation_certificate i

theorem obstructionModulus_value :
    obstructionModulus =
      938283700707388273252436123039669012042850410572357305552520768438341503148223953168704921235540117862077240082498891383222487125445724997934404515 := by
  decide

theorem obstructionModulus_gt_denominator : shapeDenominator < obstructionModulus := by
  decide

theorem obstructionModulus_coprime_denominator :
    Nat.Coprime obstructionModulus shapeDenominator := by
  decide

/-- Each independent modular root forces a full prime-power divisor of the
resultant for every integer multiplier. No primality is required. -/
theorem modulus_dvd_remainder_resultant (P : ℤ[X]) (i : Fin 4) :
    certificateModulus i ∣
      ((KummerResultant.binomial 253).resultant
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253)).natAbs := by
  exact KummerNorm.common_divisor_dvd_resultant 253 (by decide) P rankPolynomial
    (certificateModulus i) (certificateModulus i) (certificateRoot i : ℤ)
    (root_certificate_int i) (dvd_refl _) (evaluation_certificate_dvd i)

theorem obstructionModulus_dvd_remainder_resultant (P : ℤ[X]) :
    obstructionModulus ∣
      ((KummerResultant.binomial 253).resultant
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253)).natAbs := by
  exact Nat.lcm_dvd
    (Nat.lcm_dvd (modulus_dvd_remainder_resultant P 0)
      (modulus_dvd_remainder_resultant P 1))
    (Nat.lcm_dvd (modulus_dvd_remainder_resultant P 2)
      (modulus_dvd_remainder_resultant P 3))

/-- Every nonzero admitted multiplier has energy above the same arithmetic
threshold, even though its coefficients are unrestricted integers. -/
theorem all_multiplier_energy_lower_bound
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < 253)
    (t : ℝ) (ht : t ^ 253 = 2) :
    (obstructionModulus : ℝ) ^ 2 ≤
      KummerParseval.energy 253 t
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253) ^ 253 := by
  have hres := KummerNorm.product_remainder_resultant_ne_zero 253 (by decide)
    P rankPolynomial hP rankPolynomial_ne_zero hPdeg rankPolynomial_natDegree_lt
  have hle : obstructionModulus ≤
      ((KummerResultant.binomial 253).resultant
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hres)
      (obstructionModulus_dvd_remainder_resultant P)
  have hleR : (obstructionModulus : ℝ) ≤
      (((KummerResultant.binomial 253).resultant
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253)).natAbs : ℝ) := by
    exact_mod_cast hle
  exact (pow_le_pow_left₀ (Nat.cast_nonneg obstructionModulus) hleR 2).trans
    (KummerNorm.resultant_sq_le_energy 253 (by decide) _
      (KummerNorm.remainder_natDegree_lt 253 (by decide) P rankPolynomial) t ht)

theorem all_multiplier_energy_gt_denominator
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < 253)
    (t : ℝ) (ht : t ^ 253 = 2) :
    (shapeDenominator : ℝ) ^ 2 <
      KummerParseval.energy 253 t
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253) ^ 253 := by
  have hDL : (shapeDenominator : ℝ) < (obstructionModulus : ℝ) := by
    exact_mod_cast obstructionModulus_gt_denominator
  have hs : (shapeDenominator : ℝ) ^ 2 < (obstructionModulus : ℝ) ^ 2 := by
    exact (sq_lt_sq₀ (Nat.cast_nonneg shapeDenominator)
      (Nat.cast_nonneg obstructionModulus)).2 hDL
  exact hs.trans_le (all_multiplier_energy_lower_bound P hP hPdeg t ht)

end CollatzConjecture.MultiplierObstructionWitness
