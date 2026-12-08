import Mathlib
import Collatz.Community.Ledger.NormalizedRankPolynomial
import Collatz.Community.Ledger.AffineFrequencyBlock
import Collatz.Community.Ledger.DistinguishedCycleUnit
import Collatz.Community.Ledger.JointFactorCosts

/-!
# The actual cycle-word rank polynomial and its modular numerator

The normalized polynomial is constructed from the word's actual prefix sums.
Its modular evaluation supplies the divisor premise used by JointFactorCosts.
-/

namespace CollatzConjecture.CycleRankPolynomial

open Polynomial

def prefixData (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) : ℕ :=
  ((a :: v).take i.val).sum

noncomputable def polynomial : List ℕ → ℤ[X]
  | [] => 0
  | a :: v => NormalizedRankPolynomial.polynomial v.length (a :: v).sum (prefixData a v)

noncomputable def minimum : List ℕ → ℤ
  | [] => 0
  | a :: v => NormalizedRankPolynomial.baseline v.length (a :: v).sum (prefixData a v)

theorem word_nonempty (w : List ℕ) (hd : 0 < cycleDenominator w) : w ≠ [] := by
  rintro rfl
  simp [cycleDenominator] at hd

/-- Prefix numerators have exactly the inhomogeneous recurrence already formalized. -/
theorem prefix_numerator_step (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    (wordNumerator (w.take (i + 1)) : ℤ) =
      3 * (wordNumerator (w.take i) : ℤ) + (2 : ℤ) ^ (w.take i).sum := by
  rw [List.take_succ_eq_append_getElem hi, wordNumerator_append]
  simp [wordNumerator]

/-- The actual numerator is the sum of the chronological prefix monomials. -/
theorem numerator_sum (w : List ℕ) :
    (wordNumerator w : ℤ) =
      ∑ i ∈ Finset.range w.length,
        (3 : ℤ) ^ (w.length - 1 - i) * (2 : ℤ) ^ (w.take i).sum := by
  have hrec : ∀ i < w.length,
      (2 : ℤ) ^ ((fun _ : ℕ => 0) i) * (wordNumerator (w.take (i + 1)) : ℤ) =
        3 * (wordNumerator (w.take i) : ℤ) + (2 : ℤ) ^ (w.take i).sum := by
    intro i hi
    simpa using prefix_numerator_step w i hi
  have h := AffineFrequencyBlock.affine_endpoint_sum (fun _ => 0)
    (fun i => (wordNumerator (w.take i) : ℤ))
    (fun i => (2 : ℤ) ^ (w.take i).sum) w.length hrec
  simpa [wordNumerator] using h

theorem numerator_sum_fin (a : ℕ) (v : List ℕ) :
    (wordNumerator (a :: v) : ℤ) =
      ∑ i : Fin (v.length + 1),
        (3 : ℤ) ^ (v.length - i.val) * (2 : ℤ) ^ prefixData a v i := by
  simp only [prefixData]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (3 : ℤ) ^ (v.length - i) * (2 : ℤ) ^ ((a :: v).take i).sum)]
  simpa only [List.length_cons, Nat.add_sub_cancel] using numerator_sum (a :: v)

theorem degree_lt (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (polynomial w).degree < (w.length : WithBot ℕ) := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a v =>
    exact NormalizedRankPolynomial.degree_lt v.length (a :: v).sum (prefixData a v)

theorem coeff_zero (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) : (polynomial w).coeff 0 = 1 := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a v =>
    exact NormalizedRankPolynomial.coeff_zero v.length (a :: v).sum (prefixData a v) hcop.symm

theorem coeff_is_power (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (r : Fin w.length) :
    ∃ H : ℕ, (polynomial w).coeff r.val = (2 : ℤ) ^ H := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a v =>
    exact NormalizedRankPolynomial.coeff_is_power v.length (a :: v).sum
      (prefixData a v) hcop.symm r

theorem polynomial_ne_zero (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) : polynomial w ≠ 0 := by
  intro h
  have hc := coeff_zero w hd hcop
  simp [h] at hc

/-- N04: the actual polynomial evaluates to a unit multiple of the actual word numerator. -/
theorem evaluation_numerator {R : Type*} [CommRing R] (w : List ℕ) (hw : w ≠ [])
    (z : Rˣ) (hz2 : (z : R) ^ w.length = 2) (hz3 : (z : R) ^ w.sum = 3) :
    (polynomial w).eval₂ (Int.castRingHom R) (z : R) =
      ((z ^ (-minimum w) * (z ^ w.sum) ^ (1 - (w.length : ℤ)) : Rˣ) : R) *
        (wordNumerator w : R) := by
  cases w with
  | nil => contradiction
  | cons a v =>
    have hn := congrArg (Int.castRingHom R) (numerator_sum_fin a v)
    simp only [map_sum, map_mul, map_pow, map_ofNat, map_natCast] at hn
    have he := NormalizedRankPolynomial.evaluation_sum v.length (a :: v).sum
      (prefixData a v) z hz2 hz3
    rw [← hn] at he
    exact he

theorem denominator_pos (w : List ℕ) (hd : 0 < cycleDenominator w) :
    0 < cycleDenominatorNat w := by
  have h := cycleDenominatorNat_cast w hd
  omega

/-- The cancelled factor is exactly the numerator/denominator gcd. -/
theorem cancelled_factor_eq_gcd (w : List ℕ) (hd : 0 < cycleDenominator w) :
    cycleDenominatorNat w / (cycleRoot w).den =
      Nat.gcd (cycleDenominatorNat w) (wordNumerator w) := by
  rw [cycleRoot_den w hd]
  exact Nat.div_div_self (Nat.gcd_dvd_left _ _) (denominator_pos w hd).ne'

end CollatzConjecture.CycleRankPolynomial
