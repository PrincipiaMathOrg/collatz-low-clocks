import Mathlib
import Collatz.Community.Ledger.SmallDiscrepancyCoprimality

/-!
# Full denominator and triviality below discrepancy span one

A flat normalized rank profile is a geometric series. Its evaluation at the
distinguished modular root is a unit, so no part of the cycle denominator
cancels. Combining this with the proved small-span coprimality theorem
classifies every primitive integral word of span below one as [2].
-/

namespace CollatzConjecture.FlatRankCycleClassification

open Polynomial
open BinaryAlphabet
open SmallDiscrepancyCoprimality

private theorem height_zero (a : ℕ) (v : List ℕ)
    (hspan : SpanLt (a :: v) 1) (i : Fin (v.length + 1)) :
    NormalizedRankPolynomial.height v.length (a :: v).sum
      (CycleRankPolynomial.prefixData a v) i = 0 := by
  let A := CycleRankPolynomial.prefixData a v
  let s := (a :: v).sum
  have h := hspan i (NormalizedRankPolynomial.minPoint v.length s A)
  change NormalizedRankPolynomial.raw v.length s A i -
    NormalizedRankPolynomial.baseline v.length s A <
      (1 : ℤ) * ((v.length + 1 : ℕ) : ℤ) at h
  rw [one_mul, ← NormalizedRankPolynomial.excess_cast] at h
  have hn : NormalizedRankPolynomial.excess v.length s A i < v.length + 1 := by
    exact_mod_cast h
  exact Nat.div_eq_of_lt hn

/-- A coprime word of span below one has the exact geometric-series evaluation. -/
theorem geometric_identity_of_span_lt_one (w : List ℕ)
    (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (hspan : SpanLt w 1) (z : ℤ) :
    (z - 1) * (CycleRankPolynomial.polynomial w).eval z = z ^ w.length - 1 := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a v =>
    let A := CycleRankPolynomial.prefixData a v
    let s := (a :: v).sum
    have hz : ∀ i, NormalizedRankPolynomial.height v.length s A i = 0 :=
      height_zero a v hspan
    have heval :
        (NormalizedRankPolynomial.polynomial v.length s A).eval z =
          ∑ r : Fin (v.length + 1), z ^ r.val := by
      simp only [NormalizedRankPolynomial.polynomial, Polynomial.eval_finsetSum,
        Polynomial.eval_monomial, hz, pow_zero, one_mul]
      exact Fintype.sum_bijective (NormalizedRankPolynomial.rank v.length s A)
        (NormalizedRankPolynomial.rank_bijective v.length s A hcop.symm)
        _ _ (fun _ => rfl)
    change (z - 1) * (NormalizedRankPolynomial.polynomial v.length s A).eval z =
      z ^ (v.length + 1) - 1
    rw [heval, Fin.sum_univ_eq_sum_range (fun r : ℕ => z ^ r)]
    exact mul_geom_sum z (v.length + 1)

/-- No numerator/denominator cancellation occurs in a coprime word below span one. -/
theorem denominator_eq_full_of_span_lt_one (w : List ℕ)
    (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (hspan : SpanLt w 1) : (cycleRoot w).den = cycleDenominatorNat w := by
  obtain ⟨a, ha2, _, hdiv⟩ := CycleRankPolynomial.exists_lift w hd hcop
  let q := cycleDenominatorNat w / (cycleRoot w).den
  have hqD : q ∣ cycleDenominatorNat w := by
    change cycleDenominatorNat w / (cycleRoot w).den ∣ cycleDenominatorNat w
    rw [CycleRankPolynomial.cancelled_factor_eq_gcd w hd]
    exact Nat.gcd_dvd_left _ _
  have hqDz : (q : ℤ) ∣ (cycleDenominatorNat w : ℤ) := by exact_mod_cast hqD
  have hD2 : (cycleDenominatorNat w : ℤ) ∣ a ^ w.length - 2 := by
    simpa only [neg_sub] using dvd_neg.mpr ha2.dvd
  have hqgeom : (q : ℤ) ∣ a ^ w.length - 1 := by
    rw [← geometric_identity_of_span_lt_one w hd hcop hspan a]
    exact dvd_mul_of_dvd_right hdiv (a - 1)
  have hqone : (q : ℤ) ∣ 1 := by
    have h := dvd_sub hqgeom (hqDz.trans hD2)
    convert h using 1
    ring
  have hq : q = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hqone)
  have hgcd : Nat.gcd (cycleDenominatorNat w) (wordNumerator w) = 1 := by
    rw [← CycleRankPolynomial.cancelled_factor_eq_gcd w hd]
    exact hq
  rw [cycleRoot_den w hd, hgcd, Nat.div_one]

/-- The entire primitive integer family below discrepancy span one is trivial. -/
theorem eq_singleton_two_of_span_lt_one (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hint : (cycleRoot w).den = 1) (hprim : PrimitiveRotations w)
    (hspan : SpanLt w 1) : w = [2] := by
  have hspan3 : SpanLt w 3 := by
    intro i j
    have h := hspan i j
    change centeredPrefix w i - centeredPrefix w j < (1 : ℤ) * (w.length : ℤ) at h
    change centeredPrefix w i - centeredPrefix w j < (3 : ℤ) * (w.length : ℤ)
    have hn : (0 : ℤ) ≤ (w.length : ℤ) := by positivity
    nlinarith
  have hcop := coprime_of_span_lt_three w hpos hd hint hprim hspan3
  have hfull := denominator_eq_full_of_span_lt_one w hd hcop hspan
  have hD : cycleDenominatorNat w = 1 := hfull.symm.trans hint
  have hlen := cycleDenominatorNat_eq_one_length hd hD
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hpow : (2 : ℕ) ^ a = 2 ^ 2 := by
    have h := cycleDenominatorNat_add [a] hd
    norm_num only [List.sum_singleton, List.length_singleton, hD, pow_one] at h
    exact h.symm
  have ha : a = 2 := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow
  simp only [ha]

/-- Every nontrivial primitive integer candidate has actual span at least one. -/
theorem exists_separated_prefixes_of_nontrivial (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hint : (cycleRoot w).den = 1) (hprim : PrimitiveRotations w)
    (hne : w ≠ [2]) :
    ∃ i j : Fin w.length,
      (w.length : ℤ) ≤ centeredPrefix w i - centeredPrefix w j := by
  by_contra! h
  apply hne
  apply eq_singleton_two_of_span_lt_one w hpos hd hint hprim
  intro i j
  simpa only [Nat.cast_one, one_mul] using h i j

end CollatzConjecture.FlatRankCycleClassification
