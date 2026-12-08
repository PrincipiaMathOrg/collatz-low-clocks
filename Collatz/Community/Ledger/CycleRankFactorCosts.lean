import Mathlib
import Collatz.Community.Ledger.CycleRankPolynomial

/-!
# Actual-word input to the finite cycle factor-cost bounds

The modular root and polynomial divisor are derived from the cycle word.
Only the explicit factorization and factorwise cost assumptions remain.
-/

namespace CollatzConjecture.CycleRankPolynomial

open Polynomial

/-- Every integer lift of a distinguished unit gives the required cancelled divisor. -/
theorem eval_dvd_of_unit_lift (w : List ℕ) (hd : 0 < cycleDenominator w)
    (z : (ZMod (cycleDenominatorNat w))ˣ)
    (hz2 : (z : ZMod (cycleDenominatorNat w)) ^ w.length = 2)
    (hz3 : (z : ZMod (cycleDenominatorNat w)) ^ w.sum = 3)
    (a : ℤ) (ha : (a : ZMod (cycleDenominatorNat w)) = z) :
    ((cycleDenominatorNat w / (cycleRoot w).den : ℕ) : ℤ) ∣ (polynomial w).eval a := by
  let D := cycleDenominatorNat w
  let g := Nat.gcd D (wordNumerator w)
  have hcast : (((polynomial w).eval a : ℤ) : ZMod D) =
      (polynomial w).eval₂ (Int.castRingHom (ZMod D)) (z : ZMod D) := by
    change (Int.castRingHom (ZMod D)) ((polynomial w).eval a) = _
    rw [← Polynomial.eval₂_at_apply]
    change (polynomial w).eval₂ (Int.castRingHom (ZMod D)) (a : ZMod D) = _
    rw [ha]
  have he := hcast.trans (evaluation_numerator w (word_nonempty w hd) z hz2 hz3)
  have hgN : (g : ℤ) ∣ (wordNumerator w : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right D (wordNumerator w)
  have hNzero : (wordNumerator w : ZMod g) = 0 := by
    simpa only [Int.cast_natCast] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (wordNumerator w : ℤ) g).mpr hgN
  let f : ZMod D →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_left D (wordNumerator w)) (ZMod g)
  have hzero : (((polynomial w).eval a : ℤ) : ZMod g) = 0 := by
    have h := congrArg f he
    simpa only [map_intCast, map_mul, map_natCast, hNzero, mul_zero] using h
  have hdiv : (g : ℤ) ∣ (polynomial w).eval a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp hzero
  simpa only [cancelled_factor_eq_gcd w hd] using hdiv

/-- The modular-root and divisor inputs are obtained from the actual word. -/
theorem exists_lift (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) :
    ∃ a : ℤ,
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.length) 2 ∧
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.sum) 3 ∧
      ((cycleDenominatorNat w / (cycleRoot w).den : ℕ) : ℤ) ∣ (polynomial w).eval a := by
  let : NeZero (cycleDenominatorNat w) := ⟨(denominator_pos w hd).ne'⟩
  obtain ⟨z, hz, _⟩ := DistinguishedCycleUnit.existsUnique_cycle_unit w hd hcop
  let a : ℤ := (z : ZMod (cycleDenominatorNat w)).val
  have ha : (a : ZMod (cycleDenominatorNat w)) = z := by
    simp only [a, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨a, ?_, ?_, eval_dvd_of_unit_lift w hd z hz.1 hz.2 a ha⟩
  · apply (ZMod.intCast_eq_intCast_iff (a ^ w.length) 2 (cycleDenominatorNat w)).mp
    simpa only [Int.cast_pow, Int.cast_ofNat, ha] using hz.1
  · apply (ZMod.intCast_eq_intCast_iff (a ^ w.sum) 3 (cycleDenominatorNat w)).mp
    simpa only [Int.cast_pow, Int.cast_ofNat, ha] using hz.2

/-- Integral cycle candidates force the full positive denominator to divide the evaluation. -/
theorem integral_root_lift (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (hint : (cycleRoot w).den = 1) :
    ∃ a : ℤ,
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.length) 2 ∧
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.sum) 3 ∧
      (cycleDenominatorNat w : ℤ) ∣ (polynomial w).eval a := by
  simpa only [hint, Nat.div_one] using exists_lift w hd hcop

/-- Apply the existing factor-product theorem with the actual normalized word polynomial. -/
theorem actual_factor_bound {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (t : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ) (P : ℤ[X])
    (hfactor : X ^ w.length - C 2 ∣
      P * polynomial w - ∏ i ∈ t, (F i).comp (X ^ m i)) :
    ∃ a : ℤ,
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.length) 2 ∧
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.sum) 3 ∧
      cycleDenominatorNat w / (cycleRoot w).den ≤
        ∏ i ∈ t, Nat.gcd (cycleDenominatorNat w) (((F i).eval (a ^ m i)).natAbs) := by
  obtain ⟨a, ha2, ha3, hdiv⟩ := exists_lift w hd hcop
  refine ⟨a, ha2, ha3, ?_⟩
  have hAD : cycleDenominatorNat w / (cycleRoot w).den ∣ cycleDenominatorNat w := by
    rw [cancelled_factor_eq_gcd w hd]
    exact Nat.gcd_dvd_left _ _
  exact JointFactorGcd.polynomial_factor_bound t F m P (polynomial w) a w.length
    (denominator_pos w hd) hAD hdiv ha2 hfactor

/-- Factorwise costs now need no extra normalization or Q(z)-divisibility premise. -/
theorem actual_factor_log_cost {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (t : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ) (cost : ι → ℝ) (P : ℤ[X])
    (hfactor : X ^ w.length - C 2 ∣
      P * polynomial w - ∏ i ∈ t, (F i).comp (X ^ m i))
    (hcost : ∀ a : ℤ,
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.length) 2 →
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.sum) 3 →
      ∀ i ∈ t, Real.log
        (Nat.gcd (cycleDenominatorNat w) (((F i).eval (a ^ m i)).natAbs) : ℝ) ≤ cost i) :
    Real.log ((cycleDenominatorNat w / (cycleRoot w).den : ℕ) : ℝ) ≤ ∑ i ∈ t, cost i := by
  obtain ⟨a, ha2, ha3, hdiv⟩ := exists_lift w hd hcop
  have hAD : cycleDenominatorNat w / (cycleRoot w).den ∣ cycleDenominatorNat w := by
    rw [cancelled_factor_eq_gcd w hd]
    exact Nat.gcd_dvd_left _ _
  exact JointFactorGcd.polynomial_factor_log_cost t F m cost P (polynomial w) a w.length
    (denominator_pos w hd) hAD hdiv ha2 hfactor (hcost a ha2 ha3)

#print axioms eval_dvd_of_unit_lift
#print axioms exists_lift
#print axioms integral_root_lift
#print axioms actual_factor_bound
#print axioms actual_factor_log_cost

end CollatzConjecture.CycleRankPolynomial
