import Collatz.Ledger.HarmonicDivergence
import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Ledger.ShortcutFirstHitProfile

/-! # The harmonic sum at a fixed shortcut time -/

namespace CollatzConjecture

open Filter Finset Function

/-- Survival weight through the first `m` shortcut steps. -/
noncomputable def shortcutSurvival (m n : ℕ) : ℝ :=
  Real.exp (-shortcutPrefixCorrection m n)

/-- The harmonic survival weight of the positive representatives of the time-`m` parity words. -/
noncomputable def shortcutEndpointHarmonicSum (m : ℕ) : ℝ :=
  harmonicSum (shortcutSurvival m) (2^m)

/-- The survival contribution of a source is its slope divided by its actual terminal label. -/
theorem shortcutSurvival_div_eq_endpoint (m : ℕ) {n : ℕ} (hn : 0 < n) :
    shortcutSurvival m n / (n : ℝ) =
      ((3 : ℝ)^shortcutOddCount m n / (2 : ℝ)^m) / (shortcutStep^[m] n : ℝ) := by
  rw [shortcutHeight_eq_coefficient_mul_exp hn m]
  change Real.exp (-shortcutPrefixCorrection m n) / (n : ℝ) =
    ((3 : ℝ)^shortcutOddCount m n / (2 : ℝ)^m) /
      ((n : ℝ) * ((3 : ℝ)^shortcutOddCount m n / (2 : ℝ)^m) *
        Real.exp (shortcutPrefixCorrection m n))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.exp_neg]
  field_simp

/-- The dyadic start sum is the normalized finite arithmetic sum over the actual endpoints. -/
theorem shortcutEndpointHarmonicSum_eq_endpoint_sum (m : ℕ) :
    shortcutEndpointHarmonicSum m =
      (1 / (2 : ℝ)^m) * ∑ n ∈ Icc 1 (2^m), (3 : ℝ)^shortcutOddCount m n /
        (shortcutStep^[m] n : ℝ) := by
  rw [shortcutEndpointHarmonicSum, harmonicSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [shortcutSurvival_div_eq_endpoint m (mem_Icc.mp hn).1]
  ring

/-- Escaping starts retain a fixed positive survival weight at every prefix length. -/
theorem shortcutSurvival_uniform_floor_of_unbounded :
    ∃ c : ℝ, 0 < c ∧ ∀ m n, 0 < n → HasUnboundedOrbit n → c ≤ shortcutSurvival m n := by
  refine ⟨Real.exp (-(300 * (99 / 50 : ℝ)^10)), Real.exp_pos _, ?_⟩
  intro m n hn hu
  have hstate (j : ℕ) : 1 ≤ shortcutStep^[j] n := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
    rw [← hi]
    exact iterate_collatzStep_pos hn i
  have hc := shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hn hu
    (k := m) (a := 0) (fun j _ => by simpa using hstate j)
  rw [shortcutSurvival, Real.exp_le_exp, neg_le_neg_iff, shortcutPrefixCorrection]
  simpa using hc

/-- An escaping orbit supplies linear harmonic survival mass already on starts
at most `2^(m/8)`. The predecessor density input is a proved theorem. -/
theorem shortcutEndpointHarmonic_smallStarts_linear_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      c * (m : ℝ) ≤ harmonicSum (shortcutSurvival m) (2^(m / 8)) := by
  obtain ⟨s, hs, hsurvival⟩ := shortcutSurvival_uniform_floor_of_unbounded
  obtain ⟨d, hd, hmass⟩ := eventual_harmonic_unbounded_lower positiveUnitPredecessorMass_fromMazur hn hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmass
  refine ⟨s * d * (Real.log 2 / 16), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 16 (8 * N))] with m hm
  have hm16 : 16 ≤ m := (le_max_left _ _).trans hm
  have hmN : 8 * N ≤ m := (le_max_right _ _).trans hm
  let X : ℕ := 2^(m / 8)
  have hXN : N ≤ X := (show N ≤ m / 8 by omega).trans (Nat.lt_two_pow_self : m / 8 < X).le
  have hlog : (m : ℝ) * (Real.log 2 / 16) ≤ harmonicSum (fun _ => 1) X := by
    have hfloor : (m : ℝ) ≤ 16 * ((m / 8 : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 16 * (m / 8) by omega)
    have hXlog : Real.log (X : ℝ) = ((m / 8 : ℕ) : ℝ) * Real.log 2 := by
      simp only [X, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hXpos : (0 : ℝ) < X := by dsimp [X]; positivity
    calc
      _ ≤ Real.log (X : ℝ) := by
        rw [hXlog]
        have hscaled := mul_le_mul_of_nonneg_right hfloor (show 0 ≤ Real.log 2 / 16 by positivity)
        linarith
      _ ≤ Real.log ((X + 1 : ℕ) : ℝ) := by
        apply Real.log_le_log hXpos
        exact_mod_cast Nat.le_succ X
      _ ≤ _ := by simpa [harmonicSum, harmonic_eq_sum_Icc, one_div] using log_add_one_le_harmonic X
  have hweighted : s * harmonicSum unboundedOrbitMark X ≤ harmonicSum (shortcutSurvival m) X := by
    rw [harmonicSum, harmonicSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
    by_cases hxdiv : HasUnboundedOrbit x
    · simpa [unboundedOrbitMark, hxdiv] using hsurvival m x (mem_Icc.mp hx).1 hxdiv
    · simp [unboundedOrbitMark, hxdiv, shortcutSurvival, (Real.exp_pos _).le]
  calc
    _ = s * (d * ((m : ℝ) * (Real.log 2 / 16))) := by ring
    _ ≤ s * (d * harmonicSum (fun _ => 1) X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hd.le) hs.le
    _ ≤ s * harmonicSum unboundedOrbitMark X := mul_le_mul_of_nonneg_left (hN X hXN) hs.le
    _ ≤ _ := hweighted

/-- A high-start bound at the logarithmic baseline and a cofinal upper bound
for the full endpoint sum exclude divergence. Both analytic estimates are explicit. -/
theorem noDivergentOrbit_of_cofinal_shortcutEndpointHarmonicBound
    (hlarge : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (Real.log 3 / 2 - ε) * (m : ℝ) ≤
        ∑ n ∈ Ioc (2^(m / 8)) (2^m), shortcutSurvival m n / (n : ℝ))
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m ≥ M,
      shortcutEndpointHarmonicSum m ≤ (Real.log 3 / 2 + ε) * (m : ℝ)) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨c, hc, hsm⟩ := shortcutEndpointHarmonic_smallStarts_linear_of_unbounded hn hu
  have he := hsm.and (hlarge (c / 4) (by positivity))
  obtain ⟨M, hM⟩ := eventually_atTop.1 he
  obtain ⟨m, hm, hupper_m⟩ := hupper (c / 4) (by positivity) (max M 1)
  obtain ⟨hsmall_m, hlarge_m⟩ := hM m ((le_max_left _ _).trans hm)
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast (show 1 ≤ m from (le_max_right _ _).trans hm)
  have hab : (2 : ℕ)^(m / 8) ≤ 2^m := Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)
  have hunion : Icc 1 (2^m) = Icc 1 (2^(m / 8)) ∪ Ioc (2^(m / 8)) (2^m) := by
    ext x
    simp only [mem_Icc, mem_Ioc, mem_union]
    have hpos : 0 < (2 : ℕ)^(m / 8) := by positivity
    omega
  have hd : Disjoint (Icc 1 (2^(m / 8))) (Ioc (2^(m / 8)) (2^m)) := by
    refine Finset.disjoint_left.mpr ?_
    simp only [mem_Icc, mem_Ioc]
    omega
  have hsplit : shortcutEndpointHarmonicSum m = harmonicSum (shortcutSurvival m) (2^(m / 8)) +
      ∑ n ∈ Ioc (2^(m / 8)) (2^m), shortcutSurvival m n / (n : ℝ) := by
    unfold shortcutEndpointHarmonicSum harmonicSum
    exact (congrArg (fun I => ∑ x ∈ I, shortcutSurvival m x / (x : ℝ)) hunion).trans
      (Finset.sum_union hd)
  rw [hsplit] at hupper_m
  linarith only [hupper_m, hsmall_m, hlarge_m, mul_pos hc hmpos]

#print axioms shortcutSurvival_div_eq_endpoint
#print axioms shortcutEndpointHarmonicSum_eq_endpoint_sum
#print axioms shortcutSurvival_uniform_floor_of_unbounded
#print axioms shortcutEndpointHarmonic_smallStarts_linear_of_unbounded
#print axioms noDivergentOrbit_of_cofinal_shortcutEndpointHarmonicBound

end CollatzConjecture
