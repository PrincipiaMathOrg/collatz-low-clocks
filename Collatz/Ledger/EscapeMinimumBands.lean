import Collatz.Ledger.HighInverseEscapeCriterion
import Collatz.Ledger.ReturnFirstContact

/-! # Minimum-height bands in a putative escaping component -/

namespace CollatzConjecture

open Filter Function

/-- First landing at a high state whose later orbit stays high certifies that the source
never lands at the lower cutoff. -/
theorem firstOddLanding_none_of_high_landing_and_tail {R b n : ℕ} (hRb : R < b)
    (hland : firstOddLanding b n = some b) (htail : ∀ j, R < shortcutStep^[j] b) :
    firstOddLanding R n = none := by
  classical
  have h : ∃ i, collatzStep^[i] n ≤ b ∧ Odd (collatzStep^[i] n) := by
    by_cases h : ∃ i, collatzStep^[i] n ≤ b ∧ Odd (collatzStep^[i] n)
    · exact h
    · simp [firstOddLanding, h] at hland
  let i := Nat.find h
  have hi : collatzStep^[i] n = b := by
    simpa only [firstOddLanding, dite_eq_left h, Option.some.injEq] using hland
  have hno : ¬∃ j, collatzStep^[j] n ≤ R ∧ Odd (collatzStep^[j] n) := by
    rintro ⟨j, hjle, hjo⟩
    have hij : i ≤ j := Nat.find_min' h ⟨hjle.trans hRb.le, hjo⟩
    have hstep : collatzStep^[j - i] b = collatzStep^[j] n := by
      rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij]
    obtain ⟨t, ht⟩ := exists_shortcutIterate_eq_oddCollatzIterate (n := b)
      (i := j - i) (hstep.symm ▸ hjo)
    exact (not_lt_of_ge hjle) (by rw [← hstep, ← ht]; exact htail t)
  simp [firstOddLanding, hno]

/-- The starts in the component of `a` whose least odd state lies in `(R,2R]`. -/
def componentOddMinimumBand (a R n : ℕ) : Prop :=
  sameShortcutTail a n ∧ firstOddLanding R n = none ∧ firstOddLanding (2 * R) n ≠ none

/-- The band mass is exactly the difference of the two component landing-failure masses
in every finite sample. -/
theorem componentOddMinimumBand_fraction (a R N : ℕ) :
    positiveStartsFraction (componentOddMinimumBand a R) N =
      positiveStartsFraction (fun n => sameShortcutTail a n ∧ firstOddLanding R n = none) N -
      positiveStartsFraction (fun n => sameShortcutTail a n ∧ firstOddLanding (2 * R) n = none) N := by
  let P := fun n => sameShortcutTail a n ∧ firstOddLanding R n = none
  let Q := fun n => sameShortcutTail a n ∧ firstOddLanding (2 * R) n = none
  have hsub : ∀ n, Q n → P n := by
    intro n h
    refine ⟨h.1, ?_⟩
    cases hr : firstOddLanding R n with
    | none => rfl
    | some u =>
      obtain ⟨i, ho, hi⟩ := firstOddLanding_some_iff_low_odd_shortcut.1 ⟨u, hr⟩
      obtain ⟨v, hv⟩ := (firstOddLanding_some_iff_low_odd_shortcut (R := 2 * R) (n := n)).2
        ⟨i, ho, by omega⟩
      have he : firstOddLanding (2 * R) n = none := h.2
      rw [he] at hv
      contradiction
  have hPart : (fun n => P n ∧ Q n) = Q := by
    funext n
    exact propext ⟨And.right, fun h => ⟨hsub n h, h⟩⟩
  have hRest : (fun n => P n ∧ ¬Q n) = componentOddMinimumBand a R := by
    funext n
    apply propext
    constructor
    · rintro ⟨h, hq⟩
      exact ⟨h.1, h.2, fun hu => hq ⟨h.1, hu⟩⟩
    · rintro ⟨h, hnone, hsome⟩
      exact ⟨⟨h, hnone⟩, fun hq => hsome hq.2⟩
  have hsplit := positiveStartsFraction_inter_add_inter_not P Q N
  rw [hPart, hRest] at hsplit
  change positiveStartsFraction (componentOddMinimumBand a R) N =
    positiveStartsFraction P N - positiveStartsFraction Q N
  linarith

/-- Each sufficiently late dyadic minimum band of an escaping component receives a
reciprocal amount of actual start mass. The first-landing floor is explicit. -/
theorem eventually_reciprocal_componentOddMinimumBand (hfloor : UniformLowLandingLowerBound)
    {a : ℕ} (hu : HasUnboundedOrbit a) : ∃ c : ℝ, 0 < c ∧
      ∀ R ≥ max a 1, ∀ᶠ N in atTop,
        c / (R : ℝ) ≤ positiveStartsFraction (componentOddMinimumBand a R) N := by
  obtain ⟨c, hc, hf⟩ := hfloor
  refine ⟨c / 2, by positivity, ?_⟩
  intro R hR
  have hRpos : 0 < R := by omega
  obtain ⟨i, hbo, hunit, hbnd, hlate⟩ := exists_odd_unit_after_shortcut_last_exit
    hRpos ((le_max_left _ _).trans hR) hu
  let b := shortcutStep^[i] a
  have hb2 : b ≤ 2 * R := by change 2 * b ≤ 3 * R + 1 at hbnd; omega
  have hRb : R < b := hlate i le_rfl
  have htail (j : ℕ) : R < shortcutStep^[j] b := by
    change R < shortcutStep^[j] (shortcutStep^[i] a)
    rw [← iterate_add_apply]
    exact hlate (j + i) (by omega)
  filter_upwards [hf b hbo.pos] with N hN
  calc
    _ = c / (2 * (R : ℝ)) := by ring
    _ ≤ c / (b : ℝ) := div_le_div_of_nonneg_left hc.le
      (by exact_mod_cast hbo.pos) (by exact_mod_cast hb2)
    _ ≤ positiveStartsFraction (fun n => firstOddLanding b n = some b) N :=
      hN b hbo.pos le_rfl hbo hunit
    _ ≤ _ := by
      apply positiveStartsFraction_mono _ N
      intro n hn
      obtain ⟨j, hj⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hbo).2
        (firstOddLanding_some_spec hn).2.2
      refine ⟨⟨i, j, hj.symm⟩, firstOddLanding_none_of_high_landing_and_tail hRb hn htail, ?_⟩
      obtain ⟨v, hv⟩ := (firstOddLanding_some_iff_low_odd_shortcut (R := 2 * R) (n := n)).2
        ⟨j, hj ▸ hbo, by rw [hj]; exact hb2⟩
      intro he
      rw [he] at hv
      contradiction

/-- The dyadic minimum moment with a logarithmic denominator. -/
noncomputable def componentDyadicMinimumMoment (a K N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (2 : ℝ)^k / ((k : ℝ) + 1) *
    positiveStartsFraction (componentOddMinimumBand a (2^k)) N

/-- In an escaping component the truncated dyadic moment eventually exceeds any
budget. The logarithmic denominator gives a harmonic sum of the band lower bounds. -/
theorem unbounded_forces_large_componentDyadicMinimumMoment
    (hfloor : UniformLowLandingLowerBound) {a : ℕ} (hu : HasUnboundedOrbit a) (B : ℝ) :
    ∃ K : ℕ, ∀ᶠ N in atTop, B < componentDyadicMinimumMoment a K N := by
  classical
  obtain ⟨c, hc, hfloor⟩ := eventually_reciprocal_componentOddMinimumBand hfloor hu
  let m := max a 1
  let g := fun k : ℕ => if m ≤ k then c / ((k : ℝ) + 1) else 0
  have hg (k : ℕ) : 0 ≤ g k := by dsimp [g]; split <;> positivity
  have hlarge : ∃ K : ℕ, B < ∑ k ∈ Finset.range K, g k := by
    by_contra! hB
    have hs := summable_of_sum_range_le hg hB
    have htail := (summable_nat_add_iff (f := g) m).2 hs
    have hreciprocal : Summable (fun k : ℕ => 1 / ((k + (m + 1) : ℕ) : ℝ)) := by
      convert htail.mul_left c⁻¹ using 1
      ext k
      simp only [g, ite_eq_left (by omega : m ≤ k + m), Nat.cast_add, Nat.cast_one]
      field_simp [hc.ne']
      ring
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) (m + 1)).1 hreciprocal)
  obtain ⟨K, hK⟩ := hlarge
  have hEach (k : ℕ) : ∀ᶠ N : ℕ in atTop, g k ≤ (2 : ℝ)^k / ((k : ℝ) + 1) *
      positiveStartsFraction (componentOddMinimumBand a (2^k)) N := by
    by_cases hk : m ≤ k
    · have hm : m ≤ 2^k := hk.trans (Nat.lt_two_pow_self (n := k)).le
      filter_upwards [hfloor (2^k) hm] with N hN
      rw [show g k = c / ((k : ℝ) + 1) by simp [g, hk]]
      have hpow : (2 : ℝ)^k ≠ 0 := by positivity
      calc
        _ = ((2 : ℝ)^k / ((k : ℝ) + 1)) * (c / (2 : ℝ)^k) := by field_simp [hpow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using hN) (by positivity)
    · filter_upwards [] with N
      rw [show g k = 0 by simp [g, hk]]
      unfold positiveStartsFraction
      positivity
  refine ⟨K, ?_⟩
  filter_upwards [(eventually_all_finset (Finset.range K)).2 (fun k _ => hEach k)] with N hN
  exact hK.trans_le (Finset.sum_le_sum hN)

/-- A uniform bounded budget for the truncated logarithmic minimum moment along
cofinal samples, separately in each component, would exclude divergence. -/
theorem noDivergentOrbit_of_bounded_componentDyadicMinimumMoment
    (hfloor : UniformLowLandingLowerBound)
    (hbound : ∀ a : ℕ, ∃ B : ℝ, ∀ K N₀ : ℕ, ∃ N ≥ N₀,
      componentDyadicMinimumMoment a K N ≤ B) : NoDivergentOrbit := by
  intro a _
  by_contra han
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).2 han
  obtain ⟨B, hB⟩ := hbound a
  obtain ⟨K, hlarge⟩ := unbounded_forces_large_componentDyadicMinimumMoment hfloor hu B
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hlarge
  obtain ⟨N, hN, hsmall⟩ := hB K N₀
  exact (not_lt_of_ge hsmall) (hN₀ N hN)

#print axioms exists_odd_unit_after_shortcut_last_exit
#print axioms firstOddLanding_none_of_high_landing_and_tail
#print axioms componentOddMinimumBand_fraction
#print axioms eventually_reciprocal_componentOddMinimumBand
#print axioms unbounded_forces_large_componentDyadicMinimumMoment
#print axioms noDivergentOrbit_of_bounded_componentDyadicMinimumMoment

end CollatzConjecture
