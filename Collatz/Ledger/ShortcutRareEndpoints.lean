import Collatz.Ledger.ShortcutEndpointHarmonic

/-! # A rare endpoint count that detects escape -/

namespace CollatzConjecture

open Filter Finset Function

/-- The number of time-`m` words whose normalized endpoint is at most `2^a / 2^m`.
Starts `i+1` enumerate the positive dyadic block. -/
def shortcutSmallEndpointCountAt (m a : ℕ) : ℕ :=
  ((range (2^m)).filter (fun i =>
    2^m * shortcutStep^[m] (i + 1) ≤ 3^shortcutOddCount m (i + 1) * 2^a)).card

/-- The original count uses the cutoff exponent `m/8`. -/
def shortcutSmallEndpointCount (m : ℕ) : ℕ :=
  shortcutSmallEndpointCountAt m (m / 8)

/-- If `x` is below the rare-event cutoff times its survival weight,
its actual terminal label passes the integer endpoint test. -/
theorem shortcut_smallEndpoint_of_survival {m x X : ℕ} (hx : 0 < x) (hX : 0 < X)
    (hweight : (x : ℝ) ≤ shortcutSurvival m x * (X : ℝ)) :
    2^m * shortcutStep^[m] x ≤ 3^shortcutOddCount m x * X := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hyR : (0 : ℝ) < shortcutStep^[m] x := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate m x
    rw [← hi]
    exact_mod_cast iterate_collatzStep_pos hx i
  have hquot : 1 / (X : ℝ) ≤ shortcutSurvival m x / (x : ℝ) := by
    apply (div_le_div_iff₀ hXR hxR).2
    simpa using hweight
  rw [shortcutSurvival_div_eq_endpoint m hx, div_div] at hquot
  have htest := (div_le_div_iff₀ hXR (mul_pos (by positivity : 0 < (2 : ℝ)^m) hyR)).1 hquot
  have hreal : (2 : ℝ)^m * (shortcutStep^[m] x : ℝ) ≤
      (3 : ℝ)^shortcutOddCount m x * (X : ℝ) := by simpa only [one_mul] using htest
  exact_mod_cast hreal

/-- One escaping orbit forces a positive fraction of rare endpoints uniformly
over all word depths at least the cutoff exponent. -/
theorem shortcutSmallEndpointCountAt_uniform_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) : ∃ c : ℝ, 0 < c ∧
      ∃ A : ℕ, ∀ a ≥ A, ∀ m ≥ a, c * (2 : ℝ)^a ≤ (shortcutSmallEndpointCountAt m a : ℝ) := by
  classical
  obtain ⟨s, hs, hsurvival⟩ := shortcutSurvival_uniform_floor_of_unbounded
  obtain ⟨d, hd, N, hN⟩ :=
    unboundedOrbitFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn hu
  obtain ⟨ell, hell⟩ := exists_nat_gt (1 / s)
  have hpow : 1 / s < (2 : ℝ)^ell := hell.trans_le (by
    exact_mod_cast (Nat.lt_two_pow_self : ell < (2 : ℕ)^ell).le)
  have hspow : ((2 : ℝ)^ell)⁻¹ ≤ s := by
    have h := (div_lt_iff₀ hs).1 hpow
    exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < (2 : ℝ)^ell)).2 (by simpa [mul_comm] using h.le)
  refine ⟨d / (2 : ℝ)^ell, by positivity, N + ell, ?_⟩
  intro a ha m hm
  let X : ℕ := 2^a
  let Y : ℕ := 2^(a - ell)
  have hellm : ell ≤ a := by omega
  have hY : N ≤ Y := (show N ≤ a - ell by omega).trans
    (Nat.lt_two_pow_self : a - ell < Y).le
  have hYpos : (0 : ℝ) < Y := by dsimp [Y]; positivity
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hYX : Y ≤ X := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have hXlarge : X ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
  have hratio : (Y : ℝ) = (X : ℝ) / (2 : ℝ)^ell := by
    apply (eq_div_iff (by positivity : (2 : ℝ)^ell ≠ 0)).2
    simp only [X, Y, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, Nat.sub_add_cancel hellm]
  have hmass := hN Y hY
  unfold unboundedOrbitFraction positiveStartsFraction at hmass
  have hbase := (le_div_iff₀ hYpos).1 hmass
  have hsubset : ((range Y).filter (fun i => HasUnboundedOrbit (i + 1))) ⊆
      (range (2^m)).filter (fun i =>
        2^m * shortcutStep^[m] (i + 1) ≤ 3^shortcutOddCount m (i + 1) * X) := by
    intro i hi
    obtain ⟨hiY, hiU⟩ := mem_filter.mp hi
    have hix : i + 1 ≤ Y := mem_range.mp hiY
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    have hipos : 0 < i + 1 := by omega
    apply shortcut_smallEndpoint_of_survival hipos hXpos
    calc
      _ ≤ (Y : ℝ) := by exact_mod_cast hix
      _ = ((2 : ℝ)^ell)⁻¹ * (X : ℝ) := by rw [hratio, div_eq_mul_inv, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hspow).trans (hsurvival m (i + 1) hipos hiU))
        (Nat.cast_nonneg X)
  have hcard : (((range Y).filter (fun i => HasUnboundedOrbit (i + 1))).card : ℝ) ≤
      (shortcutSmallEndpointCountAt m a : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hbound := hbase.trans hcard
  rw [hratio] at hbound
  calc
    _ = d * ((X : ℝ) / (2 : ℝ)^ell) := by simp only [X, Nat.cast_pow, Nat.cast_ofNat]; ring
    _ ≤ _ := hbound

/-- One escaping orbit forces at least a fixed multiple of `2^(m/8)` rare
endpoints at every sufficiently large depth. No landing-time estimate is used. -/
theorem shortcutSmallEndpointCount_eventually_linear_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ m : ℕ in atTop, c * (2 : ℝ)^(m / 8) ≤ (shortcutSmallEndpointCount m : ℝ) := by
  obtain ⟨c, hc, A, hA⟩ := shortcutSmallEndpointCountAt_uniform_of_unbounded hn hu
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (8 * A)] with m hm
  exact hA (m / 8) (by omega) m (Nat.div_le_self ..)

/-- The depth may grow independently of the origin range in an escape test. -/
theorem noDivergentOrbit_of_cofinal_smallEndpointCountAt
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ a ≥ A, ∃ m ≥ a,
      (shortcutSmallEndpointCountAt m a : ℝ) ≤ ε * (2 : ℝ)^a) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨c, hc, A, hfloor⟩ := shortcutSmallEndpointCountAt_uniform_of_unbounded hn hu
  obtain ⟨a, ha, m, hm, hbound⟩ := hsmall (c / 2) (by positivity) A
  have hp : 0 < (2 : ℝ)^a := by positivity
  nlinarith only [hfloor a ha m hm, hbound, mul_pos hc hp]

/-- A cofinal little-o upper bound for the explicitly counted rare
endpoints excludes all divergent orbits. -/
theorem noDivergentOrbit_of_cofinal_smallEndpointCount
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m ≥ M,
      (shortcutSmallEndpointCount m : ℝ) ≤ ε * (2 : ℝ)^(m / 8)) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨c, hc, hfloor⟩ := shortcutSmallEndpointCount_eventually_linear_of_unbounded hn hu
  obtain ⟨M, hM⟩ := eventually_atTop.1 hfloor
  obtain ⟨m, hm, hbound⟩ := hsmall (c / 2) (by positivity) M
  have hp : 0 < (2 : ℝ)^(m / 8) := by positivity
  nlinarith only [hM m hm, hbound, mul_pos hc hp]

#print axioms shortcut_smallEndpoint_of_survival
#print axioms shortcutSmallEndpointCountAt_uniform_of_unbounded
#print axioms shortcutSmallEndpointCount_eventually_linear_of_unbounded
#print axioms noDivergentOrbit_of_cofinal_smallEndpointCountAt
#print axioms noDivergentOrbit_of_cofinal_smallEndpointCount

end CollatzConjecture
