import Mathlib

/-!
Two sequential halving cylinders (abstract core of n-e576cec7fa).

Consumer chain: deterministic two-arm joint-drop lemma -> StepOnS
progression obstruction with changing witnesses -> `noDivergentOrbit`.
This file proves only the abstract forcing/budget core: an odd-slope
affine arm can be forced to vanish modulo `2^m` by fixing the parameter
in a residue class; nesting two such forcings gives a representative
`u` in `[2^(m1+m2), 2^(m1+m2+1))` satisfying both congruences, and the
clock-budget inequalities `2*Gs <= 2^m1`, `2*Gf*(3/2)^m1 <= 2^m2` are
recorded in derived form. The identification with the physical
minus-five/minus-four family, parity-prefix multipliers, `drops_size`, and the
exponent `c = 0.67473742` specialization are NOT claimed here; they
remain caller hypotheses. No Step/Q(B)/Gamma claim.
-/

namespace TwoHalvingCylinders

/-- Odd-slope affine forcing: for odd `s`, some `u` in `[0, 2^m)`
makes `a + s*u` divisible by `2^m`. Explicit inverse of `s = 2t+1`
modulo `2^m` is the geometric sum in `-2t`. -/
theorem exists_forcing (a s : ℤ) (hs : Odd s) (m : ℕ) :
    ∃ u : ℤ, 0 ≤ u ∧ u < 2 ^ m ∧ (2 : ℤ) ^ m ∣ a + s * u := by
  obtain ⟨t, ht⟩ := hs
  -- s = 2*t + 1, x = -2*t, s = 1 - x
  set x : ℤ := -2 * t with hx
  set inv : ℤ := ∑ i ∈ Finset.range m, x ^ i with hinv
  have hsx : s = 1 - x := by rw [ht, hx]; ring
  have hsinv : s * inv = 1 - x ^ m := by
    rw [hsx, hinv]
    have h := geom_sum_mul x m
    -- (∑ i in range m, x^i) * (x - 1) = x^m - 1
    have : (1 - x) * (∑ i ∈ Finset.range m, x ^ i) = 1 - x ^ m := by
      have h2 : (∑ i ∈ Finset.range m, x ^ i) * (x - 1) = x ^ m - 1 := h
      linarith [h2]
    exact this
  have hdvd_xm : (2 : ℤ) ^ m ∣ x ^ m := by
    have h2t : x = 2 * (-t) := by rw [hx]; ring
    rw [h2t, mul_pow]
    exact dvd_mul_right _ _
  refine ⟨(-a * inv) % 2 ^ m, Int.emod_nonneg _ (by positivity),
    Int.emod_lt_of_pos _ (by positivity), ?_⟩
  have hmod : (2 : ℤ) ^ m ∣ (-a * inv) % 2 ^ m - (-a * inv) := by
    refine ⟨-((-a * inv) / 2 ^ m), ?_⟩
    have h := Int.mul_ediv_add_emod (-a * inv) (2 ^ m)
    linarith [h]
  -- a + s*u = s*(u - (-a*inv)) + a*x^m
  have heq : a + s * ((-a * inv) % 2 ^ m)
      = s * ((-a * inv) % 2 ^ m - (-a * inv)) + a * x ^ m := by
    have h1 : s * (-a * inv) = -a * (s * inv) := by ring
    rw [hsinv] at h1
    linarith [h1]
  rw [heq]
  exact dvd_add (Dvd.dvd.mul_left hmod s) (Dvd.dvd.mul_left hdvd_xm a)

/-- Sequential nesting: force the slow arm modulo `2^m1`, then the fast
arm (affine with odd slope in the second parameter `v`, where
`u = u0 + 2^m1 * v`) modulo `2^m2`. The resulting representative lies
in `[2^(m1+m2), 2^(m1+m2+1))` and satisfies both congruences. -/
theorem sequential_forcing
    (as ss af sf : ℤ) (hss : Odd ss) (hsf : Odd sf) (m1 m2 : ℕ) :
    ∃ u u0 v : ℤ,
      0 ≤ u0 ∧ u0 < 2 ^ m1 ∧
      u = u0 + 2 ^ m1 * v ∧
      (2 : ℤ) ^ (m1 + m2) ≤ u ∧ u < 2 ^ (m1 + m2 + 1) ∧
      (2 : ℤ) ^ m1 ∣ as + ss * u ∧
      (2 : ℤ) ^ m2 ∣ af + sf * v := by
  obtain ⟨u0, hu0_nonneg, hu0_lt, hu0_dvd⟩ := exists_forcing as ss hss m1
  obtain ⟨v0, hv0_nonneg, hv0_lt, hv0_dvd⟩ := exists_forcing af sf hsf m2
  refine ⟨u0 + 2 ^ m1 * (v0 + 2 ^ m2), u0, v0 + 2 ^ m2,
    hu0_nonneg, hu0_lt, rfl, ?_, ?_, ?_, ?_⟩
  · -- lower bound: u >= 2^m1 * 2^m2
    have h1 : (0 : ℤ) ≤ u0 := hu0_nonneg
    have h2 : (0 : ℤ) ≤ 2 ^ m1 * v0 :=
      mul_nonneg (by positivity) hv0_nonneg
    have h3 : (2 : ℤ) ^ (m1 + m2) = 2 ^ m1 * 2 ^ m2 := by rw [pow_add]
    nlinarith [h1, h2, h3]
  · -- upper bound: u < 2^(m1+m2) + 2^(m1+m2)
    have h3 : (2 : ℤ) ^ (m1 + m2 + 1) = 2 * (2 ^ m1 * 2 ^ m2) := by
      rw [pow_add, pow_add]; ring
    have h4 : 2 ^ m1 * v0 < 2 ^ m1 * 2 ^ m2 :=
      mul_lt_mul_of_pos_left hv0_lt (by positivity)
    nlinarith [hu0_lt, h3, h4, pow_pos (show (0 : ℤ) < 2 by norm_num) m1]
  · -- slow congruence: u ≡ u0 (mod 2^m1)
    have heq : as + ss * (u0 + 2 ^ m1 * (v0 + 2 ^ m2))
        = (as + ss * u0) + 2 ^ m1 * (ss * (v0 + 2 ^ m2)) := by ring
    rw [heq]
    exact dvd_add hu0_dvd (dvd_mul_right _ _)
  · -- fast congruence: v = v0 + 2^m2 ≡ v0 (mod 2^m2)
    have heq : af + sf * (v0 + 2 ^ m2) = (af + sf * v0) + 2 ^ m2 * sf := by ring
    rw [heq]
    exact dvd_add hv0_dvd (dvd_mul_right _ _)

/-- Clock budgets in derived form: from `2*Gs <= 2^m1` and
`2*Gf*(3/2)^m1 <= 2^m2`, the fast multiplier alone satisfies
`2*Gf <= 2^m2 * (2/3)^m1`, and both budgets compose to
`4*Gs*Gf*(3/2)^m1 <= 2^(m1+m2)` when `Gs, Gf >= 0`. -/
theorem budget_forms (Gs Gf : ℚ) (hGs : 0 ≤ Gs) (hGf : 0 ≤ Gf)
    (m1 m2 : ℕ)
    (h1 : 2 * Gs ≤ 2 ^ m1) (h2 : 2 * Gf * (3 / 2) ^ m1 ≤ 2 ^ m2) :
    2 * Gf ≤ 2 ^ m2 * (2 / 3) ^ m1 ∧
    4 * Gs * Gf * (3 / 2) ^ m1 ≤ 2 ^ (m1 + m2) := by
  constructor
  · have hAB : (3 / 2 : ℚ) ^ m1 * (2 / 3) ^ m1 = 1 := by
      rw [← mul_pow]; norm_num
    have hmul : (2 * Gf) * (3 / 2) ^ m1 ≤ 2 ^ m2 := by linarith [h2]
    have hle := mul_le_mul_of_nonneg_right hmul
      (le_of_lt (pow_pos (show (0 : ℚ) < 2 / 3 by norm_num) m1))
    have heq : (2 * Gf * (3 / 2) ^ m1) * (2 / 3) ^ m1 = 2 * Gf := by
      calc (2 * Gf * (3 / 2) ^ m1) * (2 / 3) ^ m1
          = 2 * Gf * ((3 / 2) ^ m1 * (2 / 3) ^ m1) := by ring
        _ = 2 * Gf := by rw [hAB]; ring
    linarith [hle, heq]
  · have h3 : (2 : ℚ) ^ (m1 + m2) = 2 ^ m1 * 2 ^ m2 := by rw [pow_add]
    have h4 : (2 * Gs) * (2 * Gf * (3 / 2) ^ m1) ≤ 2 ^ m1 * 2 ^ m2 := by
      apply mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith [h3, h4]

end TwoHalvingCylinders
