import Mathlib

/-!
# Tau reduction algebra (lean-c prep draft for `lean-5c527b294b14`,
note `n-1c3801d2b9` sec. 3)

Abstract stage of the good-key survival floor: with `gamma` the initial
good share, `Sg`/`Sb` the mean terminal/init survival of good/bad keys
(both `≤ 1` by the leaf identity), and a good-key floor `s ≤ Sg`,

  `1 - tau = gamma * Sg / (gamma * Sg + (1 - gamma) * Sb) ≥ gamma * s`,

since the denominator is `≤ 1`.  Also the survival sum is affine in
`1 / m`, so its minimum on a realizable `m`-interval (or ray) is at an
endpoint: `affine_inv_min_interval` / `affine_inv_min_ray`.

Connection: `tau_g ≤ 1 - gamma_g * s_g` is the reduction feeding
uniform `cond_g ≥ c_g (1 - tau_g)`, uniform `F'` floor and iterable
`rho < 1` toward `StepOnS`/`open_steps_iff` for
`noDivergentOrbit`/`noNontrivialCycle`; supports only, Collatz not
proved.  The concrete floors `s_g` and the separating completions of
`lean-5c527b294b14` are not asserted here.
-/

namespace TauReduction

/-- Denominator of the `1 - tau` ratio is at most `1` when both
survivals are at most `1` and `gamma ∈ [0, 1]`. -/
theorem denom_le_one {gamma Sg Sb : ℝ}
    (hgamma0 : 0 ≤ gamma) (hgamma1 : gamma ≤ 1)
    (hSg : Sg ≤ 1) (hSb : Sb ≤ 1) :
    gamma * Sg + (1 - gamma) * Sb ≤ 1 := by
  have h1 : gamma * Sg ≤ gamma := by
    have := mul_le_mul_of_nonneg_left hSg hgamma0
    simpa using this
  have h2 : (1 - gamma) * Sb ≤ 1 - gamma := by
    have := mul_le_mul_of_nonneg_left hSb (by linarith : (0:ℝ) ≤ 1 - gamma)
    simpa using this
  linarith

/-- Tau reduction: `gamma * s ≤ 1 - tau` in ratio form. -/
theorem gamma_mul_s_le_ratio {gamma s Sg Sb : ℝ}
    (hgamma0 : 0 ≤ gamma) (hgamma1 : gamma ≤ 1)
    (hs : s ≤ Sg) (hSg0 : 0 ≤ Sg) (hSg : Sg ≤ 1)
    (hSb0 : 0 ≤ Sb) (hSb : Sb ≤ 1)
    (hden : 0 < gamma * Sg + (1 - gamma) * Sb) :
    gamma * s ≤ gamma * Sg / (gamma * Sg + (1 - gamma) * Sb) := by
  rw [le_div_iff₀ hden]
  have hnum : gamma * s ≤ gamma * Sg :=
    mul_le_mul_of_nonneg_left hs hgamma0
  have hden1 := denom_le_one hgamma0 hgamma1 hSg hSb
  rcases le_total 0 s with hs0 | hs0
  · have hgs0 : 0 ≤ gamma * s := mul_nonneg hgamma0 hs0
    calc gamma * s * (gamma * Sg + (1 - gamma) * Sb)
        ≤ gamma * s * 1 := mul_le_mul_of_nonneg_left hden1 hgs0
      _ = gamma * s := mul_one _
      _ ≤ gamma * Sg := hnum
  · have hgs : gamma * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hgamma0 hs0
    have hnum0 : 0 ≤ gamma * Sg := mul_nonneg hgamma0 hSg0
    have hden0 : 0 ≤ gamma * Sg + (1 - gamma) * Sb := le_of_lt hden
    have hprod : gamma * s * (gamma * Sg + (1 - gamma) * Sb) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hgs hden0
    linarith [hprod, hnum0]

/-- Affine-in-`1/m` survival: minimum on `m ∈ [m1, m2]` is at an
endpoint. -/
theorem affine_inv_min_interval {A B m m1 m2 : ℝ}
    (hm1 : 0 < m1) (h1 : m1 ≤ m) (h2 : m ≤ m2) :
    min (A + B / m1) (A + B / m2) ≤ A + B / m := by
  have hm : 0 < m := lt_of_lt_of_le hm1 h1
  have hm2 : 0 < m2 := lt_of_lt_of_le hm h2
  rcases le_total 0 B with hB | hB
  · have hle : B / m2 ≤ B / m := by
      apply div_le_div_of_nonneg_left hB hm h2
    exact le_trans (min_le_right _ _) (by linarith)
  · have hle : B / m1 ≤ B / m := by
      rw [div_le_div_iff₀ hm1 hm]
      have := mul_le_mul_of_nonpos_left h1 hB
      linarith [this]
    exact le_trans (min_le_left _ _) (by linarith)

/-- Affine-in-`1/m` survival on a ray `m ≥ m1`: minimum is at `m1`
or in the limit `A`, whichever is smaller. -/
theorem affine_inv_min_ray {A B m m1 : ℝ}
    (hm1 : 0 < m1) (h1 : m1 ≤ m) :
    min (A + B / m1) A ≤ A + B / m := by
  have hm : 0 < m := lt_of_lt_of_le hm1 h1
  rcases le_total 0 B with hB | hB
  · have hle : (0:ℝ) ≤ B / m := div_nonneg hB (le_of_lt hm)
    exact le_trans (min_le_right _ _) (by linarith)
  · have hle : B / m1 ≤ B / m := by
      rw [div_le_div_iff₀ hm1 hm]
      have := mul_le_mul_of_nonpos_left h1 hB
      linarith [this]
    exact le_trans (min_le_left _ _) (by linarith)

end TauReduction
