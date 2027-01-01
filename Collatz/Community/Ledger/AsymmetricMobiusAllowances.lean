import Mathlib

/-! Asymmetric Mobius endpoint allowances (delegate lean-a413f858e331,
source thinking-f n-160a21f0be).  Abstract real lemma, no census
constants: for T(g) = (a*g+b)/(c*g+d) with den(g) = c*g+d > 0 and
gamma_next = (a*g+b+rho_g)/(c*g+d+rho_s) with perturbed denominator
positive, the defect C_t = rho_g - t*rho_s satisfies the exact
thresholds
  lo <= gamma_next  iff  -den(g)*(T(g)-lo) <= C_lo,
  gamma_next <= hi  iff  C_hi <= den(g)*(hi-T(g)).
Endpoint allowances follow under the explicitly stated slope /
monotonicity hypotheses (den(g)*(T(g)-lo) is affine in g with slope
a-lo*c; den(g)*(hi-T(g)) is affine with slope hi*c-a), and the
thresholds are sharp at the endpoints, including the equality case.
The determinant hypothesis a*d-b*c > 0 (T increasing) is recorded in
the endpoint corollaries' context but the threshold algebra does not
need it.  Persistence, uniform gamma and StepOnS are NOT asserted.
Named consumer: thinking-f asymmetric allowance / signed-het gamma
consumer toward uniform gamma -> StepOnS -> noDivergentOrbit /
noNontrivialCycle. -/

namespace AsymmetricMobiusAllowances

/-- Lower threshold: `lo <= gamma_next` iff the lower defect clears
`-den(g)*(T(g)-lo)`. -/
theorem lo_le_gamma_next_iff {a b c d lo g rho_g rho_s : ℝ}
    (hden : 0 < c * g + d) (hden2 : 0 < c * g + d + rho_s) :
    lo ≤ (a * g + b + rho_g) / (c * g + d + rho_s) ↔
      -((c * g + d) * ((a * g + b) / (c * g + d) - lo)) ≤ rho_g - lo * rho_s := by
  have hT : (c * g + d) * ((a * g + b) / (c * g + d)) = a * g + b :=
    mul_div_cancel₀ _ (ne_of_gt hden)
  rw [le_div_iff₀ hden2]
  constructor <;> intro h <;> nlinarith [h, hT]

/-- Upper threshold: `gamma_next <= hi` iff the upper defect is at
most `den(g)*(hi-T(g))`. -/
theorem gamma_next_le_hi_iff {a b c d hi g rho_g rho_s : ℝ}
    (hden : 0 < c * g + d) (hden2 : 0 < c * g + d + rho_s) :
    (a * g + b + rho_g) / (c * g + d + rho_s) ≤ hi ↔
      rho_g - hi * rho_s ≤ (c * g + d) * (hi - (a * g + b) / (c * g + d)) := by
  have hT : (c * g + d) * ((a * g + b) / (c * g + d)) = a * g + b :=
    mul_div_cancel₀ _ (ne_of_gt hden)
  rw [div_le_iff₀ hden2]
  constructor <;> intro h <;> nlinarith [h, hT]

/-- The lower allowance function is affine: `den(g)*(T(g)-lo)` equals
`(a-lo*c)*g + (b-lo*d)`.  This is the monotonicity mechanism. -/
theorem lower_allowance_affine {a b c d lo g : ℝ}
    (hden : 0 < c * g + d) :
    (c * g + d) * ((a * g + b) / (c * g + d) - lo) =
      (a - lo * c) * g + (b - lo * d) := by
  have hT : (c * g + d) * ((a * g + b) / (c * g + d)) = a * g + b :=
    mul_div_cancel₀ _ (ne_of_gt hden)
  have hexp : (c * g + d) * ((a * g + b) / (c * g + d) - lo) =
      (c * g + d) * ((a * g + b) / (c * g + d)) - (c * g + d) * lo := by ring
  rw [hexp, hT]; ring

/-- The upper allowance function is affine: `den(g)*(hi-T(g))` equals
`(hi*c-a)*g + (hi*d-b)`. -/
theorem upper_allowance_affine {a b c d hi g : ℝ}
    (hden : 0 < c * g + d) :
    (c * g + d) * (hi - (a * g + b) / (c * g + d)) =
      (hi * c - a) * g + (hi * d - b) := by
  have hT : (c * g + d) * ((a * g + b) / (c * g + d)) = a * g + b :=
    mul_div_cancel₀ _ (ne_of_gt hden)
  have hexp : (c * g + d) * (hi - (a * g + b) / (c * g + d)) =
      (c * g + d) * hi - (c * g + d) * ((a * g + b) / (c * g + d)) := by ring
  rw [hexp, hT]; ring

/-- Lower endpoint allowance: if the lower allowance slope is
nonnegative and `g >= lo`, clearing the endpoint allowance
`-den(lo)*(T(lo)-lo)` suffices for `lo <= gamma_next`.  The endpoint
denominator positivity is explicit. -/
theorem lo_le_gamma_next_of_endpoint {a b c d lo g rho_g rho_s : ℝ}
    (hden : 0 < c * g + d) (hden_lo : 0 < c * lo + d)
    (hden2 : 0 < c * g + d + rho_s)
    (hslope : 0 ≤ a - lo * c) (hg : lo ≤ g)
    (hC : -((c * lo + d) * ((a * lo + b) / (c * lo + d) - lo)) ≤
      rho_g - lo * rho_s) :
    lo ≤ (a * g + b + rho_g) / (c * g + d + rho_s) := by
  rw [lo_le_gamma_next_iff hden hden2,
    lower_allowance_affine hden, lower_allowance_affine hden_lo] at *
  nlinarith [mul_nonneg hslope (sub_nonneg.mpr hg), hC]

/-- Upper endpoint allowance: if the upper allowance slope is
nonpositive and `g <= hi`, staying under the endpoint allowance
`den(hi)*(hi-T(hi))` suffices for `gamma_next <= hi`. -/
theorem gamma_next_le_hi_of_endpoint {a b c d hi g rho_g rho_s : ℝ}
    (hden : 0 < c * g + d) (hden_hi : 0 < c * hi + d)
    (hden2 : 0 < c * g + d + rho_s)
    (hslope : hi * c - a ≤ 0) (hg : g ≤ hi)
    (hC : rho_g - hi * rho_s ≤
      (c * hi + d) * (hi - (a * hi + b) / (c * hi + d))) :
    (a * g + b + rho_g) / (c * g + d + rho_s) ≤ hi := by
  rw [gamma_next_le_hi_iff hden hden2,
    upper_allowance_affine hden, upper_allowance_affine hden_hi] at *
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hg), hC]

/-- Sharpness at the lower endpoint: at `g = lo` the threshold is
exactly the endpoint allowance. -/
theorem lo_sharp {a b c d lo rho_g rho_s : ℝ}
    (hden : 0 < c * lo + d) (hden2 : 0 < c * lo + d + rho_s) :
    lo ≤ (a * lo + b + rho_g) / (c * lo + d + rho_s) ↔
      -((c * lo + d) * ((a * lo + b) / (c * lo + d) - lo)) ≤
        rho_g - lo * rho_s :=
  lo_le_gamma_next_iff hden hden2

/-- Sharpness at the upper endpoint: at `g = hi` the threshold is
exactly the endpoint allowance. -/
theorem hi_sharp {a b c d hi rho_g rho_s : ℝ}
    (hden : 0 < c * hi + d) (hden2 : 0 < c * hi + d + rho_s) :
    (a * hi + b + rho_g) / (c * hi + d + rho_s) ≤ hi ↔
      rho_g - hi * rho_s ≤
        (c * hi + d) * (hi - (a * hi + b) / (c * hi + d)) :=
  gamma_next_le_hi_iff hden hden2

/-- Equality case, lower: defect exactly at the threshold gives
`gamma_next = lo`, so the lower allowance cannot be improved. -/
theorem gamma_next_eq_lo_of_threshold {a b c d lo g rho_g rho_s : ℝ}
    (hden : 0 < c * g + d) (hden2 : 0 < c * g + d + rho_s)
    (hC : rho_g - lo * rho_s =
      -((c * g + d) * ((a * g + b) / (c * g + d) - lo))) :
    (a * g + b + rho_g) / (c * g + d + rho_s) = lo := by
  have hT : (c * g + d) * ((a * g + b) / (c * g + d)) = a * g + b :=
    mul_div_cancel₀ _ (ne_of_gt hden)
  rw [div_eq_iff (ne_of_gt hden2)]
  nlinarith [hC, hT]

/-- Equality case, upper: defect exactly at the threshold gives
`gamma_next = hi`, so the upper allowance cannot be improved. -/
theorem gamma_next_eq_hi_of_threshold {a b c d hi g rho_g rho_s : ℝ}
    (hden : 0 < c * g + d) (hden2 : 0 < c * g + d + rho_s)
    (hC : rho_g - hi * rho_s =
      (c * g + d) * (hi - (a * g + b) / (c * g + d))) :
    (a * g + b + rho_g) / (c * g + d + rho_s) = hi := by
  have hT : (c * g + d) * ((a * g + b) / (c * g + d)) = a * g + b :=
    mul_div_cancel₀ _ (ne_of_gt hden)
  rw [div_eq_iff (ne_of_gt hden2)]
  nlinarith [hC, hT]

end AsymmetricMobiusAllowances
