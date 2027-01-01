import Mathlib

open Topology

/- [lean-b] lean-bc542e5fa252 stage7 abstract core (DRAFT, do not
   submit until chain1810 finishes).
   R(y) = k(y-a)/(b-y) is positive inside (a,b), log R decomposes,
   and (log R)'(y) = 1/(y-a) + 1/(b-y), the stage2 density factor.
   M-piece formula and log-uniform measure are caller hypotheses:
   CDF/density of the actual measure NOT established. -/

namespace QBCdfStage7

theorem R_pos (k a b y : ℝ) (hk : 0 < k) (h1 : a < y) (h2 : y < b) :
    0 < k * (y - a) / (b - y) := by
  exact div_pos (mul_pos hk (sub_pos.mpr h1)) (sub_pos.mpr h2)

theorem logR_eq (k a b y : ℝ) (hk : 0 < k) (h1 : a < y) (h2 : y < b) :
    Real.log (k * (y - a) / (b - y))
      = Real.log k + Real.log (y - a) - Real.log (b - y) := by
  rw [Real.log_div (ne_of_gt (mul_pos hk (sub_pos.mpr h1)))
        (ne_of_gt (sub_pos.mpr h2)),
    Real.log_mul (ne_of_gt hk) (ne_of_gt (sub_pos.mpr h1))]

theorem hasDerivAt_logR (k a b y : ℝ) (hk : 0 < k)
    (h1 : a < y) (h2 : y < b) :
    HasDerivAt (fun t => Real.log (k * (t - a) / (b - t)))
      (1 / (y - a) + 1 / (b - y)) y := by
  have hev : (fun t => Real.log (k * (t - a) / (b - t)))
      =ᶠ[𝓝 y] (fun t => Real.log k + Real.log (t - a)
        - Real.log (b - t)) := by
    have hopen : Set.Ioo a b ∈ 𝓝 y := Ioo_mem_nhds h1 h2
    filter_upwards [hopen] with t ht
    exact logR_eq k a b t hk ht.1 ht.2
  rw [hev.hasDerivAt_iff]
  have hd1 : HasDerivAt (fun t => Real.log (t - a)) (1 / (y - a)) y := by
    have h := ((hasDerivAt_id y).sub_const a).log
      (sub_ne_zero.mpr (ne_of_gt h1))
    simpa using h
  have hd2 : HasDerivAt (fun t => Real.log (b - t)) (-1 / (b - y)) y := by
    have h := ((hasDerivAt_const y b).sub (hasDerivAt_id y)).log
      (sub_ne_zero.mpr (ne_of_gt h2))
    simpa using h
  have hsum := ((hasDerivAt_const y (Real.log k)).add hd1).sub hd2
  convert hsum using 1
  ring

/-- Density: F'(y) = (1/(y-a) + 1/(b-y)) / log (3/2). -/
theorem hasDerivAt_cdf (k a b y : ℝ) (hk : 0 < k)
    (h1 : a < y) (h2 : y < b) :
    HasDerivAt
      (fun t => Real.log (k * (t - a) / (b - t)) / Real.log (3 / 2))
      ((1 / (y - a) + 1 / (b - y)) / Real.log (3 / 2)) y :=
  (hasDerivAt_logR k a b y hk h1 h2).div_const _

end QBCdfStage7
