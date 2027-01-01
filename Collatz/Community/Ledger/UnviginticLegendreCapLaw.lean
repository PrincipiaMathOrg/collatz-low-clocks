import Mathlib

open scoped Topology

namespace CollatzConjecture.UnviginticLegendreCapLaw

/-- Degree-21 Legendre cap law (abstract polynomial lemmas, no census
or pricing identification). Exact algebra scope: endpoint values,
factorization (sharp endpoint bound not proved),
degree-21/22 moments. Twenty-region sign brackets not formalized. -/
noncomputable def B (u : ℝ) : ℝ :=
  u ^ 21 - 210 * u ^ 19 / 41 + 5985 * u ^ 17 / 533
    - 271320 * u ^ 15 / 19721 + 203490 * u ^ 13 / 19721
    - 81396 * u ^ 11 / 16687 + 67830 * u ^ 9 / 47027
    - 348840 * u ^ 7 / 1363783 + 33915 * u ^ 5 / 1363783
    - 4522 * u ^ 3 / 4091349 + 2261 * u ^ 1 / 156835045

noncomputable def F (t : ℝ) : ℝ :=
  -323 / 10351112970 + 2261 * t ^ 2 / 313670090
    - 2261 * t ^ 4 / 8182698 + 11305 * t ^ 6 / 2727566
    - 43605 * t ^ 8 / 1363783 + 6783 * t ^ 10 / 47027
    - 6783 * t ^ 12 / 16687 + 14535 * t ^ 14 / 19721
    - 33915 * t ^ 16 / 39442 + 665 * t ^ 18 / 1066
    - 21 * t ^ 20 / 82 + t ^ 22 / 22

noncomputable def Q (y : ℝ) : ℝ :=
  y ^ 9 / 506 - 171 * y ^ 8 / 20746 + 1938 * y ^ 7 / 134849
    - 67830 * y ^ 6 / 4989413 + 2907 * y ^ 5 / 383801
    - 969 * y ^ 4 / 383801 + 5814 * y ^ 3 / 11897831
    - 17442 * y ^ 2 / 345037099 + 1615 * y / 690074198
    - 323 / 10351112970

noncomputable def R (t : ℝ) : ℝ :=
  -323 * t / 10351112970 + 2261 * t ^ 3 / 941010270
    - 2261 * t ^ 5 / 40913490 + 1615 * t ^ 7 / 2727566
    - 4845 * t ^ 9 / 1363783 + 6783 * t ^ 11 / 517297
    - 6783 * t ^ 13 / 216931 + 969 * t ^ 15 / 19721
    - 1995 * t ^ 17 / 39442 + 35 * t ^ 19 / 1066
    - t ^ 21 / 82 + t ^ 23 / 506

theorem R_factor (t : ℝ) : R t = t * (t ^ 2 - 1) ^ 2 * Q (t ^ 2) := by
  unfold R Q; ring

theorem F_even (t : ℝ) : F (-t) = F t := by unfold F; ring
theorem R_odd (t : ℝ) : R (-t) = -R t := by unfold R; ring
theorem B_odd (u : ℝ) : B (-u) = -B u := by unfold B; ring

theorem values :
    F 1 = 0 ∧ F (-1) = 0 ∧ R 0 = 0 ∧ R 1 = 0 ∧ R (-1) = 0 ∧
    B 1 = 262144 / 67282234305 ∧ B (-1) = -262144 / 67282234305 := by
  norm_num [F, R, B]

/-- Degree-21 moment (dm21) and degree-22 moment. -/
theorem moment21 :
    (∫ u in (-1 : ℝ)..1, u ^ 21 * (B u / 2))
      = 68719476736 / 194656659282135509820075 := by
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun u => (2261/7214412070) * u^23 + (-2261/102283725) * u^25
        + (11305/24548094) * u^27 + (-174420/39549707) * u^29
        + (33915/1457837) * u^31 + (-13566/183557) * u^33
        + (2907/19721) * u^35 + (-135660/729677) * u^37
        + (1995/13858) * u^39 + (-105/1681) * u^41 + (1/86) * u^43)
      (u ^ 21 * (B u / 2)) u := by
    intro u
    have h := (hasDerivAt_pow 23 u).const_mul (2261/7214412070 : ℝ)
    have h := h.add ((hasDerivAt_pow 25 u).const_mul (-2261/102283725 : ℝ))
    have h := h.add ((hasDerivAt_pow 27 u).const_mul (11305/24548094 : ℝ))
    have h := h.add ((hasDerivAt_pow 29 u).const_mul (-174420/39549707 : ℝ))
    have h := h.add ((hasDerivAt_pow 31 u).const_mul (33915/1457837 : ℝ))
    have h := h.add ((hasDerivAt_pow 33 u).const_mul (-13566/183557 : ℝ))
    have h := h.add ((hasDerivAt_pow 35 u).const_mul (2907/19721 : ℝ))
    have h := h.add ((hasDerivAt_pow 37 u).const_mul (-135660/729677 : ℝ))
    have h := h.add ((hasDerivAt_pow 39 u).const_mul (1995/13858 : ℝ))
    have h := h.add ((hasDerivAt_pow 41 u).const_mul (-105/1681 : ℝ))
    have h := h.add ((hasDerivAt_pow 43 u).const_mul (1/86 : ℝ))
    refine h.congr_deriv ?_
    unfold B
    ring
  have hcont : Continuous fun u => u ^ 21 * (B u / 2) := by
    unfold B
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num

theorem moment22 :
    (∫ u in (-1 : ℝ)..1, u ^ 22 * (B u / 2)) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun u => (2261/7528082160) * u^24 + (-2261/106375074) * u^26
        + (4845/10910264) * u^28 + (-5814/1363783) * u^30
        + (33915/1504864) * u^32 + (-1197/16687) * u^34
        + (11305/78884) * u^36 + (-3570/19721) * u^38
        + (1197/8528) * u^40 + (-5/82) * u^42 + (1/88) * u^44)
      (u ^ 22 * (B u / 2)) u := by
    intro u
    have h := (hasDerivAt_pow 24 u).const_mul (2261/7528082160 : ℝ)
    have h := h.add ((hasDerivAt_pow 26 u).const_mul (-2261/106375074 : ℝ))
    have h := h.add ((hasDerivAt_pow 28 u).const_mul (4845/10910264 : ℝ))
    have h := h.add ((hasDerivAt_pow 30 u).const_mul (-5814/1363783 : ℝ))
    have h := h.add ((hasDerivAt_pow 32 u).const_mul (33915/1504864 : ℝ))
    have h := h.add ((hasDerivAt_pow 34 u).const_mul (-1197/16687 : ℝ))
    have h := h.add ((hasDerivAt_pow 36 u).const_mul (11305/78884 : ℝ))
    have h := h.add ((hasDerivAt_pow 38 u).const_mul (-3570/19721 : ℝ))
    have h := h.add ((hasDerivAt_pow 40 u).const_mul (1197/8528 : ℝ))
    have h := h.add ((hasDerivAt_pow 42 u).const_mul (-5/82 : ℝ))
    have h := h.add ((hasDerivAt_pow 44 u).const_mul (1/88 : ℝ))
    refine h.congr_deriv ?_
    unfold B
    ring
  have hcont : Continuous fun u => u ^ 22 * (B u / 2) := by
    unfold B
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num

end CollatzConjecture.UnviginticLegendreCapLaw
