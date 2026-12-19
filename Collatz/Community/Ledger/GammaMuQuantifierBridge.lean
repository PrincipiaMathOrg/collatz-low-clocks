import Mathlib

/-! Gamma(mu) quantifier bridge (lean-d companion;
consumer think-7ab1dfc01180 pin Gamma(mu) sup/inf
quantifier, auditor GAP n-aba02b12dd interpolation
not certified; mu0.495 n-a17a132420, mu0.50
n-d293496278).
Abstract conditional form only: the actual Gamma(mu)
definition is NOT pinned here, no interpolation for
the concrete Gamma is asserted, Gamma paper+finite
bounds enter only as explicit hypotheses, and Gamma
is NOT Lean-established. Draft lean-d 2026-12-18. -/

namespace GammaMuQuantifierBridge

/-- Sup-type (additive/log scale): if every affine
member lies below G and the bound is attained at the
interpolated point, G is convex there. This is the
direction that licenses interpolation of upper
bounds. -/
theorem convex_of_sup_affine {ι : Type*}
    {G : ℚ → ℚ} {a b : ι → ℚ}
    (hle : ∀ (i : ι) (mu : ℚ), a i + mu * b i ≤ G mu)
    {mu0 mu1 t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hatt : ∃ i : ι,
      G ((1 - t) * mu0 + t * mu1) =
        a i + ((1 - t) * mu0 + t * mu1) * b i) :
    G ((1 - t) * mu0 + t * mu1) ≤
      (1 - t) * G mu0 + t * G mu1 := by
  rcases hatt with ⟨i, hi⟩
  have h0 := hle i mu0
  have h1 := hle i mu1
  have hw0 : 0 ≤ 1 - t := by linarith
  have e : a i + ((1 - t) * mu0 + t * mu1) * b i =
      (1 - t) * (a i + mu0 * b i) +
        t * (a i + mu1 * b i) := by ring
  rw [hi, e]
  have := add_le_add
    (mul_le_mul_of_nonneg_left h0 hw0)
    (mul_le_mul_of_nonneg_left h1 ht0)
  linarith

/-- Inf-type (additive/log scale): if G lies below
every affine member and the bound is attained at the
interpolated point, G is concave there: the reverse
inequality, which does NOT license interpolating
upper bounds from endpoints. -/
theorem concave_of_inf_affine {ι : Type*}
    {G : ℚ → ℚ} {a b : ι → ℚ}
    (hle : ∀ (i : ι) (mu : ℚ), G mu ≤ a i + mu * b i)
    {mu0 mu1 t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hatt : ∃ i : ι,
      G ((1 - t) * mu0 + t * mu1) =
        a i + ((1 - t) * mu0 + t * mu1) * b i) :
    (1 - t) * G mu0 + t * G mu1 ≤
      G ((1 - t) * mu0 + t * mu1) := by
  rcases hatt with ⟨i, hi⟩
  have h0 := hle i mu0
  have h1 := hle i mu1
  have hw0 : 0 ≤ 1 - t := by linarith
  have e : a i + ((1 - t) * mu0 + t * mu1) * b i =
      (1 - t) * (a i + mu0 * b i) +
        t * (a i + mu1 * b i) := by ring
  rw [hi, e]
  have := add_le_add
    (mul_le_mul_of_nonneg_left h0 hw0)
    (mul_le_mul_of_nonneg_left h1 ht0)
  linarith

/-- Midpoint log-convexity hypothesis plus endpoint
upper bounds gives the squared midpoint bound.
Log-convexity is an explicit hypothesis, not derived
from endpoint bounds. -/
theorem midpoint_sq_le {G : ℚ → ℚ} {mu0 mu1 A B : ℚ}
    (hlog : G ((mu0 + mu1) / 2) ^ 2 ≤ G mu0 * G mu1)
    (hA : G mu0 ≤ A) (hB : G mu1 ≤ B)
    (h0 : 0 ≤ G mu0) (h1 : 0 ≤ G mu1) :
    G ((mu0 + mu1) / 2) ^ 2 ≤ A * B := by
  have hmul : G mu0 * G mu1 ≤ A * B :=
    mul_le_mul hA hB h1 (le_trans h0 hA)
  linarith

/-- Concrete conditional midpoint: IF Gamma satisfies
midpoint log-convexity at mu = 99/200, 1/2 and the
certified endpoint bounds hold as hypotheses, then
Gamma(199/400) ≤ 153577/100000. Neither hypothesis
is asserted here. -/
theorem gamma_midpoint_conditional {G : ℚ → ℚ}
    (hlog : G (199 / 400) ^ 2 ≤ G (99 / 200) * G (1 / 2))
    (h495 : G (99 / 200) ≤ 76807 / 50000)
    (h500 : G (1 / 2) ≤ 10000 / 6513)
    (h0 : 0 ≤ G (99 / 200))
    (h0' : 0 ≤ G (1 / 2))
    (hmid : 0 ≤ G (199 / 400)) :
    G (199 / 400) ≤ 153577 / 100000 := by
  have hsq : G (199 / 400) ^ 2 ≤
      (153577 / 100000 : ℚ) ^ 2 := by
    have hmul : G (99 / 200) * G (1 / 2) ≤
        (76807 / 50000 : ℚ) * (10000 / 6513) :=
      mul_le_mul h495 h500 h0' (le_trans h0 h495)
    have hnum : (76807 / 50000 : ℚ) * (10000 / 6513) ≤
        (153577 / 100000) ^ 2 := by norm_num
    linarith
  have habs := abs_le_of_sq_le_sq hsq (by norm_num)
  exact le_trans (le_abs_self _) habs

/-- Endpoint upper bounds alone do not license
midpoint interpolation: a function can meet both
endpoint bounds and violate the midpoint squared
bound. Some quantifier/log-convexity input is
essential. -/
theorem endpoint_bounds_not_enough :
    ∃ G : ℚ → ℚ, G 0 ≤ 1 ∧ G 1 ≤ 1 ∧
      ¬ G ((0 + 1) / 2) ^ 2 ≤ G 0 * G 1 := by
  refine ⟨fun mu => if mu = 1 / 2 then 2 else 1,
    ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

end GammaMuQuantifierBridge
