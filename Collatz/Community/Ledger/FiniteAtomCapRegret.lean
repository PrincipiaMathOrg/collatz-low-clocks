import Mathlib

/-!
# Finite-atom cap regret: convex order and VOI envelope sign (abstract)

Atoms `c₁ < m < c₂` with `c₂ - m = m - c₁ = s > 0`.  The law at parameter
`p ∈ [0, 1/2]` puts mass `p` on each endpoint and `1 - 2p` on `m`.
`R p x = E_p[max (x - c) 0]` is the finite-atom expectation, written as an
explicit three-term sum (no measure theory needed).

Results:
1. Piecewise form of `R p x`; hence `p ≤ p'` implies `R p x ≤ R p' x`
   (convex order in `p`).
2. For concave `g`, `E_p[g c]` is affine nonincreasing in `p` with slope
   `g c₁ + g c₂ - 2 * g m ≤ 0`.
3. `pre p = sup_x (g x - w * R p x)` is nonincreasing in `p` for `w > 0`
   (under an explicit bounded-above hypothesis), and the envelope identity
   `dVOI/dp = (g c₁ + g c₂ - 2 * g m) + w * (dR_p/dp)(x*)` holds under the
   named differentiability hypothesis on `pre` at `p` with unique maximizer
   `x*`, where `(dR_p/dp)(x*)` is `x* - c₁` on `(c₁, m)`, `c₂ - x*` on
   `(m, c₂)`, and `0` outside `[c₁, c₂]`.  In particular VOI need not be
   monotone: its derivative is the sum of a nonpositive term and a
   nonnegative term.

Abstract cap-uncertainty pricing only.  Nothing here proves persistence,
a uniform gamma, StepOnS, or either open Collatz step.
-/

namespace FiniteAtomCapRegret

/-- Finite-atom expectation of `f` under the law with endpoint mass `p`. -/
def expect (c₁ m c₂ p : ℝ) (f : ℝ → ℝ) : ℝ :=
  p * f c₁ + (1 - 2 * p) * f m + p * f c₂

/-- Cap regret `R_p(x) = E_p[max (x - c) 0]`. -/
def R (c₁ m c₂ p x : ℝ) : ℝ :=
  expect c₁ m c₂ p (fun c => max (x - c) 0)

/-- The `p`-coefficient of `R p x`: `R p x = max (x - m) 0 + p * coef`. -/
noncomputable def coef (c₁ m c₂ x : ℝ) : ℝ :=
  if x ≤ c₁ then 0
  else if x < m then x - c₁
  else if x < c₂ then c₂ - x
  else 0

section Piecewise

variable {c₁ m c₂ s p x : ℝ}

theorem c₁_lt_m (hs : 0 < s) (h1 : m - c₁ = s) : c₁ < m := by linarith
theorem m_lt_c₂ (hs : 0 < s) (h2 : c₂ - m = s) : m < c₂ := by linarith
theorem c₁_lt_c₂ (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) : c₁ < c₂ := by linarith

/-- Piecewise form, region `x ≤ c₁`. -/
theorem R_of_le_c₁ (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (hx : x ≤ c₁) : R c₁ m c₂ p x = 0 := by
  have hm : x ≤ m := le_trans hx (le_of_lt (c₁_lt_m hs h1))
  have hc : x ≤ c₂ := le_trans hx (le_of_lt (c₁_lt_c₂ hs h1 h2))
  simp [R, expect, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr hm), max_eq_right (sub_nonpos.mpr hc)]

/-- Piecewise form, region `c₁ ≤ x ≤ m`. -/
theorem R_of_c₁_le_le_m (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (hx1 : c₁ ≤ x) (hx2 : x ≤ m) :
    R c₁ m c₂ p x = p * (x - c₁) := by
  have hc : x ≤ c₂ := le_trans hx2 (le_of_lt (m_lt_c₂ hs h2))
  simp [R, expect, max_eq_left (sub_nonneg.mpr hx1),
    max_eq_right (sub_nonpos.mpr hx2), max_eq_right (sub_nonpos.mpr hc)]

/-- Piecewise form, region `m ≤ x ≤ c₂`. -/
theorem R_of_m_le_le_c₂ (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (hx1 : m ≤ x) (hx2 : x ≤ c₂) :
    R c₁ m c₂ p x = (x - m) + p * (c₂ - x) := by
  have hc : c₁ ≤ x := le_trans (le_of_lt (c₁_lt_m hs h1)) hx1
  have heq : c₂ - c₁ = 2 * s := by linarith
  simp only [R, expect, max_eq_left (sub_nonneg.mpr hc),
    max_eq_left (sub_nonneg.mpr hx1), max_eq_right (sub_nonpos.mpr hx2)]
  linear_combination -p * heq + 2 * p * h1

/-- Piecewise form, region `c₂ ≤ x`. -/
theorem R_of_c₂_le (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (hx : c₂ ≤ x) : R c₁ m c₂ p x = x - m := by
  have hc : c₁ ≤ x := le_trans (le_of_lt (c₁_lt_c₂ hs h1 h2)) hx
  have hm : m ≤ x := le_trans (le_of_lt (m_lt_c₂ hs h2)) hx
  simp only [R, expect, max_eq_left (sub_nonneg.mpr hc),
    max_eq_left (sub_nonneg.mpr hm), max_eq_left (sub_nonneg.mpr hx)]
  have e1 : x - c₁ = (x - m) + s := by linarith
  have e2 : x - c₂ = (x - m) - s := by linarith
  rw [e1, e2]
  ring

/-- Affine decomposition `R p x = max (x - m) 0 + p * coef x`, with
`coef x ≥ 0`.  This is the exact `dR_p/dp` as a function of `x`. -/
theorem R_eq (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (p x : ℝ) :
    R c₁ m c₂ p x = max (x - m) 0 + p * coef c₁ m c₂ x := by
  rcases le_total x c₁ with hx | hx
  · rw [R_of_le_c₁ hs h1 h2 hx]
    have hm : x ≤ m := le_trans hx (le_of_lt (c₁_lt_m hs h1))
    simp [coef, hx, max_eq_right (sub_nonpos.mpr hm)]
  · rcases le_total x m with hx2 | hx2
    · rw [R_of_c₁_le_le_m hs h1 h2 hx hx2]
      rcases eq_or_lt_of_le hx2 with hxm | hlt
      · have hcoef : coef c₁ m c₂ x = s := by
          rw [hxm]
          simp [coef, not_le.mpr (c₁_lt_m hs h1), m_lt_c₂ hs h2, h2]
        rw [hcoef, hxm]
        simp [h1]
      · have hne : ¬ x ≤ c₁ ∨ x = c₁ := by
          rcases eq_or_lt_of_le hx with rfl | hlt1
          · exact Or.inr rfl
          · exact Or.inl (not_le.mpr hlt1)
        rcases hne with hne | rfl
        · simp [coef, hne, hlt, max_eq_right (sub_nonpos.mpr hx2)]
        · simp [coef, max_eq_right (sub_nonpos.mpr hx2)]
    · rcases le_total x c₂ with hx3 | hx3
      · rw [R_of_m_le_le_c₂ hs h1 h2 hx2 hx3]
        rcases eq_or_lt_of_le hx3 with hxc | hlt
        · have hcoef : coef c₁ m c₂ x = 0 := by
            rw [hxc]
            simp [coef, not_le.mpr (c₁_lt_c₂ hs h1 h2),
              not_lt.mpr (le_of_lt (m_lt_c₂ hs h2))]
          rw [hcoef, hxc]
          simp [max_eq_left (sub_nonneg.mpr (le_of_lt (m_lt_c₂ hs h2)))]
        · have hne1 : ¬ x ≤ c₁ := not_le.mpr (lt_of_lt_of_le (c₁_lt_m hs h1) hx2)
          have hne2 : ¬ x < m := not_lt.mpr hx2
          simp [coef, hne1, hne2, hlt, max_eq_left (sub_nonneg.mpr hx2)]
      · rw [R_of_c₂_le hs h1 h2 hx3]
        have hne1 : ¬ x ≤ c₁ :=
          not_le.mpr (lt_of_lt_of_le (c₁_lt_c₂ hs h1 h2) hx3)
        have hne2 : ¬ x < m :=
          not_lt.mpr (le_trans (le_of_lt (m_lt_c₂ hs h2)) hx3)
        have hne3 : ¬ x < c₂ := not_lt.mpr hx3
        have hm : m ≤ x := le_trans (le_of_lt (m_lt_c₂ hs h2)) hx3
        simp [coef, hne1, hne2, hne3, max_eq_left (sub_nonneg.mpr hm)]

theorem coef_nonneg (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (x : ℝ) : 0 ≤ coef c₁ m c₂ x := by
  unfold coef
  split_ifs with h1x h2x h3x
  · exact le_rfl
  · linarith [c₁_lt_m hs h1]
  · linarith
  · exact le_rfl

/-- Convex order: `R p x` is nondecreasing in `p`. -/
theorem R_mono (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) {p p' : ℝ} (hpp : p ≤ p') (x : ℝ) :
    R c₁ m c₂ p x ≤ R c₁ m c₂ p' x := by
  rw [R_eq hs h1 h2 p x, R_eq hs h1 h2 p' x]
  have hc := coef_nonneg hs h1 h2 x
  have : p * coef c₁ m c₂ x ≤ p' * coef c₁ m c₂ x :=
    mul_le_mul_of_nonneg_right hpp hc
  linarith

/-- `dR_p/dp` at `x`, on the open regions and outside `[c₁, c₂]`. -/
theorem hasDerivAt_R (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (p x : ℝ) :
    HasDerivAt (fun q => R c₁ m c₂ q x) (coef c₁ m c₂ x) p := by
  have hfun : (fun q => R c₁ m c₂ q x)
      = fun q => max (x - m) 0 + q * coef c₁ m c₂ x := by
    funext q
    exact R_eq hs h1 h2 q x
  rw [hfun]
  simpa using ((hasDerivAt_id p).mul_const (coef c₁ m c₂ x)).const_add
    (max (x - m) 0)

theorem coef_of_mem_left (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) {x : ℝ} (h1x : c₁ < x) (h2x : x < m) :
    coef c₁ m c₂ x = x - c₁ := by
  simp [coef, not_le.mpr h1x, h2x]

theorem coef_of_mem_right (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) {x : ℝ} (h1x : m < x) (h2x : x < c₂) :
    coef c₁ m c₂ x = c₂ - x := by
  have : ¬ x ≤ c₁ := not_le.mpr (lt_trans (c₁_lt_m hs h1) h1x)
  simp [coef, this, not_lt.mpr (le_of_lt h1x), h2x]

theorem coef_of_outside (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) {x : ℝ} (hx : x < c₁ ∨ c₂ < x) :
    coef c₁ m c₂ x = 0 := by
  rcases hx with hx | hx
  · simp [coef, le_of_lt hx]
  · have h1x : ¬ x ≤ c₁ :=
      not_le.mpr (lt_trans (c₁_lt_c₂ hs h1 h2) hx)
    have h2x : ¬ x ≤ m := not_le.mpr (lt_trans (m_lt_c₂ hs h2) hx)
    simp [coef, h1x, not_lt.mpr (le_of_lt (lt_trans (m_lt_c₂ hs h2) hx)), not_lt.mpr (le_of_lt hx), h2x]

end Piecewise

section ConcaveExpectation

variable {c₁ m c₂ s : ℝ}
variable {g : ℝ → ℝ}

/-- `E_p[g c]` is affine in `p` with slope `g c₁ + g c₂ - 2 * g m`. -/
theorem expect_affine (p : ℝ) :
    expect c₁ m c₂ p g = g m + p * (g c₁ + g c₂ - 2 * g m) := by
  simp [expect]
  ring

/-- For concave `g` the slope is nonpositive, so `E_p[g c]` is
nonincreasing in `p`. -/
theorem expect_slope_nonpos (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (hg : ConcaveOn ℝ Set.univ g) :
    g c₁ + g c₂ - 2 * g m ≤ 0 := by
  have hmid : m = (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂ := by
    simp only [smul_eq_mul]
    linarith
  have h := hg.2 (Set.mem_univ c₁) (Set.mem_univ c₂)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [← hmid] at h
  simp only [smul_eq_mul] at h
  linarith

theorem expect_antitone (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (hg : ConcaveOn ℝ Set.univ g) {p p' : ℝ}
    (hpp : p ≤ p') :
    expect c₁ m c₂ p' g ≤ expect c₁ m c₂ p g := by
  rw [expect_affine p, expect_affine p']
  have hslope := expect_slope_nonpos hs h1 h2 hg
  have : p' * (g c₁ + g c₂ - 2 * g m) ≤ p * (g c₁ + g c₂ - 2 * g m) :=
    mul_le_mul_of_nonpos_right hpp hslope
  linarith

theorem hasDerivAt_expect (p : ℝ) :
    HasDerivAt (fun q => expect c₁ m c₂ q g)
      (g c₁ + g c₂ - 2 * g m) p := by
  have hfun : (fun q => expect c₁ m c₂ q g)
      = fun q => g m + q * (g c₁ + g c₂ - 2 * g m) := by
    funext q
    exact expect_affine q
  rw [hfun]
  simpa using ((hasDerivAt_id p).mul_const (g c₁ + g c₂ - 2 * g m)).const_add
    (g m)

end ConcaveExpectation

section PreVOI

variable {c₁ m c₂ s w : ℝ}
variable {g : ℝ → ℝ}

/-- Pre-commitment value `pre p = sup_x (g x - w * R p x)`. -/
noncomputable def pre (c₁ m c₂ : ℝ) (g : ℝ → ℝ) (w p : ℝ) : ℝ :=
  sSup (Set.range fun x => g x - w * R c₁ m c₂ p x)

/-- Value of information `VOI p = E_p[g c] - pre p`. -/
noncomputable def VOI (c₁ m c₂ : ℝ) (g : ℝ → ℝ) (w p : ℝ) : ℝ :=
  expect c₁ m c₂ p g - pre c₁ m c₂ g w p

/-- `pre` is nonincreasing in `p` for `w > 0`, under the explicit
bounded-above hypothesis at the smaller parameter. -/
theorem pre_antitone (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) (hw : 0 < w) {p p' : ℝ} (hpp : p ≤ p')
    (hbdd : BddAbove (Set.range fun x => g x - w * R c₁ m c₂ p x)) :
    pre c₁ m c₂ g w p' ≤ pre c₁ m c₂ g w p := by
  unfold pre
  apply csSup_le
  · exact ⟨g 0 - w * R c₁ m c₂ p' 0, 0, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have hR := R_mono hs h1 h2 hpp x
    have hle : w * R c₁ m c₂ p x ≤ w * R c₁ m c₂ p' x :=
      mul_le_mul_of_nonneg_left hR (le_of_lt hw)
    have hmem : g x - w * R c₁ m c₂ p x
        ∈ Set.range (fun x => g x - w * R c₁ m c₂ p x) :=
      Set.mem_range_self x
    have hsup := le_csSup hbdd hmem
    linarith

/-- Envelope identity, conditional on the named differentiability
hypothesis for `pre` at `p`: if `x*` is the (unique) maximizer and
`pre` has derivative `-w * coef x*` at `p` (the envelope derivative,
since `dR_p/dp (x*) = coef x*`), then
`dVOI/dp = (g c₁ + g c₂ - 2 * g m) + w * coef x*`.
The two terms have opposite signs for concave `g` and `w > 0`, so VOI
need not be monotone in `p`. -/
theorem hasDerivAt_VOI (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) {p xstar : ℝ}
    (hpre : HasDerivAt (fun q => pre c₁ m c₂ g w q)
      (-w * coef c₁ m c₂ xstar) p) :
    HasDerivAt (fun q => VOI c₁ m c₂ g w q)
      ((g c₁ + g c₂ - 2 * g m) + w * coef c₁ m c₂ xstar) p := by
  have hexp := hasDerivAt_expect (c₁ := c₁) (m := m) (c₂ := c₂) (g := g) p
  have h := hexp.sub hpre
  have hfun : (fun q => VOI c₁ m c₂ g w q)
      = fun q => expect c₁ m c₂ q g - pre c₁ m c₂ g w q := rfl
  rw [hfun]
  convert h using 1
  ring

/-- The envelope derivative value on `(c₁, m)`: `dVOI/dp` equals
`(g c₁ + g c₂ - 2 * g m) + w * (x* - c₁)`. -/
theorem hasDerivAt_VOI_left (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) {p xstar : ℝ}
    (hpre : HasDerivAt (fun q => pre c₁ m c₂ g w q)
      (-w * coef c₁ m c₂ xstar) p)
    (h1x : c₁ < xstar) (h2x : xstar < m) :
    HasDerivAt (fun q => VOI c₁ m c₂ g w q)
      ((g c₁ + g c₂ - 2 * g m) + w * (xstar - c₁)) p := by
  have h := hasDerivAt_VOI hs h1 h2 (xstar := xstar) hpre
  rwa [coef_of_mem_left hs h1 h2 h1x h2x] at h

/-- The envelope derivative value on `(m, c₂)`: `dVOI/dp` equals
`(g c₁ + g c₂ - 2 * g m) + w * (c₂ - x*)`. -/
theorem hasDerivAt_VOI_right (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) {p xstar : ℝ}
    (hpre : HasDerivAt (fun q => pre c₁ m c₂ g w q)
      (-w * coef c₁ m c₂ xstar) p)
    (h1x : m < xstar) (h2x : xstar < c₂) :
    HasDerivAt (fun q => VOI c₁ m c₂ g w q)
      ((g c₁ + g c₂ - 2 * g m) + w * (c₂ - xstar)) p := by
  have h := hasDerivAt_VOI hs h1 h2 (xstar := xstar) hpre
  rwa [coef_of_mem_right hs h1 h2 h1x h2x] at h

/-- The envelope derivative value outside `[c₁, c₂]`: `dVOI/dp` equals
the concave slope `g c₁ + g c₂ - 2 * g m` alone. -/
theorem hasDerivAt_VOI_outside (hs : 0 < s) (h1 : m - c₁ = s) (h2 : c₂ - m = s) {p xstar : ℝ}
    (hpre : HasDerivAt (fun q => pre c₁ m c₂ g w q)
      (-w * coef c₁ m c₂ xstar) p)
    (hx : xstar < c₁ ∨ c₂ < xstar) :
    HasDerivAt (fun q => VOI c₁ m c₂ g w q)
      (g c₁ + g c₂ - 2 * g m) p := by
  have h := hasDerivAt_VOI hs h1 h2 (xstar := xstar) hpre
  rw [coef_of_outside hs h1 h2 hx] at h
  simpa using h

end PreVOI

end FiniteAtomCapRegret
