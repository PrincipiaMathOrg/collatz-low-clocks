import Collatz.Ledger.ShortcutStationaryDirichlet
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Centered Dirichlet weights of balanced shortcut triples -/

namespace CollatzConjecture

open Function Set

private theorem stationaryProfile_eq_prefix {p : ℕ → ℝ}
    (hp : ∀ u, p u = shortcutSurvival 1 u * p (shortcutStep u)) :
    ∀ t u : ℕ, p u = shortcutSurvival t u * p (shortcutStep^[t] u) := by
  intro t
  induction t with
  | zero => intro u; simp [shortcutSurvival, shortcutPrefixCorrection]
  | succ t ih =>
    intro u
    rw [shortcutSurvival_succ_start, iterate_succ_apply, mul_assoc, ← ih (shortcutStep u)]
    exact hp u

/-- Equal clocks and odd counts at a common hit give exactly the same
reciprocal-weighted stationary value at the two starts. -/
theorem stationaryHarmonicWeight_eq_of_balanced_hit {p : ℕ → ℝ}
    (hp : ∀ u, p u = shortcutSurvival 1 u * p (shortcutStep u))
    {t u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hstate : shortcutStep^[t] u = shortcutStep^[t] v)
    (hcount : shortcutOddCount t u = shortcutOddCount t v) :
    p u / (u : ℝ) = p v / (v : ℝ) := by
  have hs := shortcutEndpointScore_eq_of_same_clock_hit (le_refl t) hstate hcount
  have he : shortcutSurvival t u / (u : ℝ) = shortcutSurvival t v / (v : ℝ) := by
    rw [shortcutSurvival_div_eq_endpointScore_inv t hu,
      shortcutSurvival_div_eq_endpointScore_inv t hv, hs]
  calc
    _ = (shortcutSurvival t u / (u : ℝ)) * p (shortcutStep^[t] u) := by
      rw [stationaryProfile_eq_prefix hp t u]
      ring
    _ = (shortcutSurvival t v / (v : ℝ)) * p (shortcutStep^[t] v) := by rw [he, hstate]
    _ = _ := by rw [stationaryProfile_eq_prefix hp t v]; ring

private theorem convexOn_rpow_nonpos {b : ℝ} (hb : b ≤ 0) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x ^ b) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioi _)
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi, Real.deriv_rpow_const']
    intro x hx
    exact ((Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).const_mul b).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    change 0 ≤ deriv (deriv (fun z : ℝ => z ^ b)) x
    rw [Real.deriv_rpow_const']
    have h := ((Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne') (p := b - 1)).const_mul b).deriv
    rw [h]
    exact mul_nonneg_of_nonpos_of_nonpos hb
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (mem_Ioi.mp hx).le _))

private theorem stationaryDirichletTerm_factor (p : ℕ → ℝ) (s : ℝ) {n : ℕ} (hn : 0 < n) :
    stationaryDirichletTerm p s n = (p n / (n : ℝ)) * (n : ℝ) ^ (1 - s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [stationaryDirichletTerm, Real.rpow_sub hn', Real.rpow_one]
  field_simp [hn'.ne', (Real.rpow_pos_of_pos hn' s).ne']

/-- A balanced stationary triple contributes nonpositively to a centered
Dirichlet sum when its middle member is the selected residue. -/
theorem stationaryDirichletTerm_middle_le_of_balanced_triple {p : ℕ → ℝ}
    (hp : ∀ u, p u = shortcutSurvival 1 u * p (shortcutStep u))
    {n t : ℕ} (hn : 0 < n) (hpos : 0 ≤ p (n + 1)) {s : ℝ} (hs : 1 ≤ s)
    (hL : shortcutStep^[t] n = shortcutStep^[t] (n + 1))
    (hR : shortcutStep^[t] (n + 2) = shortcutStep^[t] (n + 1))
    (hkL : shortcutOddCount t n = shortcutOddCount t (n + 1))
    (hkR : shortcutOddCount t (n + 2) = shortcutOddCount t (n + 1)) :
    2 * stationaryDirichletTerm p s (n + 1) ≤
      stationaryDirichletTerm p s n + stationaryDirichletTerm p s (n + 2) := by
  have hn1 : 0 < n + 1 := by omega
  have hn2 : 0 < n + 2 := by omega
  have hc := (convexOn_rpow_nonpos (by linarith : 1 - s ≤ 0)).2
    (mem_Ioi.mpr (show (0 : ℝ) < n from by exact_mod_cast hn))
    (mem_Ioi.mpr (show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) from by exact_mod_cast hn2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmean : (1 / 2 : ℝ) * (n : ℝ) + (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [smul_eq_mul, hmean] at hc
  rw [stationaryDirichletTerm_factor p s hn, stationaryDirichletTerm_factor p s hn1,
    stationaryDirichletTerm_factor p s hn2, stationaryHarmonicWeight_eq_of_balanced_hit hp hn hn1 hL hkL,
    stationaryHarmonicWeight_eq_of_balanced_hit hp hn2 hn1 hR hkR]
  have hweight : 0 ≤ p (n + 1) / ((n + 1 : ℕ) : ℝ) := div_nonneg hpos (by positivity)
  have hc' := mul_le_mul_of_nonneg_left hc hweight
  nlinarith only [hc']

/-- Within a balanced fibre, a smaller source has at least the Dirichlet
weight of a larger source when the exponent is at least one. -/
theorem stationaryDirichletTerm_le_of_balanced_hit_of_le {p : ℕ → ℝ}
    (hp : ∀ u, p u = shortcutSurvival 1 u * p (shortcutStep u))
    {n m t : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hpos : 0 ≤ p m) {s : ℝ} (hs : 1 ≤ s)
    (hhit : shortcutStep^[t] n = shortcutStep^[t] m)
    (hcount : shortcutOddCount t n = shortcutOddCount t m) :
    stationaryDirichletTerm p s m ≤ stationaryDirichletTerm p s n := by
  have hm : 0 < m := hn.trans_le hnm
  rw [stationaryDirichletTerm_factor p s hm, stationaryDirichletTerm_factor p s hn,
    stationaryHarmonicWeight_eq_of_balanced_hit hp hn hm hhit hcount]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast hnm) (by linarith))
    (div_nonneg hpos (by positivity))

/-- A selected residue at the largest label in a balanced triple can be
paid at full weight by the two smaller labels. -/
theorem stationaryDirichletTerm_two_mul_le_of_largest_balanced_triple {p : ℕ → ℝ}
    (hp : ∀ u, p u = shortcutSurvival 1 u * p (shortcutStep u))
    {l m n t : ℕ} (hl : 0 < l) (hm : 0 < m) (hln : l ≤ n) (hmn : m ≤ n)
    (hpos : 0 ≤ p n) {s : ℝ} (hs : 1 ≤ s)
    (hL : shortcutStep^[t] l = shortcutStep^[t] n)
    (hM : shortcutStep^[t] m = shortcutStep^[t] n)
    (hkL : shortcutOddCount t l = shortcutOddCount t n)
    (hkM : shortcutOddCount t m = shortcutOddCount t n) :
    2 * stationaryDirichletTerm p s n ≤ stationaryDirichletTerm p s l + stationaryDirichletTerm p s m := by
  have h₁ := stationaryDirichletTerm_le_of_balanced_hit_of_le hp hl hln hpos hs hL hkL
  have h₂ := stationaryDirichletTerm_le_of_balanced_hit_of_le hp hm hmn hpos hs hM hkM
  linarith only [h₁, h₂]

#print axioms stationaryHarmonicWeight_eq_of_balanced_hit
#print axioms stationaryDirichletTerm_middle_le_of_balanced_triple
#print axioms stationaryDirichletTerm_le_of_balanced_hit_of_le
#print axioms stationaryDirichletTerm_two_mul_le_of_largest_balanced_triple

end CollatzConjecture
