import Mathlib

/- Alternating pair-map gamma package + phi Jensen floor
(lean-6d381a0e9541, source n-e824031f10). Abstract only, no census
constants. AUDIT GUARD: part (a) as delegated omitted a domain for
gamma; phi(g) = a*g/(1-(1-a)*g) has a pole at g = 1/(1-a) and the
pair-Jensen floor is FALSE without a guard (a = 1/2, x = 10, y = -9:
pair average 1/2, phi-average negative < phi(1/2)). All phi results
below carry the explicit invariant-class range 0 <= g <= 1, on which
1-(1-a)*g >= a > 0. Part (c) carries B >= 0 and gamma0 > 0.
Nothing here proves a uniform gamma for any actual class; that
remains the census/paper input. -/

namespace PairMapGamma

/-- The tau/cond link function phi(g) = a*g/(1-(1-a)*g). -/
noncomputable def phi (a g : ℝ) : ℝ := a * g / (1 - (1 - a) * g)

theorem denom_pos {a g : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg : g ≤ 1) :
    0 < 1 - (1 - a) * g := by
  nlinarith [mul_le_mul_of_nonneg_left hg (by linarith : (0:ℝ) ≤ 1 - a)]

/-- phi is monotone on (-∞, 1] for a in (0,1): the difference factors. -/
theorem phi_mono {a x y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (hxy : x ≤ y) :
    phi a x ≤ phi a y := by
  have hdx := denom_pos ha0 ha1 hx
  have hdy := denom_pos ha0 ha1 hy
  have hdiff : phi a y - phi a x
      = a * (y - x) / ((1 - (1 - a) * x) * (1 - (1 - a) * y)) := by
    unfold phi
    rw [div_sub_div _ _ (ne_of_gt hdy) (ne_of_gt hdx),
      div_eq_div_iff (mul_ne_zero (ne_of_gt hdy) (ne_of_gt hdx))
        (mul_ne_zero (ne_of_gt hdx) (ne_of_gt hdy))]
    ring
  have hnn : 0 ≤ phi a y - phi a x := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg ha0.le (sub_nonneg.mpr hxy))
      (mul_pos hdx hdy).le
  linarith

/-- Pair Jensen: (phi x + phi y)/2 >= phi((x+y)/2) on [0,1], exact
identity with the squared gap. -/
theorem phi_pair_jensen {a x y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : x ≤ 1) (hy : y ≤ 1) :
    phi a ((x + y) / 2) ≤ (phi a x + phi a y) / 2 := by
  have hdx := denom_pos ha0 ha1 hx
  have hdy := denom_pos ha0 ha1 hy
  have hm : (x + y) / 2 ≤ 1 := by linarith
  have hdm := denom_pos ha0 ha1 hm
  have hdiff : (phi a x + phi a y) / 2 - phi a ((x + y) / 2)
      = a * (1 - a) * (x - y) ^ 2
        / (4 * (1 - (1 - a) * x) * (1 - (1 - a) * y)
            * (1 - (1 - a) * ((x + y) / 2))) := by
    unfold phi
    have e1 : (a * x / (1 - (1 - a) * x) + a * y / (1 - (1 - a) * y)) / 2
        = (a * x * (1 - (1 - a) * y) + a * y * (1 - (1 - a) * x))
          / (2 * ((1 - (1 - a) * x) * (1 - (1 - a) * y))) := by
      rw [div_add_div _ _ (ne_of_gt hdx) (ne_of_gt hdy), div_div,
        div_eq_div_iff
          (mul_ne_zero (mul_ne_zero (ne_of_gt hdx) (ne_of_gt hdy)) (by norm_num))
          (mul_ne_zero (by norm_num)
            (mul_ne_zero (ne_of_gt hdx) (ne_of_gt hdy)))]
      ring
    rw [e1,
      div_sub_div _ _
        (mul_ne_zero (by norm_num)
          (mul_ne_zero (ne_of_gt hdx) (ne_of_gt hdy)))
        (ne_of_gt hdm),
      div_eq_div_iff
        (mul_ne_zero
          (mul_ne_zero (by norm_num)
            (mul_ne_zero (ne_of_gt hdx) (ne_of_gt hdy)))
          (ne_of_gt hdm))
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (ne_of_gt hdx))
            (ne_of_gt hdy))
          (ne_of_gt hdm))]
    ring
  have hnn : 0 ≤ (phi a x + phi a y) / 2 - phi a ((x + y) / 2) := by
    rw [hdiff]
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg ha0.le (by linarith)) (sq_nonneg _)
    · exact (mul_pos (mul_pos (mul_pos (by norm_num) hdx) hdy) hdm).le
  linarith

/-- One pair: pair average >= gamma0 (both in range) forces the phi
pair average >= phi(gamma0). -/
theorem phi_pair_ge {a x y gamma0 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (hg0 : gamma0 ≤ 1)
    (hpair : gamma0 ≤ (x + y) / 2) :
    phi a gamma0 ≤ (phi a x + phi a y) / 2 :=
  le_trans (phi_mono ha0 ha1 hg0 (by linarith) hpair)
    (phi_pair_jensen ha0 ha1 hx hy)

/-- Cesaro form over K pairs: if every pair average of the terminal
gamma sequence is >= gamma0 (all values <= 1), the even-length
Cesaro average of phi(gamma) is >= phi(gamma0). -/
theorem phi_cesaro_pairs_ge {a gamma0 : ℝ} (g : ℕ → ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : gamma0 ≤ 1)
    (hgle : ∀ n, g n ≤ 1)
    (hpair : ∀ k, gamma0 ≤ (g (2 * k) + g (2 * k + 1)) / 2)
    {K : ℕ} (hK : 0 < K) :
    phi a gamma0
      ≤ (∑ k ∈ Finset.range K, (phi a (g (2 * k)) + phi a (g (2 * k + 1))))
        / (2 * K) := by
  have hterm : ∀ k ∈ Finset.range K,
      2 * phi a gamma0 ≤ phi a (g (2 * k)) + phi a (g (2 * k + 1)) := by
    intro k _
    have h := phi_pair_ge ha0 ha1 (hgle (2 * k)) (hgle (2 * k + 1)) hg0
      (hpair k)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * K)]
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  nlinarith [hsum, hK']

/-- Sequence packaging: terminal = init + uplift, next init loses at
most delta from terminal, so terminal steps by at least
uplift - delta; in particular uplift >= delta gives a nondecreasing
terminal step. -/
theorem term_step_ge {init uplift : ℕ → ℝ} {delta : ℝ} (n : ℕ)
    (hcorr : init n + uplift n - delta ≤ init (n + 1)) :
    init n + uplift n + (uplift (n + 1) - delta)
      ≤ init (n + 1) + uplift (n + 1) := by
  linarith

theorem term_mono_of_uplift_ge {init uplift : ℕ → ℝ} {delta : ℝ} (n : ℕ)
    (hcorr : init n + uplift n - delta ≤ init (n + 1))
    (hup : delta ≤ uplift (n + 1)) :
    init n + uplift n ≤ init (n + 1) + uplift (n + 1) := by
  linarith

/-- One-dimensional obstruction: the two abstract points force any
f taking those uplift values to have slope at least 4.219 (hence
>= 4) between them; no 1-Lipschitz (or < 4.219-Lipschitz) function
of init alone explains both. Exact rational check. -/
theorem obstruction_slope (f : ℝ → ℝ)
    (h1 : f (574760 / 1000000) = -12273 / 1000000)
    (h2 : f (555013 / 1000000) = 71047 / 1000000) :
    (4219 / 1000) * |(574760 / 1000000 : ℝ) - 555013 / 1000000|
      ≤ |f (574760 / 1000000) - f (555013 / 1000000)| := by
  rw [h1, h2]
  norm_num [abs_of_pos, abs_of_neg]

theorem obstruction_slope_four (f : ℝ → ℝ)
    (h1 : f (574760 / 1000000) = -12273 / 1000000)
    (h2 : f (555013 / 1000000) = 71047 / 1000000) :
    4 * |(574760 / 1000000 : ℝ) - 555013 / 1000000|
      ≤ |f (574760 / 1000000) - f (555013 / 1000000)| := by
  have h := obstruction_slope f h1 h2
  have hnn : (0:ℝ) ≤ |(574760 / 1000000 : ℝ) - 555013 / 1000000| :=
    abs_nonneg _
  nlinarith [h, hnn]

/-- B/G ceiling equivalence: for G > 0, B >= 0, gamma0 > 0,
gamma = G/(G+B) >= gamma0 iff B/G <= (1-gamma0)/gamma0. -/
theorem gamma_ge_iff {G B gamma0 : ℝ} (hG : 0 < G) (hB : 0 ≤ B)
    (hg0 : 0 < gamma0) :
    gamma0 ≤ G / (G + B) ↔ B / G ≤ (1 - gamma0) / gamma0 := by
  have hGB : (0:ℝ) < G + B := by linarith
  constructor
  · intro h
    rw [le_div_iff₀ hGB] at h
    rw [div_le_iff₀ hG]
    rw [div_mul_eq_mul_div, le_div_iff₀ hg0]
    nlinarith [h]
  · intro h
    rw [div_le_iff₀ hG] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hg0] at h
    rw [le_div_iff₀ hGB]
    nlinarith [h]

end PairMapGamma
