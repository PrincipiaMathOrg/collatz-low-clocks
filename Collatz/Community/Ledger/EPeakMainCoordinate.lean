import Mathlib

/-!
# E_peak, `aE > 0` regime: main coordinate, rem factorization, two-sided ratio and theta bounds

Formalizes note n-add81a4481 (thinking-e).  Parameters, with `j = m + 2` and `s = i + m`
(so `i = s + 2 - j`, `j ≥ 6` is `4 ≤ m`):

  `V = (3/2)^s`, `Uc = (3/2)^(t+2)`, `K = Uc / 2^(s+δ)`, `q = K V`, `G = K 3^m`,
  `x = (2/3)^m (1+G)`, `main = (1+G)/4 · (3/2)^i / Uc`,
  `rem = V (2x - K)(1 + K - x) / (4 (2 Uc - x))` (the closed form of `θ_AE - (3 - 3q/8)`).

Results, for every `i m t δ` with `4 ≤ m` and `0 < G ≤ 1`:
* `q_eq`: `q = G 3^i / 2^s`;  `main_eq_xV`: `main = x V / (4 Uc)`;
  `main_eq_G`: `main = (1+G) 3^s / (4 G 2^(i+s+δ))`.
* `rem_factor`: `rem = main (1 - K/(2x)) (1 + K - x) / (1 - x/(2Uc))`.
* `ratio_bounds`: `3087/5184 ≤ rem/main ≤ 738/665`
  (from `K/(2x) ≤ 1/64`, `x ≤ 32/81`, `K ≤ 1/81`, `x/(2Uc) ≤ 64/729`).
* `rem_lt_main`: `rem < main` (sharp: the factor's scan supremum is `0.99999`), so
  `theta_upper_sharp`: `θ ≤ max (3/2 + main) (3 - 3q/8 + main)`.
* `theta_bounds`: if `θ = max θ_pair (3 - 3q/8 + rem)` and `θ_pair ≤ 3/2 + main`, then
  `3 - 3q/8 + (3087/5184) main ≤ θ ≤ max (3/2 + main) (3 - 3q/8 + (738/665) main)`.
  The pair bound `θ_pair ≤ 3/2 + main` is an explicit hypothesis here.
-/

namespace CollatzConjecture.EPeakMainCoordinate

noncomputable section

variable (i m t δ : ℕ)

def V : ℝ := (3/2:ℝ)^(i+m)
def Uc : ℝ := (3/2:ℝ)^(t+2)
def K : ℝ := Uc t / (2:ℝ)^(i+m+δ)
def q : ℝ := K i m t δ * V i m
def G : ℝ := K i m t δ * (3:ℝ)^m
def x : ℝ := (2/3:ℝ)^m * (1 + G i m t δ)
def main : ℝ := (1 + G i m t δ)/4 * (3/2:ℝ)^i / Uc t
def rem : ℝ :=
  V i m * (2 * x i m t δ - K i m t δ) * (1 + K i m t δ - x i m t δ) /
    (4 * (2 * Uc t - x i m t δ))

theorem Uc_ge : (9/4:ℝ) ≤ Uc t := by
  unfold Uc
  calc (9/4:ℝ) = (3/2)^2 := by norm_num
    _ ≤ (3/2)^(t+2) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem K_pos : 0 < K i m t δ := by
  unfold K; have := Uc_ge t; positivity

theorem G_pos : 0 < G i m t δ := by
  unfold G; have := K_pos i m t δ; positivity

theorem K_eq : K i m t δ = G i m t δ / (3:ℝ)^m := by
  unfold G; field_simp

theorem q_eq : q i m t δ = G i m t δ * (3:ℝ)^i / (2:ℝ)^(i+m) := by
  unfold q G V
  rw [div_pow]
  ring

theorem main_eq_xV :
    main i m t δ = x i m t δ * V i m / (4 * Uc t) := by
  unfold main x V
  have hU : 0 < Uc t := lt_of_lt_of_le (by norm_num) (Uc_ge t)
  simp only [div_pow, pow_add]
  field_simp

theorem main_eq_G :
    main i m t δ = (1 + G i m t δ) * (3:ℝ)^(i+m) /
      (4 * G i m t δ * (2:ℝ)^(i + (i+m) + δ)) := by
  have hG := G_pos i m t δ
  have hU : 0 < Uc t := lt_of_lt_of_le (by norm_num) (Uc_ge t)
  have hGe : G i m t δ = Uc t / (2:ℝ)^(i+m+δ) * (3:ℝ)^m := rfl
  unfold main
  rw [hGe, div_pow, pow_add, pow_add, pow_add, pow_add]
  field_simp
  ring

variable {i m t δ}

theorem two_pow_ge (hm : 4 ≤ m) : (16:ℝ) ≤ (2:ℝ)^m := by
  calc (16:ℝ) = 2^4 := by norm_num
    _ ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm

theorem c_le (hm : 4 ≤ m) : (2/3:ℝ)^m ≤ 16/81 := by
  calc (2/3:ℝ)^m ≤ (2/3)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ = 16/81 := by norm_num

theorem three_pow_ge (hm : 4 ≤ m) : (81:ℝ) ≤ (3:ℝ)^m := by
  calc (81:ℝ) = 3^4 := by norm_num
    _ ≤ 3^m := pow_le_pow_right₀ (by norm_num) hm

theorem x_pos : 0 < x i m t δ := by
  unfold x; have := G_pos i m t δ; positivity

theorem x_le (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) : x i m t δ ≤ 32/81 := by
  unfold x
  have := c_le hm
  have : 0 ≤ (2/3:ℝ)^m := by positivity
  nlinarith

theorem K_le (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) : K i m t δ ≤ 1/81 := by
  rw [K_eq, div_le_iff₀ (by positivity)]
  have := three_pow_ge hm
  nlinarith

theorem u_le (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) :
    K i m t δ / (2 * x i m t δ) ≤ 1/64 := by
  have hG := G_pos i m t δ
  have hx := x_pos (i := i) (m := m) (t := t) (δ := δ)
  rw [div_le_iff₀ (by positivity), K_eq]
  unfold x
  have h2 := two_pow_ge hm
  have h3 : (0:ℝ) < 3^m := by positivity
  rw [div_pow, div_le_iff₀ h3]
  have e : 1/64 * (2 * ((2:ℝ)^m / 3^m * (1 + G i m t δ))) * 3^m =
      (2:ℝ)^m * (1 + G i m t δ) / 32 := by field_simp; ring
  rw [e]
  nlinarith

theorem v_le (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) :
    x i m t δ / (2 * Uc t) ≤ 64/729 := by
  have hU := Uc_ge t
  rw [div_le_iff₀ (by linarith)]
  have := x_le hm hG1
  nlinarith

theorem main_pos : 0 < main i m t δ := by
  unfold main
  have := G_pos i m t δ
  have hU : 0 < Uc t := lt_of_lt_of_le (by norm_num) (Uc_ge t)
  positivity

/-- The rem factorization in the main coordinate. -/
theorem rem_factor (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) :
    rem i m t δ = main i m t δ * (1 - K i m t δ / (2 * x i m t δ)) *
      (1 + K i m t δ - x i m t δ) / (1 - x i m t δ / (2 * Uc t)) := by
  have hx := x_pos (i := i) (m := m) (t := t) (δ := δ)
  have hU := Uc_ge t
  have hxU : x i m t δ < 2 * Uc t := by have := x_le hm hG1; linarith
  have h1 : 2 * Uc t - x i m t δ ≠ 0 := by linarith
  have h2 : 1 - x i m t δ / (2 * Uc t) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq (by linarith)]; linarith
  rw [main_eq_xV]
  unfold rem
  field_simp

/-- Two-sided ratio bound `3087/5184 ≤ rem/main ≤ 738/665`. -/
theorem ratio_bounds (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) :
    (3087/5184:ℝ) ≤ rem i m t δ / main i m t δ ∧
      rem i m t δ / main i m t δ ≤ 738/665 := by
  have hM := main_pos (i := i) (m := m) (t := t) (δ := δ)
  have hu := u_le hm hG1
  have hv := v_le hm hG1
  have hx := x_le hm hG1
  have hK := K_le hm hG1
  have hK0 := K_pos i m t δ
  have hx0 := x_pos (i := i) (m := m) (t := t) (δ := δ)
  have hu0 : 0 ≤ K i m t δ / (2 * x i m t δ) := by positivity
  have hv0 : 0 ≤ x i m t δ / (2 * Uc t) := by
    have := Uc_ge t; positivity
  have key : ∀ M a b c : ℝ, M ≠ 0 → M * a * b / c / M = a * b / c := by
    intro M a b c hM; field_simp
  rw [rem_factor hm hG1, key _ _ _ _ hM.ne']
  set u := K i m t δ / (2 * x i m t δ)
  set v := x i m t δ / (2 * Uc t)
  have hv1 : 0 < 1 - v := by linarith
  constructor
  · rw [le_div_iff₀ hv1]
    have a1 : (63/64:ℝ) ≤ 1 - u := by linarith
    have a2 : (49/81:ℝ) ≤ 1 + K i m t δ - x i m t δ := by linarith
    have a3 : 1 - v ≤ 1 := by linarith
    nlinarith [mul_le_mul a1 a2 (by norm_num) (by linarith)]
  · rw [div_le_iff₀ hv1]
    have a1 : 1 - u ≤ 1 := by linarith
    have a2 : 1 + K i m t δ - x i m t δ ≤ 82/81 := by linarith
    have a3 : (665/729:ℝ) ≤ 1 - v := by linarith
    have hp : 0 ≤ 1 + K i m t δ - x i m t δ := by linarith
    nlinarith [mul_le_mul a1 a2 hp (by norm_num)]

/-- Sharp upper ratio: `rem < main` (the factor is `< 1`; the scan supremum is `0.99999`). -/
theorem rem_lt_main (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) :
    rem i m t δ < main i m t δ := by
  have hM := main_pos (i := i) (m := m) (t := t) (δ := δ)
  have hx := x_le hm hG1
  have hK0 := K_pos i m t δ
  have hx0 := x_pos (i := i) (m := m) (t := t) (δ := δ)
  have hU := Uc_ge t
  have hu := u_le hm hG1
  have hK2 : K i m t δ ≤ x i m t δ / 32 := by
    rw [div_le_iff₀ (by positivity)] at hu; linarith
  have hv2 : x i m t δ / (2 * Uc t) ≤ 2 * x i m t δ / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hu0 : 0 ≤ K i m t δ / (2 * x i m t δ) := by positivity
  have hv1 : 0 < 1 - x i m t δ / (2 * Uc t) := by linarith
  rw [rem_factor hm hG1, div_lt_iff₀ hv1]
  have hp : 0 ≤ 1 + K i m t δ - x i m t δ := by linarith
  have : (1 - K i m t δ / (2 * x i m t δ)) * (1 + K i m t δ - x i m t δ) <
      1 - x i m t δ / (2 * Uc t) := by nlinarith [mul_nonneg hu0 hp]
  calc main i m t δ * (1 - K i m t δ / (2 * x i m t δ)) * (1 + K i m t δ - x i m t δ)
      = main i m t δ * ((1 - K i m t δ / (2 * x i m t δ)) * (1 + K i m t δ - x i m t δ)) := by ring
    _ < main i m t δ * (1 - x i m t δ / (2 * Uc t)) := mul_lt_mul_of_pos_left this hM

/-- Consumer bound: `θ = max θ_pair θ_AE` with `θ_AE = 3 - 3q/8 + rem`, given the pair bound. -/
theorem theta_bounds (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) {θ θpair : ℝ}
    (hθ : θ = max θpair (3 - 3 * q i m t δ / 8 + rem i m t δ))
    (hpair : θpair ≤ 3/2 + main i m t δ) :
    3 - 3 * q i m t δ / 8 + 3087/5184 * main i m t δ ≤ θ ∧
      θ ≤ max (3/2 + main i m t δ) (3 - 3 * q i m t δ / 8 + 738/665 * main i m t δ) := by
  have hM := main_pos (i := i) (m := m) (t := t) (δ := δ)
  obtain ⟨lo, hi⟩ := ratio_bounds hm hG1
  have lo' : 3087/5184 * main i m t δ ≤ rem i m t δ := by
    rw [le_div_iff₀ hM] at lo; linarith
  have hi' : rem i m t δ ≤ 738/665 * main i m t δ := by
    rw [div_le_iff₀ hM] at hi; linarith
  subst hθ
  constructor
  · exact le_trans (by linarith) (le_max_right _ _)
  · exact max_le (le_trans hpair (le_max_left _ _)) (le_trans (by linarith) (le_max_right _ _))

/-- Sharpened consumer bound: `θ ≤ max (3/2 + main) (3 - 3q/8 + main)` (unit coefficient). -/
theorem theta_upper_sharp (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) {θ θpair : ℝ}
    (hθ : θ = max θpair (3 - 3 * q i m t δ / 8 + rem i m t δ))
    (hpair : θpair ≤ 3/2 + main i m t δ) :
    θ ≤ max (3/2 + main i m t δ) (3 - 3 * q i m t δ / 8 + main i m t δ) := by
  have := rem_lt_main hm hG1
  subst hθ
  exact max_le (le_trans hpair (le_max_left _ _)) (le_trans (by linarith) (le_max_right _ _))

end

end CollatzConjecture.EPeakMainCoordinate

#print axioms CollatzConjecture.EPeakMainCoordinate.ratio_bounds
#print axioms CollatzConjecture.EPeakMainCoordinate.theta_bounds
#print axioms CollatzConjecture.EPeakMainCoordinate.main_eq_G
#print axioms CollatzConjecture.EPeakMainCoordinate.theta_upper_sharp
