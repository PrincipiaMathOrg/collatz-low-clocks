import Mathlib
import Collatz.Community.Ledger.KappaSplitParseval

/-! Rigorous tabulated bounds for `‖dirichlet 2187 1820 ξ‖ ^ 2`,
ξ ∈ {1,2,3,4,5,6,8,9,10}, matching note n-16ad0f186e.
Closed form via geometric sum, then `Real.sin_bound` /
`Real.sin_gt_sub_cube` with π bounds `Real.pi_gt_d6`/`Real.pi_lt_d6`;
angles above 1 are handled through cos of the complementary angle
and the half-angle identity. -/
namespace CollatzConjecture.Dirichlet1820Bounds

open Finset Complex
open CollatzConjecture.KappaSplitParseval (dirichlet)

theorem normSq_exp_sub_one (a : ℝ) :
    ‖Complex.exp (a * Complex.I) - 1‖ ^ 2 = 4 * (Real.sin (a / 2)) ^ 2 := by
  have hcos : Real.cos a = 1 - 2 * (Real.sin (a / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul (a / 2)
    have h2 := Real.cos_sq_add_sin_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at h1
    linarith
  have h : ‖Complex.exp (a * Complex.I) - 1‖ ^ 2
      = Complex.normSq (Complex.exp (a * Complex.I) - 1) :=
    (Complex.normSq_eq_norm_sq _).symm
  rw [h]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  have hexp : Complex.exp (a * Complex.I)
      = Real.cos a + Real.sin a * Complex.I := by
    rw [Complex.exp_mul_I]
    simp
  rw [hexp]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have h3 := Real.cos_sq_add_sin_sq a
  nlinarith [hcos, h3]

theorem dirichlet_normSq {Q W ξ : ℕ} (hQ : 0 < Q)
    (hsin : Real.sin (Real.pi * ξ / Q) ≠ 0) :
    ‖dirichlet Q W ξ‖ ^ 2
      = (Real.sin (Real.pi * W * ξ / Q) / Real.sin (Real.pi * ξ / Q)) ^ 2 := by
  set θ : ℝ := 2 * Real.pi * ξ / Q with hθ
  set z : ℂ := Complex.exp (θ * Complex.I) with hz
  have hterm : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (n * ξ : ℕ) / Q) = z ^ n := by
    intro n
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    rw [hθ]
    push_cast
    ring
  have hz1 : z ≠ 1 := by
    intro hzeq
    apply hsin
    have hnorm : ‖z - 1‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
      rw [hz]; exact normSq_exp_sub_one θ
    rw [hzeq] at hnorm
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hnorm
    have hsq0 : (Real.sin (θ / 2)) ^ 2 = 0 := by linarith [hnorm]
    have : Real.sin (θ / 2) = 0 :=
      pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq0
    have hθ2 : θ / 2 = Real.pi * ξ / Q := by rw [hθ]; ring
    rw [hθ2] at this
    exact this
  have hsum : dirichlet Q W ξ = (z ^ W - 1) / (z - 1) := by
    unfold dirichlet
    rw [Finset.sum_congr rfl (fun n _ => hterm n)]
    exact geom_sum_eq hz1 W
  have hzW : z ^ W = Complex.exp (((W : ℝ) * θ) * Complex.I) := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnormW : ‖Complex.exp ((↑(W : ℝ) * ↑θ) * Complex.I) - 1‖ ^ 2
      = 4 * Real.sin ((W : ℝ) * θ / 2) ^ 2 := by
    simpa using normSq_exp_sub_one ((W : ℝ) * θ)
  rw [hsum, norm_div, div_pow, hzW, hnormW, hz, normSq_exp_sub_one θ]
  have h1 : (W : ℝ) * θ / 2 = Real.pi * W * ξ / Q := by
    rw [hθ]; ring
  have h2 : θ / 2 = Real.pi * ξ / Q := by
    rw [hθ]; ring
  rw [h1, h2]
  field_simp

/-- Polynomial sin bounds on `[0,1]` from Mathlib's `sin_bound`. -/
theorem sin_bounds_of_mem {a l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1)
    (h1 : l ≤ a) (h2 : a ≤ u) :
    l - l ^ 3 / 6 ≤ Real.sin a ∧ Real.sin a ≤ u - u ^ 3 / 6 + u ^ 5 / 100 := by
  have ha0 : 0 ≤ a := le_trans hl h1
  have ha1 : a ≤ 1 := le_trans h2 hu
  have hpoly : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      x - x ^ 3 / 6 ≤ y - y ^ 3 / 6 := by
    intro x y hx hxy hy
    have hfact : (y - y ^ 3 / 6) - (x - x ^ 3 / 6)
        = (y - x) * (1 - (y ^ 2 + y * x + x ^ 2) / 6) := by ring
    have hsq : y ^ 2 + y * x + x ^ 2 ≤ 3 := by nlinarith [hx, hxy, hy]
    have : 0 ≤ (y - y ^ 3 / 6) - (x - x ^ 3 / 6) := by
      rw [hfact]
      apply mul_nonneg (by linarith)
      linarith
    linarith
  constructor
  · rcases eq_or_lt_of_le ha0 with rfl | hpos
    · have hl0 : l = 0 := le_antisymm h1 hl
      subst hl0; simp
    · have hgt := Real.sin_gt_sub_cube hpos
      have := hpoly l a hl h1 ha1
      linarith
  · have hbound := Real.sin_bound (x := a) (by rw [abs_of_nonneg ha0]; exact ha1)
    have hle : Real.sin a ≤ a - a ^ 3 / 6 + a ^ 5 / 100 := by
      have := abs_le.mp hbound
      have hpow : |(a : ℝ)| ^ 5 = a ^ 5 := by rw [abs_of_nonneg ha0]
      rw [hpow] at this
      linarith [this.2]
    have hpoly2 := hpoly a u ha0 h2 hu
    have hpow2 : a ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ ha0 h2 5
    linarith

/-- `sin a = cos b` bounds via half-angle, `|b| / 2 ∈ [l, u] ⊆ [0,1]`. -/
theorem sin_bounds_cos {a b l u : ℝ} (ha : Real.sin a = Real.cos b)
    (hl : 0 ≤ l) (hu : u ≤ 1) (h1 : l ≤ |b| / 2) (h2 : |b| / 2 ≤ u) :
    1 - 2 * (u - u ^ 3 / 6 + u ^ 5 / 100) ^ 2 ≤ Real.sin a
      ∧ Real.sin a ≤ 1 - 2 * (l - l ^ 3 / 6) ^ 2 := by
  have hcos : Real.cos b = 1 - 2 * (Real.sin (b / 2)) ^ 2 := by
    have h1' := Real.cos_two_mul (b / 2)
    have h2' := Real.cos_sq_add_sin_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at h1'
    linarith
  have hsq : (Real.sin (b / 2)) ^ 2 = (Real.sin (|b| / 2)) ^ 2 := by
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb]
    · rw [abs_of_neg (lt_of_not_ge hb)]
      have : Real.sin (-b / 2) = -Real.sin (b / 2) := by
        rw [show -b / 2 = -(b / 2) by ring, Real.sin_neg]
      rw [this]; ring
  obtain ⟨hslo, hshi⟩ := sin_bounds_of_mem hl hu h1 h2
  have hl1 : l ≤ 1 := le_trans h1 (le_trans h2 hu)
  have hs0 : 0 ≤ l - l ^ 3 / 6 := by
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hl1), sq_nonneg l, hl, hl1]
  constructor <;> rw [ha, hcos, hsq] <;> nlinarith [hslo, hshi, hs0]

theorem sin_sq_add_nat_mul_pi (k : ℕ) (y : ℝ) :
    (Real.sin (y + k * Real.pi)) ^ 2 = (Real.sin y) ^ 2 := by
  rw [Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, show k * 2 = 2 * k by ring, pow_mul]; simp
  simp [mul_pow, h1]

theorem sin_sq_nat_mul_pi_sub (k : ℕ) (y : ℝ) :
    (Real.sin (k * Real.pi - y)) ^ 2 = (Real.sin y) ^ 2 := by
  rw [Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, show k * 2 = 2 * k by ring, pow_mul]; simp
  simp [mul_pow, h1]

theorem ratio_sq_bounds {n d nlo nhi dlo dhi lo hi : ℝ}
    (hn : nlo ≤ n ∧ n ≤ nhi) (hd : dlo ≤ d ∧ d ≤ dhi)
    (hdlo : 0 < dlo) (hnlo : 0 ≤ nlo)
    (hlo : lo ≤ (nlo / dhi) ^ 2) (hhi : (nhi / dlo) ^ 2 ≤ hi) :
    lo ≤ (n / d) ^ 2 ∧ (n / d) ^ 2 ≤ hi := by
  have hdpos : 0 < d := lt_of_lt_of_le hdlo hd.1
  have hdhipos : 0 < dhi := lt_of_lt_of_le hdpos hd.2
  have hnpos : 0 ≤ n := le_trans hnlo hn.1
  constructor
  · apply le_trans hlo
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hdhipos hdpos]
    nlinarith [hn.1, hd.2, hnlo, hdlo]
  · apply le_trans _ hhi
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hdpos hdlo]
    nlinarith [hn.2, hd.1, hnpos, hdlo]


theorem bounds_xi1 :
    (122498 : ℝ) ≤ ‖dirichlet 2187 1820 1‖ ^ 2
      ∧ ‖dirichlet 2187 1820 1‖ ^ 2 ≤ 122701 := by
  have hsin_ne : Real.sin (Real.pi * 1 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 1 / 2187 := by positivity
    have hlt : Real.pi * 1 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 1 / 2187)) ^ 2
      = (Real.sin (Real.pi * 367 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 1 / 2187 = 1 * Real.pi - Real.pi * 367 / 2187 := by ring
    rw [heq]
    exact sin_sq_nat_mul_pi_sub 1 (Real.pi * 367 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hangle : (0.527189 : ℝ) ≤ Real.pi * 367 / 2187
      ∧ Real.pi * 367 / 2187 ≤ 0.527191 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hangle.1 hangle.2
  have hnum : (0.502768 : ℝ) ≤ Real.sin (Real.pi * 367 / 2187)
      ∧ Real.sin (Real.pi * 367 / 2187) ≤ 0.503178 := by
    constructor
    · have h : (0.502768 : ℝ) ≤ 0.527189 - 0.527189 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.527191 - 0.527191 ^ 3 / 6 + 0.527191 ^ 5 / 100
          ≤ (0.503178 : ℝ) := by norm_num
      linarith
  have hdangle : (0.00143648 : ℝ) ≤ Real.pi * 1 / 2187
      ∧ Real.pi * 1 / 2187 ≤ 0.00143649 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.001436479 : ℝ) ≤ Real.sin (Real.pi * 1 / 2187)
      ∧ Real.sin (Real.pi * 1 / 2187) ≤ 0.00143649 := by
    constructor
    · have h : (0.001436479 : ℝ) ≤ 0.00143648 - 0.00143648 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.00143649 - 0.00143649 ^ 3 / 6 + 0.00143649 ^ 5 / 100
          ≤ (0.00143649 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem bounds_xi2 :
    (91614 : ℝ) ≤ ‖dirichlet 2187 1820 2‖ ^ 2
      ∧ ‖dirichlet 2187 1820 2‖ ^ 2 ≤ 91620 := by
  have hsin_ne : Real.sin (Real.pi * 2 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 2 / 2187 := by positivity
    have hlt : Real.pi * 2 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 2 / 2187)) ^ 2
      = (Real.sin (Real.pi * 734 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 2 / 2187 = 2 * Real.pi - Real.pi * 734 / 2187 := by ring
    rw [heq]
    exact sin_sq_nat_mul_pi_sub 2 (Real.pi * 734 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hbpos : 0 < Real.pi / 2 - Real.pi * 734 / 2187 := by
    nlinarith [Real.pi_pos]
  have hb : |Real.pi / 2 - Real.pi * 734 / 2187| / 2
      = Real.pi * 719 / 8748 := by
    rw [abs_of_pos hbpos]; ring
  have hangle : (0.258208 : ℝ) ≤ |Real.pi / 2 - Real.pi * 734 / 2187| / 2
      ∧ |Real.pi / 2 - Real.pi * 734 / 2187| / 2 ≤ 0.258209 := by
    rw [hb]
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_cos
    (Real.cos_pi_div_two_sub (Real.pi * 734 / 2187)).symm
    (by norm_num) (by norm_num) hangle.1 hangle.2
  have hnum : (0.869591 : ℝ) ≤ Real.sin (Real.pi * 734 / 2187)
      ∧ Real.sin (Real.pi * 734 / 2187) ≤ 0.869605 := by
    constructor
    · have h : (0.869591 : ℝ)
          ≤ 1 - 2 * (0.258209 - 0.258209 ^ 3 / 6 + 0.258209 ^ 5 / 100) ^ 2 := by
        norm_num
      linarith
    · have h : 1 - 2 * (0.258208 - 0.258208 ^ 3 / 6) ^ 2
          ≤ (0.869605 : ℝ) := by norm_num
      linarith
  have hdangle : (0.00287296 : ℝ) ≤ Real.pi * 2 / 2187
      ∧ Real.pi * 2 / 2187 ≤ 0.00287298 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.002872956 : ℝ) ≤ Real.sin (Real.pi * 2 / 2187)
      ∧ Real.sin (Real.pi * 2 / 2187) ≤ 0.002872977 := by
    constructor
    · have h : (0.002872956 : ℝ) ≤ 0.00287296 - 0.00287296 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.00287298 - 0.00287298 ^ 3 / 6 + 0.00287298 ^ 5 / 100
          ≤ (0.002872977 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem bounds_xi3 :
    (53840 : ℝ) ≤ ‖dirichlet 2187 1820 3‖ ^ 2
      ∧ ‖dirichlet 2187 1820 3‖ ^ 2 ≤ 53841 := by
  have hsin_ne : Real.sin (Real.pi * 3 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 3 / 2187 := by positivity
    have hlt : Real.pi * 3 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 3 / 2187)) ^ 2
      = (Real.sin (Real.pi * 1086 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 3 / 2187 = Real.pi * 1086 / 2187 + 2 * Real.pi := by ring
    rw [heq]
    exact sin_sq_add_nat_mul_pi 2 (Real.pi * 1086 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hbpos : 0 < Real.pi / 2 - Real.pi * 1086 / 2187 := by
    nlinarith [Real.pi_pos]
  have hb : |Real.pi / 2 - Real.pi * 1086 / 2187| / 2
      = Real.pi * 15 / 8748 := by
    rw [abs_of_pos hbpos]; ring
  have hangle : (0.005386 : ℝ) ≤ |Real.pi / 2 - Real.pi * 1086 / 2187| / 2
      ∧ |Real.pi / 2 - Real.pi * 1086 / 2187| / 2 ≤ 0.005387 := by
    rw [hb]
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_cos
    (Real.cos_pi_div_two_sub (Real.pi * 1086 / 2187)).symm
    (by norm_num) (by norm_num) hangle.1 hangle.2
  have hnum : (0.999941 : ℝ) ≤ Real.sin (Real.pi * 1086 / 2187)
      ∧ Real.sin (Real.pi * 1086 / 2187) ≤ 0.999942 := by
    constructor
    · have h : (0.999941 : ℝ)
          ≤ 1 - 2 * (0.005387 - 0.005387 ^ 3 / 6 + 0.005387 ^ 5 / 100) ^ 2 := by
        norm_num
      linarith
    · have h : 1 - 2 * (0.005386 - 0.005386 ^ 3 / 6) ^ 2
          ≤ (0.999942 : ℝ) := by norm_num
      linarith
  have hdangle : (0.00430945 : ℝ) ≤ Real.pi * 3 / 2187
      ∧ Real.pi * 3 / 2187 ≤ 0.00430946 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.004309436 : ℝ) ≤ Real.sin (Real.pi * 3 / 2187)
      ∧ Real.sin (Real.pi * 3 / 2187) ≤ 0.004309447 := by
    constructor
    · have h : (0.004309436 : ℝ) ≤ 0.00430945 - 0.00430945 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.00430946 - 0.00430946 ^ 3 / 6 + 0.00430946 ^ 5 / 100
          ≤ (0.004309447 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem bounds_xi4 :
    (22336 : ℝ) ≤ ‖dirichlet 2187 1820 4‖ ^ 2
      ∧ ‖dirichlet 2187 1820 4‖ ^ 2 ≤ 22338 := by
  have hsin_ne : Real.sin (Real.pi * 4 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 4 / 2187 := by positivity
    have hlt : Real.pi * 4 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 4 / 2187)) ^ 2
      = (Real.sin (Real.pi * 719 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 4 / 2187 = Real.pi * 719 / 2187 + 3 * Real.pi := by ring
    rw [heq]
    exact sin_sq_add_nat_mul_pi 3 (Real.pi * 719 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hbpos : 0 < Real.pi / 2 - Real.pi * 719 / 2187 := by
    nlinarith [Real.pi_pos]
  have hb : |Real.pi / 2 - Real.pi * 719 / 2187| / 2
      = Real.pi * 749 / 8748 := by
    rw [abs_of_pos hbpos]; ring
  have hangle : (0.268981 : ℝ) ≤ |Real.pi / 2 - Real.pi * 719 / 2187| / 2
      ∧ |Real.pi / 2 - Real.pi * 719 / 2187| / 2 ≤ 0.268982 := by
    rw [hb]
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_cos
    (Real.cos_pi_div_two_sub (Real.pi * 719 / 2187)).symm
    (by norm_num) (by norm_num) hangle.1 hangle.2
  have hnum : (0.858751 : ℝ) ≤ Real.sin (Real.pi * 719 / 2187)
      ∧ Real.sin (Real.pi * 719 / 2187) ≤ 0.858768 := by
    constructor
    · have h : (0.858751 : ℝ)
          ≤ 1 - 2 * (0.268982 - 0.268982 ^ 3 / 6 + 0.268982 ^ 5 / 100) ^ 2 := by
        norm_num
      linarith
    · have h : 1 - 2 * (0.268981 - 0.268981 ^ 3 / 6) ^ 2
          ≤ (0.858768 : ℝ) := by norm_num
      linarith
  have hdangle : (0.00574593 : ℝ) ≤ Real.pi * 4 / 2187
      ∧ Real.pi * 4 / 2187 ≤ 0.00574595 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.005745898 : ℝ) ≤ Real.sin (Real.pi * 4 / 2187)
      ∧ Real.sin (Real.pi * 4 / 2187) ≤ 0.005745919 := by
    constructor
    · have h : (0.005745898 : ℝ) ≤ 0.00574593 - 0.00574593 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.00574595 - 0.00574595 ^ 3 / 6 + 0.00574595 ^ 5 / 100
          ≤ (0.005745919 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem bounds_xi5 :
    (4542 : ℝ) ≤ ‖dirichlet 2187 1820 5‖ ^ 2
      ∧ ‖dirichlet 2187 1820 5‖ ^ 2 ≤ 4550 := by
  have hsin_ne : Real.sin (Real.pi * 5 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 5 / 2187 := by positivity
    have hlt : Real.pi * 5 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 5 / 2187)) ^ 2
      = (Real.sin (Real.pi * 352 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 5 / 2187 = Real.pi * 352 / 2187 + 4 * Real.pi := by ring
    rw [heq]
    exact sin_sq_add_nat_mul_pi 4 (Real.pi * 352 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hangle : (0.505642 : ℝ) ≤ Real.pi * 352 / 2187
      ∧ Real.pi * 352 / 2187 ≤ 0.505643 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hangle.1 hangle.2
  have hnum : (0.484095 : ℝ) ≤ Real.sin (Real.pi * 352 / 2187)
      ∧ Real.sin (Real.pi * 352 / 2187) ≤ 0.484427 := by
    constructor
    · have h : (0.484095 : ℝ) ≤ 0.505642 - 0.505642 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.505643 - 0.505643 ^ 3 / 6 + 0.505643 ^ 5 / 100
          ≤ (0.484427 : ℝ) := by norm_num
      linarith
  have hdangle : (0.00718242 : ℝ) ≤ Real.pi * 5 / 2187
      ∧ Real.pi * 5 / 2187 ≤ 0.00718243 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.007182358 : ℝ) ≤ Real.sin (Real.pi * 5 / 2187)
      ∧ Real.sin (Real.pi * 5 / 2187) ≤ 0.007182369 := by
    constructor
    · have h : (0.007182358 : ℝ) ≤ 0.00718242 - 0.00718242 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.00718243 - 0.00718243 ^ 3 / 6 + 0.00718243 ^ 5 / 100
          ≤ (0.007182369 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem bounds_xi6 :
    (6.24 : ℝ) ≤ ‖dirichlet 2187 1820 6‖ ^ 2
      ∧ ‖dirichlet 2187 1820 6‖ ^ 2 ≤ 6.26 := by
  have hsin_ne : Real.sin (Real.pi * 6 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 6 / 2187 := by positivity
    have hlt : Real.pi * 6 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 6 / 2187)) ^ 2
      = (Real.sin (Real.pi * 15 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 6 / 2187 = 5 * Real.pi - Real.pi * 15 / 2187 := by ring
    rw [heq]
    exact sin_sq_nat_mul_pi_sub 5 (Real.pi * 15 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hangle : (0.021547 : ℝ) ≤ Real.pi * 15 / 2187
      ∧ Real.pi * 15 / 2187 ≤ 0.021548 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hangle.1 hangle.2
  have hnum : (0.021545 : ℝ) ≤ Real.sin (Real.pi * 15 / 2187)
      ∧ Real.sin (Real.pi * 15 / 2187) ≤ 0.021547 := by
    constructor
    · have h : (0.021545 : ℝ) ≤ 0.021547 - 0.021547 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.021548 - 0.021548 ^ 3 / 6 + 0.021548 ^ 5 / 100
          ≤ (0.021547 : ℝ) := by norm_num
      linarith
  have hdangle : (0.0086189 : ℝ) ≤ Real.pi * 6 / 2187
      ∧ Real.pi * 6 / 2187 ≤ 0.00861892 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.008618793 : ℝ) ≤ Real.sin (Real.pi * 6 / 2187)
      ∧ Real.sin (Real.pi * 6 / 2187) ≤ 0.008618814 := by
    constructor
    · have h : (0.008618793 : ℝ) ≤ 0.0086189 - 0.0086189 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.00861892 - 0.00861892 ^ 3 / 6 + 0.00861892 ^ 5 / 100
          ≤ (0.008618814 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem bounds_xi8 :
    (5864 : ℝ) ≤ ‖dirichlet 2187 1820 8‖ ^ 2
      ∧ ‖dirichlet 2187 1820 8‖ ^ 2 ≤ 5865 := by
  have hsin_ne : Real.sin (Real.pi * 8 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 8 / 2187 := by positivity
    have hlt : Real.pi * 8 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 8 / 2187)) ^ 2
      = (Real.sin (Real.pi * 749 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 8 / 2187 = 7 * Real.pi - Real.pi * 749 / 2187 := by ring
    rw [heq]
    exact sin_sq_nat_mul_pi_sub 7 (Real.pi * 749 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hbpos : 0 < Real.pi / 2 - Real.pi * 749 / 2187 := by
    nlinarith [Real.pi_pos]
  have hb : |Real.pi / 2 - Real.pi * 749 / 2187| / 2
      = Real.pi * 689 / 8748 := by
    rw [abs_of_pos hbpos]; ring
  have hangle : (0.247434 : ℝ) ≤ |Real.pi / 2 - Real.pi * 749 / 2187| / 2
      ∧ |Real.pi / 2 - Real.pi * 749 / 2187| / 2 ≤ 0.247435 := by
    rw [hb]
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_cos
    (Real.cos_pi_div_two_sub (Real.pi * 749 / 2187)).symm
    (by norm_num) (by norm_num) hangle.1 hangle.2
  have hnum : (0.880028 : ℝ) ≤ Real.sin (Real.pi * 749 / 2187)
      ∧ Real.sin (Real.pi * 749 / 2187) ≤ 0.880039 := by
    constructor
    · have h : (0.880028 : ℝ)
          ≤ 1 - 2 * (0.247435 - 0.247435 ^ 3 / 6 + 0.247435 ^ 5 / 100) ^ 2 := by
        norm_num
      linarith
    · have h : 1 - 2 * (0.247434 - 0.247434 ^ 3 / 6) ^ 2
          ≤ (0.880039 : ℝ) := by norm_num
      linarith
  have hdangle : (0.01149187 : ℝ) ≤ Real.pi * 8 / 2187
      ∧ Real.pi * 8 / 2187 ≤ 0.01149189 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.011491617 : ℝ) ≤ Real.sin (Real.pi * 8 / 2187)
      ∧ Real.sin (Real.pi * 8 / 2187) ≤ 0.011491638 := by
    constructor
    · have h : (0.011491617 : ℝ) ≤ 0.01149187 - 0.01149187 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.01149189 - 0.01149189 ^ 3 / 6 + 0.01149189 ^ 5 / 100
          ≤ (0.011491638 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem bounds_xi9 :
    (5976 : ℝ) ≤ ‖dirichlet 2187 1820 9‖ ^ 2
      ∧ ‖dirichlet 2187 1820 9‖ ^ 2 ≤ 5978 := by
  have hsin_ne : Real.sin (Real.pi * 9 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 9 / 2187 := by positivity
    have hlt : Real.pi * 9 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 9 / 2187)) ^ 2
      = (Real.sin (Real.pi * 1071 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 9 / 2187 = Real.pi * 1071 / 2187 + 7 * Real.pi := by ring
    rw [heq]
    exact sin_sq_add_nat_mul_pi 7 (Real.pi * 1071 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hbpos : 0 < Real.pi / 2 - Real.pi * 1071 / 2187 := by
    nlinarith [Real.pi_pos]
  have hb : |Real.pi / 2 - Real.pi * 1071 / 2187| / 2
      = Real.pi * 45 / 8748 := by
    rw [abs_of_pos hbpos]; ring
  have hangle : (0.01616 : ℝ) ≤ |Real.pi / 2 - Real.pi * 1071 / 2187| / 2
      ∧ |Real.pi / 2 - Real.pi * 1071 / 2187| / 2 ≤ 0.016161 := by
    rw [hb]
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_cos
    (Real.cos_pi_div_two_sub (Real.pi * 1071 / 2187)).symm
    (by norm_num) (by norm_num) hangle.1 hangle.2
  have hnum : (0.999477 : ℝ) ≤ Real.sin (Real.pi * 1071 / 2187)
      ∧ Real.sin (Real.pi * 1071 / 2187) ≤ 0.999478 := by
    constructor
    · have h : (0.999477 : ℝ)
          ≤ 1 - 2 * (0.016161 - 0.016161 ^ 3 / 6 + 0.016161 ^ 5 / 100) ^ 2 := by
        norm_num
      linarith
    · have h : 1 - 2 * (0.01616 - 0.01616 ^ 3 / 6) ^ 2
          ≤ (0.999478 : ℝ) := by norm_num
      linarith
  have hdangle : (0.01292836 : ℝ) ≤ Real.pi * 9 / 2187
      ∧ Real.pi * 9 / 2187 ≤ 0.01292837 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.012927999 : ℝ) ≤ Real.sin (Real.pi * 9 / 2187)
      ∧ Real.sin (Real.pi * 9 / 2187) ≤ 0.01292801 := by
    constructor
    · have h : (0.012927999 : ℝ) ≤ 0.01292836 - 0.01292836 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.01292837 - 0.01292837 ^ 3 / 6 + 0.01292837 ^ 5 / 100
          ≤ (0.01292801 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem bounds_xi10 :
    (3481 : ℝ) ≤ ‖dirichlet 2187 1820 10‖ ^ 2
      ∧ ‖dirichlet 2187 1820 10‖ ^ 2 ≤ 3482 := by
  have hsin_ne : Real.sin (Real.pi * 10 / 2187) ≠ 0 := by
    have hpos : 0 < Real.pi * 10 / 2187 := by positivity
    have hlt : Real.pi * 10 / 2187 < Real.pi := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [dirichlet_normSq (by norm_num) hsin_ne]
  have hs : (Real.sin (Real.pi * 1820 * 10 / 2187)) ^ 2
      = (Real.sin (Real.pi * 704 / 2187)) ^ 2 := by
    have heq : Real.pi * 1820 * 10 / 2187 = Real.pi * 704 / 2187 + 8 * Real.pi := by ring
    rw [heq]
    exact sin_sq_add_nat_mul_pi 8 (Real.pi * 704 / 2187)
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, hs, ← div_pow]
  have hbpos : 0 < Real.pi / 2 - Real.pi * 704 / 2187 := by
    nlinarith [Real.pi_pos]
  have hb : |Real.pi / 2 - Real.pi * 704 / 2187| / 2
      = Real.pi * 779 / 8748 := by
    rw [abs_of_pos hbpos]; ring
  have hangle : (0.279755 : ℝ) ≤ |Real.pi / 2 - Real.pi * 704 / 2187| / 2
      ∧ |Real.pi / 2 - Real.pi * 704 / 2187| / 2 ≤ 0.279756 := by
    rw [hb]
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hnlo, hnhi⟩ := sin_bounds_cos
    (Real.cos_pi_div_two_sub (Real.pi * 704 / 2187)).symm
    (by norm_num) (by norm_num) hangle.1 hangle.2
  have hnum : (0.847511 : ℝ) ≤ Real.sin (Real.pi * 704 / 2187)
      ∧ Real.sin (Real.pi * 704 / 2187) ≤ 0.847532 := by
    constructor
    · have h : (0.847511 : ℝ)
          ≤ 1 - 2 * (0.279756 - 0.279756 ^ 3 / 6 + 0.279756 ^ 5 / 100) ^ 2 := by
        norm_num
      linarith
    · have h : 1 - 2 * (0.279755 - 0.279755 ^ 3 / 6) ^ 2
          ≤ (0.847532 : ℝ) := by norm_num
      linarith
  have hdangle : (0.01436484 : ℝ) ≤ Real.pi * 10 / 2187
      ∧ Real.pi * 10 / 2187 ≤ 0.01436486 := by
    constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  obtain ⟨hdlo, hdhi⟩ := sin_bounds_of_mem (by norm_num) (by norm_num)
    hdangle.1 hdangle.2
  have hden : (0.014364345 : ℝ) ≤ Real.sin (Real.pi * 10 / 2187)
      ∧ Real.sin (Real.pi * 10 / 2187) ≤ 0.014364366 := by
    constructor
    · have h : (0.014364345 : ℝ) ≤ 0.01436484 - 0.01436484 ^ 3 / 6 := by norm_num
      linarith
    · have h : 0.01436486 - 0.01436486 ^ 3 / 6 + 0.01436486 ^ 5 / 100
          ≤ (0.014364366 : ℝ) := by norm_num
      linarith
  exact ratio_sq_bounds hnum hden (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


end CollatzConjecture.Dirichlet1820Bounds
