import Mathlib

/-! # Drop route §1.2–§1.3 (uN1/PROOF.md): smoothed Fourier expansion and weight bound

Two namespaces: `DropFourierWeight` (§1.3, the trapezoid weight and `‖ĝ‖` bounds) and
`DropFourierExpansion` (§1.2, the exact expansion and its triangle-inequality form).

## §1.3: the trapezoid weight and its Fourier bound

`e r = exp(2πir)`. The weight `a_ν = ψ(ν/2^L)` is the trapezoid on `[2^(L-1), 2^L]` with ramps of
length `2^(L-h)`, written with an integer numerator `trapNum` (clamp form, so the corners are
omega-level). For `2 ≤ h ≤ L` and an integer `s`:

* `norm_ghat_le` : `‖ĝ(s)‖ ≤ 1/18`;
* `norm_ghat_le_sq` : `‖ĝ(s)‖ ≤ 9·2^(h+2μ) / (4 s²)` (= `9·2^(h+2μ-2)/s²`) when `s ≠ 0` and
  `2|s| ≤ 9·2^(L+μ)`.

Here `ĝ(s) = (9·2^L)⁻¹ Σ_{ν<2^L} a_ν e(-sν/(9·2^(L+μ)))` (`ghat`); the paper sums over
`ν < 9·2^L`, which is the same sum since `a_ν = 0` for `ν ≥ 2^L`.
The proof is summation by parts twice (`sq_one_sub_mul_sum`): the second differences of the
numerator are four unit spikes (`trap_second_diff`), and `|1 - e(α)| = 2|sin πα| ≥ 4|α|`.
Mathlib reused: `Complex.norm_exp_I_mul_ofReal_sub_one`, `Real.mul_le_sin`. Mathlib has no
trapezoid/Fejér kernel lemma. (At `h = 1` the two ramps overlap and the paper's ψ is not a
trapezoid; the hypotheses here take `h ≥ 2`.)
-/

namespace CollatzConjecture.DropFourierWeight

open Complex Finset

/-- `e r = exp(2π i r)`. -/
noncomputable def e (r : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * r)

theorem e_eq (r : ℝ) : e r = Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) := by
  unfold e; push_cast; ring_nf

theorem norm_e (r : ℝ) : ‖e r‖ = 1 := by
  rw [e_eq, Complex.norm_exp_I_mul_ofReal]

theorem e_nat_mul (r : ℝ) (n : ℕ) : e (n * r) = e r ^ n := by
  unfold e; rw [← Complex.exp_nat_mul]; push_cast; ring_nf

/-- Integer clamp trapezoid: `max 0 (min R (min (n - A) (B - n)))`. -/
def trap (A B R : ℤ) (n : ℤ) : ℤ := max 0 (min R (min (n - A) (B - n)))

/-- Second differences of the clamp trapezoid are four unit spikes. -/
theorem trap_second_diff {A B R : ℤ} (hR : 0 < R) (hAB : A + 2 * R ≤ B) (n : ℤ) :
    trap A B R (n + 2) - 2 * trap A B R (n + 1) + trap A B R n =
      (if n + 1 = A then 1 else 0) - (if n + 1 = A + R then 1 else 0) -
        (if n + 1 = B - R then 1 else 0) + (if n + 1 = B then 1 else 0) := by
  unfold trap
  split_ifs <;> omega

/-- Summation by parts twice. -/
theorem sq_one_sub_mul_sum (f : ℕ → ℂ) (w : ℂ) (K : ℕ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hK : f K = 0) (hK1 : f (K + 1) = 0) :
    (1 - w) ^ 2 * ∑ n ∈ range K, f n * w ^ n =
      ∑ n ∈ range K, (f (n + 2) - 2 * f (n + 1) + f n) * w ^ (n + 2) := by
  have shift : ∀ F : ℕ → ℂ, ∑ n ∈ range K, F (n + 1) = ∑ n ∈ range K, F n - F 0 + F K := by
    intro F
    have a := Finset.sum_range_succ' F K
    have b := Finset.sum_range_succ F K
    linear_combination b - a
  have s2 := shift (fun n => f (n + 1) * w ^ (n + 1))
  have s1 := shift (fun n => f n * w ^ n)
  simp only [h0, h1, hK, hK1, zero_mul, sub_zero, add_zero, pow_zero] at s1 s2
  have e2 : ∑ n ∈ range K, f (n + 2) * w ^ (n + 2) = ∑ n ∈ range K, f n * w ^ n := by
    rw [show (∑ n ∈ range K, f (n + 2) * w ^ (n + 2)) =
      ∑ n ∈ range K, f (n + 1 + 1) * w ^ (n + 1 + 1) from rfl, s2, s1]
  have hR : ∑ n ∈ range K, (f (n + 2) - 2 * f (n + 1) + f n) * w ^ (n + 2) =
      ∑ n ∈ range K, f (n + 2) * w ^ (n + 2) - 2 * w * ∑ n ∈ range K, f (n + 1) * w ^ (n + 1)
        + w ^ 2 * ∑ n ∈ range K, f n * w ^ n := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hR, e2, s1]
  ring

theorem sum_boole_eq_le_one (K : ℕ) (c : ℤ) :
    ∑ n ∈ range K, (if (n : ℤ) + 1 = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : ((range K).filter (fun n : ℕ => (n : ℤ) + 1 = c)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    omega
  exact_mod_cast this

/-- Integer numerator of `a_ν = ψ(ν/2^L)`. -/
def trapNum (L h : ℕ) (n : ℤ) : ℤ := trap (2 ^ (L - 1)) (2 ^ L) (2 ^ (L - h)) n

/-- The trapezoid weight `a_ν = ψ(ν/2^L)`. -/
noncomputable def weight (L h : ℕ) (ν : ℕ) : ℝ := (trapNum L h ν : ℝ) / 2 ^ (L - h)

/-- `ĝ(s) = (9·2^L)⁻¹ Σ_{ν<2^L} a_ν e(-sν/(9·2^(L+μ)))`. -/
noncomputable def ghat (L μ h : ℕ) (s : ℤ) : ℂ :=
  ((9 * 2 ^ L : ℕ) : ℂ)⁻¹ *
    ∑ ν ∈ range (2 ^ L), (weight L h ν : ℂ) * e (-(s * ν) / (9 * 2 ^ (L + μ)))

theorem trapNum_nonneg (L h : ℕ) (n : ℤ) : 0 ≤ trapNum L h n := le_max_left _ _

theorem trapNum_le (L h : ℕ) (n : ℤ) : trapNum L h n ≤ 2 ^ (L - h) := by
  unfold trapNum trap
  have : (0 : ℤ) ≤ 2 ^ (L - h) := by positivity
  omega

theorem weight_nonneg (L h ν : ℕ) : 0 ≤ weight L h ν :=
  div_nonneg (by exact_mod_cast trapNum_nonneg L h ν) (by positivity)

theorem weight_le_one (L h ν : ℕ) : weight L h ν ≤ 1 := by
  unfold weight
  rw [div_le_one (by positivity)]
  exact_mod_cast trapNum_le L h ν

theorem weight_eq_zero_of_le {L h ν : ℕ} (hν : ν ≤ 2 ^ (L - 1)) : weight L h ν = 0 := by
  unfold weight trapNum trap
  have : (ν : ℤ) ≤ 2 ^ (L - 1) := by exact_mod_cast hν
  have h0 : max 0 (min ((2 : ℤ) ^ (L - h)) (min ((ν : ℤ) - 2 ^ (L - 1)) (2 ^ L - ν))) = 0 := by
    omega
  rw [h0]; simp

theorem sum_weight_le {L h : ℕ} (hL : 1 ≤ L) :
    ∑ ν ∈ range (2 ^ L), weight L h ν ≤ 2 ^ (L - 1) := by
  have hsplit : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∑ ν ∈ range (2 ^ (L - 1)), weight L h ν = 0 :=
    Finset.sum_eq_zero fun ν hν => weight_eq_zero_of_le (le_of_lt (Finset.mem_range.1 hν))
  have h2 : ∑ x ∈ range (2 ^ (L - 1)), weight L h (2 ^ (L - 1) + x) ≤
      ∑ x ∈ range (2 ^ (L - 1)), (1 : ℝ) :=
    Finset.sum_le_sum fun x _ => weight_le_one L h _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  rw [h1, zero_add]
  exact_mod_cast h2

/-- **§1.3, first bound.** `‖ĝ(s)‖ ≤ 1/18`. -/
theorem norm_ghat_le {L μ h : ℕ} (hL : 1 ≤ L) (s : ℤ) : ‖ghat L μ h s‖ ≤ 1 / 18 := by
  unfold ghat
  rw [norm_mul, norm_inv]
  have hsum : ‖∑ ν ∈ range (2 ^ L), (weight L h ν : ℂ) * e (-(s * ν) / (9 * 2 ^ (L + μ)))‖ ≤
      2 ^ (L - 1) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq ?_) (sum_weight_le (h := h) hL)
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _ _)]
  have h9 : ‖((9 * 2 ^ L : ℕ) : ℂ)‖ = 9 * 2 ^ L := by
    rw [Complex.norm_natCast]; push_cast; ring
  rw [h9]
  have hpow : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow]
  have hp : (0 : ℝ) < 2 ^ (L - 1) := by positivity
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- `|sin(π y)| ≥ 2|y|` for `|y| ≤ 1/2`. -/
theorem two_abs_le_abs_sin {y : ℝ} (hy : |y| ≤ 1 / 2) : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
  have hpi := Real.pi_pos
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ Real.sin (Real.pi * x) := by
    intro x hx0 hx1
    have := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith)
    calc 2 * x = 2 / Real.pi * (Real.pi * x) := by field_simp
      _ ≤ _ := this
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    exact (key y h hy).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hy ⊢
    have := key (-y) (by linarith) hy
    simp only [mul_neg, Real.sin_neg] at this
    linarith [neg_le_abs (Real.sin (Real.pi * y))]

/-- **§1.3, second bound.** `‖ĝ(s)‖ ≤ 9·2^(h+2μ) / (4 s²)` for `0 < |s| ≤ 9·2^(L+μ)/2`. -/
theorem norm_ghat_le_sq {L μ h : ℕ} (hh : 2 ≤ h) (hhL : h ≤ L) {s : ℤ} (hs : s ≠ 0)
    (hsP : 2 * |s| ≤ 9 * 2 ^ (L + μ)) :
    ‖ghat L μ h s‖ ≤ 9 * 2 ^ (h + 2 * μ) / (4 * (s : ℝ) ^ 2) := by
  set Q : ℝ := 9 * 2 ^ (L + μ) with hQ
  have hQpos : 0 < Q := by positivity
  set w : ℂ := e (-(s : ℝ) / Q) with hw
  set R : ℝ := 2 ^ (L - h) with hRdef
  have hRpos : 0 < R := by positivity
  -- f ν = a_ν (complex)
  set f : ℕ → ℂ := fun ν => (weight L h ν : ℂ) with hf
  have hterm : ∀ ν : ℕ, e (-(s * ν) / Q) = w ^ ν := by
    intro ν; rw [hw, ← e_nat_mul]; congr 1; ring
  have hS : ∑ ν ∈ range (2 ^ L), (weight L h ν : ℂ) * e (-(s * ν) / (9 * 2 ^ (L + μ))) =
      ∑ ν ∈ range (2 ^ L), f ν * w ^ ν := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← hterm, hQ]
  clear_value f w R Q
  -- integer facts
  have hL1 : 1 ≤ L := by omega
  have hAB : (2 : ℤ) ^ (L - 1) + 2 * 2 ^ (L - h) ≤ 2 ^ L := by
    have h1 : (2 : ℤ) * 2 ^ (L - h) ≤ 2 ^ (L - 1) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℤ) ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    linarith
  have hRz : (0 : ℤ) < 2 ^ (L - h) := by positivity
  have hzero : ∀ n : ℤ, (n ≤ 2 ^ (L - 1) ∨ 2 ^ L ≤ n) → trapNum L h n = 0 := by
    intro n hn; unfold trapNum trap; omega
  have hf0 : f 0 = 0 := by
    simp only [hf, weight]; rw [Nat.cast_zero, hzero 0 (Or.inl (by positivity))]; simp
  have hf1 : f 1 = 0 := by
    simp only [hf, weight]
    rw [show ((1 : ℕ) : ℤ) = 1 by rfl, hzero 1 (Or.inl (one_le_pow₀ (by norm_num)))]; simp
  have hfK : f (2 ^ L) = 0 := by
    simp only [hf, weight]; push_cast; rw [hzero _ (Or.inr le_rfl)]; simp
  have hfK1 : f (2 ^ L + 1) = 0 := by
    simp only [hf, weight]; push_cast; rw [hzero _ (Or.inr (by linarith))]; simp
  have hsbp := sq_one_sub_mul_sum f w (2 ^ L) hf0 hf1 hfK hfK1
  -- bound on the second-difference side
  have hd : ∀ n : ℕ, ‖(f (n + 2) - 2 * f (n + 1) + f n) * w ^ (n + 2)‖ ≤
      ((if (n : ℤ) + 1 = 2 ^ (L - 1) then 1 else 0) + (if (n : ℤ) + 1 = 2 ^ (L - 1) + 2 ^ (L - h)
        then 1 else 0) + (if (n : ℤ) + 1 = 2 ^ L - 2 ^ (L - h) then 1 else 0) +
        (if (n : ℤ) + 1 = 2 ^ L then 1 else 0)) / R := by
    intro n
    rw [norm_mul, norm_pow, hw, norm_e, one_pow, mul_one]
    have hsd := trap_second_diff hRz hAB (n : ℤ)
    have hcast : f (n + 2) - 2 * f (n + 1) + f n =
        (((trap (2 ^ (L - 1)) (2 ^ L) (2 ^ (L - h)) (n + 2) -
          2 * trap (2 ^ (L - 1)) (2 ^ L) (2 ^ (L - h)) (n + 1) +
          trap (2 ^ (L - 1)) (2 ^ L) (2 ^ (L - h)) n : ℤ) : ℝ) / R : ℝ) := by
      simp only [hf, weight, trapNum, hRdef]; push_cast; ring
    rw [hcast, hsd, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hRpos]
    gcongr
    push_cast
    split_ifs <;> norm_num
  have hsum_d : ‖∑ n ∈ range (2 ^ L), (f (n + 2) - 2 * f (n + 1) + f n) * w ^ (n + 2)‖ ≤ 4 / R := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hd n).trans ?_)
    rw [← Finset.sum_div]
    gcongr
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := sum_boole_eq_le_one (2 ^ L)
    linarith [this (2 ^ (L - 1)), this (2 ^ (L - 1) + 2 ^ (L - h)), this (2 ^ L - 2 ^ (L - h)),
      this (2 ^ L)]
  -- |1 - w| ≥ 4|s|/Q
  have hy : |(s : ℝ) / Q| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hQpos, div_le_iff₀ hQpos]
    have h1 : ((2 * |s| : ℤ) : ℝ) ≤ ((9 * 2 ^ (L + μ) : ℤ) : ℝ) := Int.cast_le.mpr hsP
    push_cast at h1
    rw [← hQ] at h1
    linarith
  have hw1 : ‖1 - w‖ = 2 * |Real.sin (Real.pi * ((s : ℝ) / Q))| := by
    rw [norm_sub_rev, hw, e_eq, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_two]
    rw [show 2 * Real.pi * (-(s : ℝ) / Q) / 2 = -(Real.pi * ((s : ℝ) / Q)) by ring, Real.sin_neg,
      abs_neg]
  have hsin := two_abs_le_abs_sin hy
  have hw1' : 4 * |(s : ℝ) / Q| ≤ ‖1 - w‖ := by rw [hw1]; linarith
  have hspos : 0 < |(s : ℝ) / Q| := by
    rw [abs_pos]; exact div_ne_zero (by exact_mod_cast hs) hQpos.ne'
  -- combine
  have hmain : ‖∑ ν ∈ range (2 ^ L), f ν * w ^ ν‖ * (4 * |(s : ℝ) / Q|) ^ 2 ≤ 4 / R := by
    calc ‖∑ ν ∈ range (2 ^ L), f ν * w ^ ν‖ * (4 * |(s : ℝ) / Q|) ^ 2
        ≤ ‖∑ ν ∈ range (2 ^ L), f ν * w ^ ν‖ * ‖1 - w‖ ^ 2 := by gcongr
      _ = ‖(1 - w) ^ 2 * ∑ ν ∈ range (2 ^ L), f ν * w ^ ν‖ := by rw [norm_mul, norm_pow]; ring
      _ ≤ 4 / R := by rw [hsbp]; exact hsum_d
  unfold ghat
  rw [hS, norm_mul, norm_inv, Complex.norm_natCast]
  have hsq : (4 * |(s : ℝ) / Q|) ^ 2 = 16 * (s : ℝ) ^ 2 / Q ^ 2 := by
    rw [mul_pow, sq_abs, div_pow]; ring
  rw [hsq] at hmain
  have hs2 : 0 < (s : ℝ) ^ 2 := by positivity
  have hnorm : ‖∑ ν ∈ range (2 ^ L), f ν * w ^ ν‖ ≤ Q ^ 2 / (4 * R * (s : ℝ) ^ 2) := by
    set S := ‖∑ ν ∈ range (2 ^ L), f ν * w ^ ν‖
    have k1 : S = (S * (16 * (s : ℝ) ^ 2 / Q ^ 2)) * (Q ^ 2 / (16 * (s : ℝ) ^ 2)) := by
      field_simp
    have k2 : 4 / R * (Q ^ 2 / (16 * (s : ℝ) ^ 2)) = Q ^ 2 / (4 * R * (s : ℝ) ^ 2) := by
      field_simp; ring
    rw [k1, ← k2]
    exact mul_le_mul_of_nonneg_right hmain (by positivity)
  have hfinal : (((9 * 2 ^ L : ℕ) : ℝ))⁻¹ * (Q ^ 2 / (4 * R * (s : ℝ) ^ 2)) =
      9 * 2 ^ (h + 2 * μ) / (4 * (s : ℝ) ^ 2) := by
    rw [hQ, hRdef]
    have e1 : (2 : ℝ) ^ (L + μ) = 2 ^ (L - h) * 2 ^ h * 2 ^ μ := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hhL]
    have e2 : (2 : ℝ) ^ L = 2 ^ (L - h) * 2 ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hhL]
    push_cast
    rw [e1, e2, pow_add, show (2 : ℝ) ^ (2 * μ) = (2 ^ μ) ^ 2 by rw [← pow_mul, mul_comm]]
    field_simp
  calc (((9 * 2 ^ L : ℕ) : ℝ))⁻¹ * ‖∑ ν ∈ range (2 ^ L), f ν * w ^ ν‖
      ≤ (((9 * 2 ^ L : ℕ) : ℝ))⁻¹ * (Q ^ 2 / (4 * R * (s : ℝ) ^ 2)) := by gcongr
    _ = _ := hfinal

end CollatzConjecture.DropFourierWeight

/-! # §1.2 of the drop route: the smoothed Fourier expansion (CRT-free form)

Fix `L, μ`, put `P = 2^(L+μ)`, and let `a : ℕ → ℂ` be any weight (the trapezoid `weight L h` of
`DropFourierWeight` in the application). A word `i` is recorded by its truncated 2-adic point
`X i < P` (`x(v) mod 2^(L+μ)`, see `DropEndpointResidue`) and its odd count `k i`. By §1.1 the
character `e(ξ·T^L(n_v)/2^μ)` equals `e(-ξ 3^k ⌊X/2^L⌋ / 2^μ)` and `n_v = X mod 2^L`.

**Identity** (`smoothed_expansion`):

  `Σ_{i∈S} [X_i mod 2^L ≡ 3 (9)]·a(X_i mod 2^L)·e(-ξ 3^{k_i} ⌊X_i/2^L⌋/2^μ)`
  `  = Σ_{c<9} Σ_{z<P} e(-c/3) · ĝ_a(9z - cP) · Σ_{i∈S, 2^μ ∣ z + ξ 3^{k_i}} e(z X_i / P)`,

with `ĝ_a(s) = (9·2^L)⁻¹ Σ_{ν<2^L} a_ν e(-sν/(9P))` (`ghatOf`; equals `ghat` of §1.3 for the
trapezoid). The pair `(c, z)` replaces the paper's `s ∈ ℤ/9P`: `s = 9z - cP` is a bijection
`[0,9) × [0,P) → ℤ/9P` (CRT), `z ≡ 9⁻¹ s (mod P)`, and the k-collapse is the same: the
coefficient does not depend on `k`; `k` only enters through the class condition on `z`.
Proof: the mod-9 indicator is an average of 9 characters, then Fourier inversion on `ℤ/P`
(Mathlib's `ZMod.dft`), and the top `μ` bits collapse by orthogonality on `ℤ/2^μ`
(Mathlib's `AddChar.sum_mulShift` with `ZMod.stdAddChar`).
-/

namespace CollatzConjecture.DropFourierExpansion

open Complex Finset CollatzConjecture.DropFourierWeight

theorem e_add (r r' : ℝ) : e (r + r') = e r * e r' := by
  unfold e; rw [← Complex.exp_add]; push_cast; ring_nf

theorem e_int (j : ℤ) : e j = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * I * ((j : ℝ) : ℂ) = (j : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I j

theorem stdAddChar_intCast (m : ℕ) [NeZero m] (d : ℤ) :
    ZMod.stdAddChar (d : ZMod m) = e (d / m) := by
  rw [ZMod.stdAddChar_coe]; unfold e; push_cast; ring_nf

theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) [NeZero m] (F : ZMod m → M) :
    ∑ y, F y = ∑ t ∈ range m, F t := by
  refine Finset.sum_nbij' (fun y => y.val) (fun t => (t : ZMod m)) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp [ZMod.val_lt]
  · intro t _; simp
  · intro y _; simp
  · intro t ht
    have ht' : t < m := by simpa using ht
    exact ZMod.val_cast_of_lt ht'
  · intro y _; simp

/-- Orthogonality on `ℤ/m` (from `AddChar.sum_mulShift`). -/
theorem sum_range_e (m : ℕ) [NeZero m] (d : ℤ) :
    ∑ t ∈ range m, e (d * t / m) = if (m : ℤ) ∣ d then (m : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod m) ℂ)) (d : ZMod m)
    (ZMod.isPrimitive_stdAddChar m)
  rw [sum_zmod_eq_sum_range] at h
  have hc : ∀ t : ℕ, ZMod.stdAddChar ((t : ZMod m) * (d : ZMod m)) = e (d * t / m) := by
    intro t
    rw [show (t : ZMod m) * (d : ZMod m) = (((t : ℤ) * d : ℤ) : ZMod m) by push_cast; ring,
      stdAddChar_intCast]
    congr 1; push_cast; ring
  simp only [hc] at h
  rw [h]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.card]
  split_ifs <;> simp

/-- Fourier inversion on `ℤ/P` in range form (from Mathlib's `ZMod.dft`). -/
theorem fourier_inversion (P : ℕ) [NeZero P] (Φ : ℕ → ℂ) {X : ℕ} (hX : X < P) :
    Φ X = ∑ z ∈ range P,
      ((P : ℂ)⁻¹ * ∑ y ∈ range P, Φ y * e (-(y * z : ℝ) / P)) * e ((z * X : ℝ) / P) := by
  let Φ' : ZMod P → ℂ := fun y => Φ y.val
  have hinv := congrFun (ZMod.dft.symm_apply_apply Φ') (X : ZMod P)
  rw [ZMod.invDFT_apply] at hinv
  have hX' : Φ' (X : ZMod P) = Φ X := by simp [Φ', ZMod.val_natCast, Nat.mod_eq_of_lt hX]
  rw [hX'] at hinv
  rw [← hinv, sum_zmod_eq_sum_range, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ZMod.dft_apply, sum_zmod_eq_sum_range, smul_eq_mul]
  have h1 : ZMod.stdAddChar ((z : ZMod P) * (X : ZMod P)) = e ((z * X : ℝ) / P) := by
    rw [show (z : ZMod P) * (X : ZMod P) = (((z * X : ℕ) : ℤ) : ZMod P) by push_cast; ring,
      stdAddChar_intCast]
    push_cast; ring_nf
  rw [h1]
  have h2 : ∀ y ∈ range P, ZMod.stdAddChar (-((y : ZMod P) * (z : ZMod P))) • Φ' (y : ZMod P) =
      Φ y * e (-(y * z : ℝ) / P) := by
    intro y hy
    rw [Finset.mem_range] at hy
    rw [show -((y : ZMod P) * (z : ZMod P)) = ((-((y * z : ℕ) : ℤ) : ℤ) : ZMod P) by push_cast; ring,
      stdAddChar_intCast, smul_eq_mul]
    simp only [Φ', ZMod.val_natCast, Nat.mod_eq_of_lt hy]
    push_cast; ring_nf
  rw [Finset.sum_congr rfl h2]
  ring

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (A B : ℕ) (F : ℕ → M) :
    ∑ y ∈ range (A * B), F y = ∑ n ∈ range A, ∑ t ∈ range B, F (n + A * t) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.add_comm]

/-- `ĝ_a(s) = (9·2^L)⁻¹ Σ_{ν<2^L} a_ν e(-sν/(9·2^(L+μ)))`. -/
noncomputable def ghatOf (a : ℕ → ℂ) (L μ : ℕ) (s : ℤ) : ℂ :=
  ((9 * 2 ^ L : ℕ) : ℂ)⁻¹ * ∑ ν ∈ range (2 ^ L), a ν * e (-(s * ν) / (9 * 2 ^ (L + μ)))

theorem ghat_eq_ghatOf (L μ h : ℕ) (s : ℤ) :
    ghat L μ h s = ghatOf (fun ν => (weight L h ν : ℂ)) L μ s := rfl

/-- The Fourier coefficient of `y ↦ a(y mod 2^L) e(c(y mod 2^L)/9) e(-ξ3^k⌊y/2^L⌋/2^μ)` on
`ℤ/2^(L+μ)` at `z` is `9 ĝ_a(9z - c2^(L+μ))` on the class `2^μ ∣ z + ξ3^k`, and `0` off it. -/
theorem coeff_eq (a : ℕ → ℂ) (L μ : ℕ) (ξ : ℤ) (k c z : ℕ) :
    ((2 ^ (L + μ) : ℕ) : ℂ)⁻¹ * ∑ y ∈ range (2 ^ (L + μ)),
        (a (y % 2 ^ L) * e (c * (y % 2 ^ L : ℕ) / 9) *
          e (-(ξ * 3 ^ k * (y / 2 ^ L : ℕ)) / 2 ^ μ)) * e (-(y * z : ℝ) / (2 ^ (L + μ) : ℕ)) =
      if (2 ^ μ : ℤ) ∣ z + ξ * 3 ^ k then
        9 * ghatOf a L μ (9 * z - c * 2 ^ (L + μ)) else 0 := by
  have hP : (2 : ℕ) ^ (L + μ) = 2 ^ L * 2 ^ μ := pow_add 2 L μ
  rw [hP, sum_range_mul]
  have hL : (0 : ℕ) < 2 ^ L := by positivity
  have hterm : ∀ n ∈ range (2 ^ L), ∀ t ∈ range (2 ^ μ),
      (a ((n + 2 ^ L * t) % 2 ^ L) * e (c * ((n + 2 ^ L * t) % 2 ^ L : ℕ) / 9) *
        e (-(ξ * 3 ^ k * ((n + 2 ^ L * t) / 2 ^ L : ℕ)) / 2 ^ μ)) *
          e (-((n + 2 ^ L * t : ℕ) * z : ℝ) / (2 ^ L * 2 ^ μ : ℕ)) =
      (a n * e (-((9 * z - c * 2 ^ (L + μ) : ℤ) * n) / (9 * 2 ^ (L + μ)))) *
        e ((-(z + ξ * 3 ^ k) : ℤ) * t / (2 ^ μ : ℕ)) := by
    intro n hn t _
    rw [Finset.mem_range] at hn
    have hmod : (n + 2 ^ L * t) % 2 ^ L = n := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
    have hdiv : (n + 2 ^ L * t) / 2 ^ L = t := by
      rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hn, zero_add]
    rw [hmod, hdiv]
    have key : ∀ A B C D : ℝ, A + B + C = D → e A * e B * e C = e D := by
      intro A B C D h; rw [← e_add, ← e_add, h]
    have hsplit : ((c * n : ℝ) / 9) + (-(ξ * 3 ^ k * t) / 2 ^ μ) +
        (-((n + 2 ^ L * t : ℕ) * z : ℝ) / (2 ^ L * 2 ^ μ : ℕ)) =
        (-((9 * z - c * 2 ^ (L + μ) : ℤ) * n) / (9 * 2 ^ (L + μ))) +
          ((-(z + ξ * 3 ^ k) : ℤ) * t / (2 ^ μ : ℕ)) := by
      push_cast
      rw [pow_add]
      field_simp
      ring
    simp only [mul_assoc, ← e_add]
    congr 2
    rw [← hsplit]; ring
  rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl (hterm n hn)]
  simp_rw [← Finset.mul_sum]
  have horth := sum_range_e (2 ^ μ) (-(z + ξ * 3 ^ k))
  unfold ghatOf
  push_cast at horth ⊢
  rw [horth]
  simp only [dvd_neg]
  split_ifs with hd
  · rw [← Finset.sum_mul]
    have h2L : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2m : (2 : ℂ) ^ μ ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  · simp

/-- **§1.2, smoothed expansion** (see the module docstring). -/
theorem smoothed_expansion {ι : Type*} (S : Finset ι) (a : ℕ → ℂ) (L μ : ℕ) (ξ : ℤ)
    (X k : ι → ℕ) (hX : ∀ i ∈ S, X i < 2 ^ (L + μ)) :
    ∑ i ∈ S, (if X i % 2 ^ L % 9 = 3 then a (X i % 2 ^ L) else 0) *
        e (-(ξ * 3 ^ k i * (X i / 2 ^ L : ℕ)) / 2 ^ μ) =
      ∑ c ∈ range 9, ∑ z ∈ range (2 ^ (L + μ)),
        e (-(c : ℝ) / 3) * ghatOf a L μ (9 * z - c * 2 ^ (L + μ)) *
          ∑ i ∈ S.filter (fun i => (2 ^ μ : ℤ) ∣ z + ξ * 3 ^ k i),
            e ((z * X i : ℝ) / (2 ^ (L + μ) : ℕ)) := by
  -- per-word expansion
  have hword : ∀ i ∈ S, (if X i % 2 ^ L % 9 = 3 then a (X i % 2 ^ L) else 0) *
        e (-(ξ * 3 ^ k i * (X i / 2 ^ L : ℕ)) / 2 ^ μ) =
      ∑ c ∈ range 9, ∑ z ∈ range (2 ^ (L + μ)),
        e (-(c : ℝ) / 3) * ghatOf a L μ (9 * z - c * 2 ^ (L + μ)) *
          (if (2 ^ μ : ℤ) ∣ z + ξ * 3 ^ k i then e ((z * X i : ℝ) / (2 ^ (L + μ) : ℕ)) else 0) := by
    intro i hi
    set n := X i % 2 ^ L with hn
    -- the mod-9 indicator as an average of 9 characters
    have hind : (if n % 9 = 3 then (1 : ℂ) else 0) =
        (9 : ℂ)⁻¹ * ∑ c ∈ range 9, e (((n : ℤ) - 3 : ℤ) * c / (9 : ℕ)) := by
      rw [sum_range_e 9]
      have : ((9 : ℕ) : ℤ) ∣ (n : ℤ) - 3 ↔ n % 9 = 3 := by push_cast; omega
      simp only [this]
      split_ifs <;> simp
    have hlhs : (if n % 9 = 3 then a n else 0) * e (-(ξ * 3 ^ k i * (X i / 2 ^ L : ℕ)) / 2 ^ μ) =
        ∑ c ∈ range 9, (9 : ℂ)⁻¹ * e (-(c : ℝ) / 3) *
          (a (X i % 2 ^ L) * e (c * (X i % 2 ^ L : ℕ) / 9) *
            e (-(ξ * 3 ^ k i * (X i / 2 ^ L : ℕ)) / 2 ^ μ)) := by
      have : (if n % 9 = 3 then a n else 0) = a n * (if n % 9 = 3 then (1 : ℂ) else 0) := by
        split_ifs <;> simp
      rw [this, hind, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hsplit : e ((((n : ℤ) - 3 : ℤ) : ℝ) * c / ((9 : ℕ) : ℝ)) =
          e (-(c : ℝ) / 3) * e (c * (n : ℕ) / 9) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [hsplit, ← hn]
      ring
    rw [hlhs]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hinv := fourier_inversion (2 ^ (L + μ))
      (fun y => a (y % 2 ^ L) * e (c * (y % 2 ^ L : ℕ) / 9) *
        e (-(ξ * 3 ^ k i * (y / 2 ^ L : ℕ)) / 2 ^ μ)) (hX i hi)
    rw [hinv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hc := coeff_eq a L μ ξ (k i) c z
    rw [hc]
    split_ifs
    · ring
    · ring
  rw [Finset.sum_congr rfl hword, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  simp only [mul_ite, mul_zero]

/-- Triangle-inequality form consumed by §3. -/
theorem norm_smoothed_le {ι : Type*} (S : Finset ι) (a : ℕ → ℂ) (L μ : ℕ) (ξ : ℤ)
    (X k : ι → ℕ) (hX : ∀ i ∈ S, X i < 2 ^ (L + μ)) :
    ‖∑ i ∈ S, (if X i % 2 ^ L % 9 = 3 then a (X i % 2 ^ L) else 0) *
        e (-(ξ * 3 ^ k i * (X i / 2 ^ L : ℕ)) / 2 ^ μ)‖ ≤
      ∑ c ∈ range 9, ∑ z ∈ range (2 ^ (L + μ)),
        ‖ghatOf a L μ (9 * z - c * 2 ^ (L + μ))‖ *
          ‖∑ i ∈ S.filter (fun i => (2 ^ μ : ℤ) ∣ z + ξ * 3 ^ k i),
            e ((z * X i : ℝ) / (2 ^ (L + μ) : ℕ))‖ := by
  rw [smoothed_expansion S a L μ ξ X k hX]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_mul, norm_mul, norm_e, one_mul]

end CollatzConjecture.DropFourierExpansion
