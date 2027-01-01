import Mathlib
import Collatz.Community.Ledger.TaoValuationLogLaw

/-! # Tao, (1.19): the first passage below `x` fails with probability `≪ x^{-c}`

`N` is odd in `[y, y^1.001]` with weight `1/N`, and `x ≤ y ≤ x^1.003`; this contains both of Tao's
choices `y = x^α`, `y = x^(α²)`, `α = 1.001`. `passage_time_bound` proves more than (1.19): some
`n ≤ (log x)/5` has `Syr^n N ≤ x` outside a set of relative mass `≤ C x^{-c}`.

This is half of Tao's Prop 1.11; the other half, (1.20), is not proved here. The statement is about
logarithmically most `N` and says nothing about the exceptional ones. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao Classical

/-- Logarithmic mass of the odd `N ∈ [y, y^1.001]` satisfying `P`. -/
noncomputable def logMass (y : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ N ∈ (Finset.Icc ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊).filter (fun N => Odd N ∧ P N), (1 : ℝ) / N

lemma logMass_mono (y : ℝ) {P Q : ℕ → Prop} (h : ∀ N, P N → Q N) : logMass y P ≤ logMass y Q :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ hN => ⟨hN.1, h _ hN.2⟩) (fun _ _ _ => by positivity)

lemma logMass_true (y : ℝ) :
    logMass y (fun _ => True) = Hq 2 1 ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊ := by
  unfold logMass Hq
  exact sum_filter_iff fun N => ⟨fun h => Nat.odd_iff.mp h.1, fun h => ⟨Nat.odd_iff.mpr h, trivial⟩⟩

lemma exp_mul_nat_ge (a m : ℕ) : (2 : ℝ) ^ (a * m) ≤ Real.exp ((a : ℝ) * m) := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ (a * m) ≤ Real.exp 1 ^ (a * m) := pow_le_pow_left₀ (by norm_num) h _
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- The total mass is at least one, for `log y ≥ 10000`. -/
lemma window_mass {y : ℝ} (hy0 : 0 < y) (hy : 10000 ≤ Real.log y) :
    ⌈y⌉₊ ≤ ⌊y ^ (1.001 : ℝ)⌋₊ ∧ 1 ≤ Hq 2 1 ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊ := by
  have hy1 : 1 ≤ y := by
    have := Real.add_one_le_exp (Real.log y); rw [Real.exp_log hy0] at this; linarith
  have h0 : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy0
  have h0' : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := by exact_mod_cast h0
  have hc : (⌈y⌉₊ : ℝ) ≤ 2 * y := by linarith [Nat.ceil_lt_add_one hy0.le]
  have hE : Real.exp 4 * 7 ≤ Real.exp (0.001 * Real.log y) := by
    calc Real.exp 4 * 7 ≤ Real.exp 4 * Real.exp 6 := by
          have := Real.add_one_le_exp (6 : ℝ)
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp 10 := by rw [← Real.exp_add]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hpow : y ^ (1.001 : ℝ) = y * Real.exp (0.001 * Real.log y) := by
    rw [Real.rpow_def_of_pos hy0]
    conv_rhs => rw [← Real.exp_log hy0, ← Real.exp_add, Real.log_exp]
    congr 1; ring
  have hf : y ^ (1.001 : ℝ) - 1 ≤ (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (y ^ (1.001 : ℝ))]
  have h4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hbig : Real.exp 4 * (⌈y⌉₊ : ℝ) ≤ (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) := by
    have a1 : Real.exp 4 * (⌈y⌉₊ : ℝ) ≤ Real.exp 4 * (2 * y) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    have a2 : y * (Real.exp 4 * 7) ≤ y ^ (1.001 : ℝ) := by
      rw [hpow]; exact mul_le_mul_of_nonneg_left hE hy0.le
    nlinarith [mul_le_mul hy1 h4 zero_le_one hy0.le]
  have hM : ⌈y⌉₊ ≤ ⌊y ^ (1.001 : ℝ)⌋₊ := by
    have : (⌈y⌉₊ : ℝ) ≤ (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) := by nlinarith
    exact_mod_cast this
  refine ⟨hM, ?_⟩
  have h := odd_mass_ge h0 hM
  have hl : 4 ≤ Real.log ((⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) / (⌈y⌉₊ : ℝ)) := by
    rw [Real.le_log_iff_exp_le (div_pos (by nlinarith) (by linarith)), le_div_iff₀ (by linarith)]
    exact hbig
  have h1 : 1 / (⌈y⌉₊ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h0'
  linarith

/-- The arithmetic condition of `passage_fails_le` for `n = 5m`, `V = 9m`. -/
lemma window_cond {x y : ℝ} {m : ℕ} (hx0 : 0 < x) (hxy : x ≤ y) (hyx : y ≤ x ^ (1.003 : ℝ))
    (hm : 400 ≤ m) (h1 : 25 * (m : ℝ) ≤ Real.log x) (h2 : Real.log x < 25 * (m + 1)) :
    3 ^ (5 * m) * ⌊y ^ (1.001 : ℝ)⌋₊ + 2 ^ (9 * m) * 3 ^ (5 * m) ≤ 2 ^ (9 * m) * ⌊x⌋₊ := by
  have hm' : (400 : ℝ) ≤ m := by exact_mod_cast hm
  have hy0 := hx0.trans_le hxy
  have hM1 : (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) ≤ x * ((1.2 : ℝ) ^ m * 1.2) := by
    have e1 : Real.exp 0.11 ≤ 1.2 := by
      have := Real.add_one_le_exp (-0.11 : ℝ)
      rw [Real.exp_neg] at this
      have hp := Real.exp_pos (0.11 : ℝ)
      have h3 : 0.89 * Real.exp 0.11 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right this hp.le
        rw [inv_mul_cancel₀ hp.ne'] at this; linarith
      linarith
    calc (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) ≤ y ^ (1.001 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (x ^ (1.003 : ℝ)) ^ (1.001 : ℝ) := Real.rpow_le_rpow hy0.le hyx (by norm_num)
      _ = x * Real.exp (0.004003 * Real.log x) := by
          rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
          conv_rhs => rw [← Real.exp_log hx0, ← Real.exp_add, Real.log_exp]
          congr 1; ring
      _ ≤ x * Real.exp (((m + 1 : ℕ) : ℝ) * 0.11) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx0.le
          push_cast; linarith
      _ ≤ _ := by
          rw [Real.exp_nat_mul, ← pow_succ]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le e1 _) hx0.le
  have hX : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hx2 : (2 : ℝ) ^ (25 * m) ≤ x := by
    calc _ ≤ Real.exp (((25 : ℕ) : ℝ) * m) := exp_mul_nat_ge 25 m
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by push_cast; exact h1)
      _ = x := Real.exp_log hx0
  have b1 : (1 : ℝ) + m * 0.5 ≤ (1.5 : ℝ) ^ m := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0.5 by norm_num) m; norm_num at this ⊢; linarith
  have b2 : (243 : ℝ) ^ m * ((1.2 : ℝ) ^ m * 1.2) * 4 ≤ 512 ^ m := by
    calc _ = (4.8 : ℝ) * (243 * 1.2) ^ m := by rw [mul_pow]; ring
      _ ≤ 1.5 ^ m * (243 * 1.2) ^ m := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1.5 * (243 * 1.2)) ^ m := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have b3 : (243 : ℝ) ^ m * 4 ≤ x := by
    refine le_trans ?_ hx2
    calc (243 : ℝ) ^ m * 4 ≤ 243 ^ m * 1.5 ^ m := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (243 * 1.5) ^ m := (mul_pow _ _ _).symm
      _ ≤ (2 ^ 25) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = _ := (pow_mul _ _ _).symm
  have b4 : (1 : ℝ) ≤ 243 ^ m := one_le_pow₀ (by norm_num)
  have p : (0 : ℝ) < 512 ^ m := by positivity
  have key : (3 : ℝ) ^ (5 * m) * (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) + 2 ^ (9 * m) * 3 ^ (5 * m) ≤
      2 ^ (9 * m) * (⌊x⌋₊ : ℝ) := by
    rw [pow_mul, pow_mul]; norm_num only
    have c1 : (243 : ℝ) ^ m * (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) ≤ x * (512 ^ m / 4) := by
      calc _ ≤ (243 : ℝ) ^ m * (x * ((1.2 : ℝ) ^ m * 1.2)) :=
            mul_le_mul_of_nonneg_left hM1 (by positivity)
        _ = x * (243 ^ m * ((1.2 : ℝ) ^ m * 1.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hx0.le
    have c2 : (512 : ℝ) ^ m * 243 ^ m ≤ 512 ^ m * (x / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) p.le
    have c3 : (512 : ℝ) ^ m * (x / 2) ≤ 512 ^ m * (⌊x⌋₊ : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) p.le
    linarith
  exact_mod_cast key

/-- All error terms are `≤ 11 (19/20)^m`. -/
lemma window_err {x M H : ℝ} {m : ℕ} (hx : (2 : ℝ) ^ (25 * m) ≤ x) (hM : x ≤ M) (hH : 1 ≤ H) :
    (9 / 11 : ℝ) ^ (5 * m) * (10 / 9 : ℝ) ^ (9 * m) + (2 * (2 ^ (15 * m) * (2 / (M * H))) +
      (((5 * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (15 * m) + 3 ^ (5 * m) * (2 / 3 : ℝ) ^ (15 * m))) ≤
      11 * (19 / 20 : ℝ) ^ m := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have t1 : (9 / 11 : ℝ) ^ (5 * m) * (10 / 9 : ℝ) ^ (9 * m) ≤ (19 / 20) ^ m := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have t2 : 2 * (2 ^ (15 * m) * (2 / (M * H))) ≤ 4 * (19 / 20 : ℝ) ^ m := by
    have h1 : (2 : ℝ) ^ (25 * m) ≤ M * H := by nlinarith
    have h2 : 2 / (M * H) ≤ 2 / 2 ^ (25 * m) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
    calc _ ≤ 2 * ((2 : ℝ) ^ (15 * m) * (2 / 2 ^ (25 * m))) := by gcongr
      _ = 4 * (1 / 1024) ^ m := by
          rw [show 25 * m = 15 * m + 10 * m by ring, pow_add, pow_mul 2 10 m, one_div, inv_pow]
          norm_num only
          field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num)
  have t3 : ((5 * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (15 * m) ≤ 5 * (19 / 20 : ℝ) ^ m := by
    have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    calc _ = 5 * ((m : ℝ) * ((1 / 2) ^ 15) ^ m) := by rw [pow_mul]; push_cast; ring
      _ ≤ 5 * ((2 : ℝ) ^ m * ((1 / 2) ^ 15) ^ m) := by gcongr
      _ = 5 * (2 * (1 / 2) ^ 15) ^ m := by rw [← mul_pow]
      _ ≤ _ := by gcongr; norm_num
  have t4 : 3 ^ (5 * m) * (2 / 3 : ℝ) ^ (15 * m) ≤ (19 / 20 : ℝ) ^ m := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  linarith

/-- **Quantitative first passage**: outside relative mass `C x^{-c}`, `Syr^n N ≤ x` for a common
time `n ≤ (log x)/5`. -/
theorem passage_time_bound : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
    y ≤ x ^ (1.003 : ℝ) → ∃ n : ℕ, (n : ℝ) ≤ Real.log x / 5 ∧
      logMass y (fun N => x < (syracuse^[n]) N) ≤
        C * x ^ (-c) * logMass y (fun _ => True) := by
  set ρ : ℝ := 19 / 20
  have hρ : Real.log ρ < 0 := Real.log_neg (by norm_num) (by norm_num)
  set c : ℝ := -Real.log ρ / 25
  have hc : 0 < c := by simp only [c]; linarith
  refine ⟨c, 11 / ρ + Real.exp (c * 10000), hc, by positivity, fun x y hx hxy hyx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hT : 0 ≤ logMass y (fun _ => True) := Finset.sum_nonneg fun _ _ => by positivity
  have hxc : x ^ (-c) = Real.exp (-(c * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  by_cases hbig : 10000 ≤ Real.log x
  swap
  · -- small `x`: the constant is large enough
    refine ⟨0, by simpa using by positivity, (logMass_mono y fun _ _ => trivial).trans ?_⟩
    refine le_mul_of_one_le_left hT ?_
    have h1 : 1 ≤ Real.exp (c * 10000) * x ^ (-c) := by
      rw [hxc, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [not_le.mp hbig])
    have h2 : 0 ≤ 11 / ρ * x ^ (-c) := by positivity
    rw [add_mul]; linarith
  set m := ⌊Real.log x / 25⌋₊
  have m1 : 25 * (m : ℝ) ≤ Real.log x := by
    have := Nat.floor_le (show 0 ≤ Real.log x / 25 by positivity); linarith
  have m2 : Real.log x < 25 * ((m : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (Real.log x / 25); linarith
  have m3 : 400 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hy0 := hx0.trans_le hxy
  obtain ⟨hM, hH⟩ := window_mass hy0 (hbig.trans (Real.log_le_log hx0 hxy))
  have hx2 : (2 : ℝ) ^ (25 * m) ≤ x := by
    calc _ ≤ Real.exp (((25 : ℕ) : ℝ) * m) := exp_mul_nat_ge 25 m
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by push_cast; exact m1)
      _ = x := Real.exp_log hx0
  have hp := passage_fails_le (5 * m) (15 * m) (9 * m) ⌊x⌋₊ (Nat.ceil_pos.mpr hy0) hM
    (by linarith) (window_cond hx0 hxy hyx m3 m1 m2)
  have he := window_err (M := (⌈y⌉₊ : ℝ)) hx2 (hxy.trans (Nat.le_ceil y)) hH
  refine ⟨5 * m, by push_cast; linarith, ?_⟩
  have hnum : logMass y (fun N => x < (syracuse^[5 * m]) N) =
      ∑ N ∈ (Finset.Icc ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊).filter
        (fun N => Odd N ∧ ⌊x⌋₊ < (syracuse^[5 * m]) N), (1 : ℝ) / N :=
    sum_filter_iff fun N => by rw [Nat.floor_lt hx0.le]
  rw [logMass_true, hnum]
  have h3 := (div_le_iff₀ (by linarith : (0 : ℝ) < Hq 2 1 ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊)).mp (hp.trans he)
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  -- `ρ^m ≤ ρ⁻¹ x^{-c}`
  have hr : ρ ^ m * ρ ≤ x ^ (-c) := by
    have e : ρ ^ m * ρ = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log ρ) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num), pow_succ]
    rw [e, hxc]
    refine Real.exp_le_exp.mpr ?_
    have : c * 25 = -Real.log ρ := by simp only [c]; ring
    push_cast
    nlinarith
  have hr' : 11 * ρ ^ m ≤ 11 / ρ * x ^ (-c) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith
  have : 0 ≤ Real.exp (c * 10000) * x ^ (-c) := by positivity
  rw [add_mul]; linarith

/-- **Tao, (1.19).** The mass of the odd `N ∈ [y, y^1.001]` whose Syracuse orbit never goes `≤ x`
(first passage time `T_x(N) = ∞`) is at most `C x^{-c}` times the total mass. -/
theorem tao_1_19 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ (1.003 : ℝ) →
    logMass y (fun N => ∀ n : ℕ, x < (syracuse^[n]) N) ≤
      C * x ^ (-c) * logMass y (fun _ => True) := by
  obtain ⟨c, C, hc, hC, h⟩ := passage_time_bound
  refine ⟨c, C, hc, hC, fun x y hx hxy hyx => ?_⟩
  obtain ⟨n, -, hn⟩ := h x y hx hxy hyx
  exact (logMass_mono y fun N hN => hN n).trans hn

/-- Tao's two choices `y = x^α` and `y = x^(α²)`, `α = 1.001`. -/
theorem tao_1_19' : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    ∀ y ∈ ({x ^ (1.001 : ℝ), x ^ ((1.001 : ℝ) ^ 2)} : Set ℝ),
      logMass y (fun N => ∀ n : ℕ, x < (syracuse^[n]) N) ≤
        C * x ^ (-c) * logMass y (fun _ => True) := by
  obtain ⟨c, C, hc, hC, h⟩ := tao_1_19
  refine ⟨c, C, hc, hC, fun x hx y hy => ?_⟩
  have g : ∀ b : ℝ, 1 ≤ b → b ≤ 1.003 → x ≤ x ^ b ∧ x ^ b ≤ x ^ (1.003 : ℝ) := fun b h1 h2 =>
    ⟨by simpa using Real.rpow_le_rpow_of_exponent_le hx h1,
      Real.rpow_le_rpow_of_exponent_le hx h2⟩
  rcases hy with rfl | rfl
  · obtain ⟨a, b⟩ := g 1.001 (by norm_num) (by norm_num); exact h x _ hx a b
  · obtain ⟨a, b⟩ := g (1.001 ^ 2) (by norm_num) (by norm_num); exact h x _ hx a b

end CollatzConjecture.TaoTransfer
