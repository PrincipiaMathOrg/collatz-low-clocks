import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Tilted survival bound (hart22-L Thm Z(b), all-`i` form of critic-149)

Shortcut map `T` (`T n = n/2` for even `n`, `(3n+1)/2` for odd `n`); `J t n =
shortcutOddCount t n` is the number of odd inputs among the first `t` steps.  For a real tilt
`q` the weight of a start is `w_q(t,n) = (2q)^J (2-2q)^(t-J)`, so that
`R_t(K) = 2^{-K} ∑_{n ∈ [2^K, 2^{K+1})} w_q(t,n)` is hart22-L's tilted moment.

* `growth`: if `H ≤ T^i x` for all `i < t`, then `H^J 2^t T^t x ≤ (3H+1)^J x`.
* `survival_forces_odd`: all-`i` survival `H ≤ T^i m` (`i ≤ t`) with `m < 2H` gives
  `H^J 2^t < 2 (3H+1)^J`, exactly.
* `odd_count_lower`: if moreover `t ≤ 2H`, then `(t-2) log 2 < J log 3`, i.e. `J > p (t-2)`
  with `p = log 2 / log 3`.
* `terras_sum` (Terras): for `t ≤ K`, `∑_{n ∈ [2^K, 2^{K+1})} w_q(t,n) = 2^K`, i.e. `R_t = 1`
  (from the landed fair dyadic moment `sum_shortcutOddCount_pow_dyadic`).
* `tilted_survival_bound` (exponential Chebyshev, any `1/2 ≤ q < 1`, any `H ≥ 0`, `t ≤ 2H`):
  `#{m ∈ [H,2H) : ∀ i ≤ t, H ≤ T^i m} · (2-2q)^t (q/(1-q))^{(t-2) log 2/log 3}
     ≤ ∑_{m ∈ [H,2H)} w_q(t,m)`.
* `tilted_survival_bound_gamma` (`q = p`): `#Surv · c₀ · 2^{γ t} ≤ ∑_{m ∈ [H,2H)} w_p(t,m)` with
  `c₀ = ((1-p)/p)^{2p}` and `γ = 1 + (p log p + (1-p) log (1-p)) / log 2 = 1 - H₂(p)`;
  i.e. `#Surv ≤ c₀⁻¹ 2^{K-γt} R_t` for `H = 2^K`.
* `survival_bound_terras`: for `H = 2^K` and `t ≤ K`, `#Surv · c₀ · 2^{γ t} ≤ 2^K`.
-/

namespace CollatzConjecture.TiltedSurvivalBound

open CollatzConjecture Finset

/-- The tilted weight `(2q)^J (2-2q)^(t-J)` of the start `n`, with `J = shortcutOddCount t n`. -/
noncomputable def w (q : ℝ) (t n : ℕ) : ℝ :=
  (2 * q) ^ shortcutOddCount t n * (2 - 2 * q) ^ (t - shortcutOddCount t n)

theorem w_eq {q : ℝ} (hq1 : q < 1) (t n : ℕ) :
    w q t n = (2 - 2 * q) ^ t * (q / (1 - q)) ^ shortcutOddCount t n := by
  have hJ := shortcutOddCount_le t n
  have h1 : (1 - q) ≠ 0 := by intro h; linarith
  have hr : (2 - 2 * q) * (q / (1 - q)) = 2 * q := by field_simp
  unfold w
  generalize shortcutOddCount t n = J at hJ ⊢
  obtain ⟨k, rfl⟩ : ∃ k, t = k + J := ⟨t - J, by omega⟩
  rw [Nat.add_sub_cancel, pow_add, mul_assoc, ← mul_pow, hr]
  ring

theorem w_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (t n : ℕ) : 0 ≤ w q t n := by
  unfold w
  have : 0 ≤ 2 - 2 * q := by linarith
  positivity

/-- Full dyadic blocks: `∑_{n < 2^t b} w_q(t,n) = b · 2^t`. -/
theorem sum_w_range {q : ℝ} (hq1 : q < 1) (t b : ℕ) :
    ∑ n ∈ range (2 ^ t * b), w q t n = b * 2 ^ t := by
  have h1 : (1 - q) ≠ 0 := by intro h; linarith
  simp_rw [w_eq hq1]
  rw [← mul_sum, sum_shortcutOddCount_pow_dyadic, nsmul_eq_mul]
  have e : 1 + q / (1 - q) = 1 / (1 - q) := by field_simp; ring
  rw [e, show (2 : ℝ) - 2 * q = 2 * (1 - q) by ring, mul_pow, div_pow, one_pow]
  field_simp

/-- **Terras: `R_t = 1` for `t ≤ K`.** -/
theorem terras_sum {q : ℝ} (hq1 : q < 1) {t K : ℕ} (htK : t ≤ K) :
    ∑ n ∈ Ico (2 ^ K) (2 ^ (K + 1)), w q t n = 2 ^ K := by
  have e1 : 2 ^ K = 2 ^ t * 2 ^ (K - t) := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (K + 1) = 2 ^ t * (2 * 2 ^ (K - t)) := by rw [pow_succ, e1]; ring
  have hA := sum_w_range hq1 t (2 ^ (K - t))
  have hB := sum_w_range hq1 t (2 * 2 ^ (K - t))
  rw [← e1] at hA
  rw [← e2] at hB
  rw [sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)), hA, hB]
  have e3 : (2 : ℝ) ^ K = 2 ^ t * 2 ^ (K - t) := by rw [← pow_add]; congr 1; omega
  push_cast
  rw [e3]
  ring

/-- Each odd step from a value `≥ H` multiplies by at most `(3H+1)/(2H)`. -/
theorem growth (H : ℕ) : ∀ t x : ℕ, (∀ i < t, H ≤ shortcutStep^[i] x) →
    H ^ shortcutOddCount t x * 2 ^ t * shortcutStep^[t] x ≤
      (3 * H + 1) ^ shortcutOddCount t x * x
  | 0, x, _ => by
    rw [show shortcutOddCount 0 x = 0 from rfl]; simp
  | t + 1, x, h => by
    have ih := growth H t (shortcutStep x) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have hx : H ≤ x := by simpa using h 0 (by omega)
    rw [shortcutOddCount_succ_mod, Function.iterate_succ_apply]
    set J := shortcutOddCount t (shortcutStep x)
    set y := shortcutStep^[t] (shortcutStep x)
    rcases Nat.even_or_odd x with he | ho
    · rw [Nat.even_iff.mp he, add_zero]
      have e : 2 * shortcutStep x = x :=
        two_mul_shortcutStep_of_mod_two_eq_zero (Nat.even_iff.mp he)
      calc H ^ J * 2 ^ (t + 1) * y = (H ^ J * 2 ^ t * y) * 2 := by ring
        _ ≤ (3 * H + 1) ^ J * shortcutStep x * 2 := Nat.mul_le_mul_right _ ih
        _ = (3 * H + 1) ^ J * x := by rw [mul_assoc, mul_comm (shortcutStep x), e]
    · rw [Nat.odd_iff.mp ho]
      have e : 2 * shortcutStep x = 3 * x + 1 :=
        two_mul_shortcutStep_of_mod_two_eq_one (Nat.odd_iff.mp ho)
      calc H ^ (J + 1) * 2 ^ (t + 1) * y = (H ^ J * 2 ^ t * y) * (2 * H) := by ring
        _ ≤ (3 * H + 1) ^ J * shortcutStep x * (2 * H) := Nat.mul_le_mul_right _ ih
        _ = (3 * H + 1) ^ J * (H * (3 * x + 1)) := by rw [← e]; ring
        _ ≤ (3 * H + 1) ^ J * ((3 * H + 1) * x) :=
            Nat.mul_le_mul_left _ (by nlinarith)
        _ = (3 * H + 1) ^ (J + 1) * x := by ring

/-- **All-`i` survival forces odd steps (exact form).** -/
theorem survival_forces_odd {H t m : ℕ} (hm : m < 2 * H)
    (hs : ∀ i ≤ t, H ≤ shortcutStep^[i] m) :
    H ^ shortcutOddCount t m * 2 ^ t < 2 * (3 * H + 1) ^ shortcutOddCount t m := by
  have hH : 0 < H := by omega
  have g := growth H t m (fun i hi => hs i hi.le)
  have hT := hs t le_rfl
  set J := shortcutOddCount t m
  have hpos : 0 < (3 * H + 1) ^ J := by positivity
  have h1 : H ^ J * 2 ^ t * H ≤ H ^ J * 2 ^ t * shortcutStep^[t] m :=
    Nat.mul_le_mul_left _ hT
  have h2 : (3 * H + 1) ^ J * m < (3 * H + 1) ^ J * (2 * H) :=
    Nat.mul_lt_mul_of_pos_left hm hpos
  have h3 : H ^ J * 2 ^ t * H < 2 * (3 * H + 1) ^ J * H := by
    calc H ^ J * 2 ^ t * H ≤ (3 * H + 1) ^ J * m := h1.trans g
      _ < (3 * H + 1) ^ J * (2 * H) := h2
      _ = 2 * (3 * H + 1) ^ J * H := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

/-- **All-`i` survival forces `J > p (t-2)`**, `p = log 2 / log 3`, when `t ≤ 2H`. -/
theorem odd_count_lower {H t m : ℕ} (hm : m < 2 * H)
    (hs : ∀ i ≤ t, H ≤ shortcutStep^[i] m) (ht : t ≤ 2 * H) :
    ((t : ℝ) - 2) * Real.log 2 < (shortcutOddCount t m : ℝ) * Real.log 3 := by
  have hH : 0 < H := by omega
  have hN := survival_forces_odd hm hs
  set J := shortcutOddCount t m with hJdef
  have hJt : J ≤ t := shortcutOddCount_le t m
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hc : (H : ℝ) ^ J * 2 ^ t < 2 * (3 * H + 1) ^ J := by exact_mod_cast hN
  have hl := Real.log_lt_log (by positivity) hc
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  -- log (3H+1) ≤ log 3 + log H + 1/(3H)
  have hq : Real.log ((3 * H + 1) / (3 * H)) ≤ 1 / (3 * H) := by
    have := Real.log_le_sub_one_of_pos (x := (3 * H + 1) / (3 * H)) (by positivity)
    have e : (3 * (H : ℝ) + 1) / (3 * H) - 1 = 1 / (3 * H) := by field_simp; ring
    linarith
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hHr.ne'] at hq
  have hJr : (J : ℝ) ≤ t := by exact_mod_cast hJt
  have htr : (t : ℝ) ≤ 2 * H := by exact_mod_cast ht
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have hfrac : (J : ℝ) * (1 / (3 * H)) ≤ 2 / 3 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  have hlog2 := Real.log_two_gt_d9
  have hmul : (J : ℝ) * Real.log (3 * H + 1) ≤
      J * (Real.log 3 + Real.log H) + J * (1 / (3 * H)) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hJ0
  nlinarith

/-- **Tilted survival bound (exponential Chebyshev).**  For `1/2 ≤ q < 1` and `t ≤ 2H`, the
number of `m ∈ [H, 2H)` with `T^i m ≥ H` for all `i ≤ t`, times the minimal tilted weight
`(2-2q)^t (q/(1-q))^{p(t-2)}` on `{J ≥ p(t-2)}`, is at most `∑_{m ∈ [H,2H)} w_q(t,m)`. -/
theorem tilted_survival_bound {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) {H t : ℕ}
    (ht : t ≤ 2 * H) :
    (((Ico H (2 * H)).filter (fun m => ∀ i ≤ t, H ≤ shortcutStep^[i] m)).card : ℝ) *
        ((2 - 2 * q) ^ t * (q / (1 - q)) ^ (((t : ℝ) - 2) * Real.log 2 / Real.log 3))
      ≤ ∑ m ∈ Ico H (2 * H), w q t m := by
  set S := (Ico H (2 * H)).filter (fun m => ∀ i ≤ t, H ≤ shortcutStep^[i] m)
  have h1q : 0 < 1 - q := by linarith
  have hr : 1 ≤ q / (1 - q) := by rw [le_div_iff₀ h1q]; linarith
  have hb : 0 ≤ (2 - 2 * q) ^ t := pow_nonneg (by linarith) t
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  calc (S.card : ℝ) * ((2 - 2 * q) ^ t * (q / (1 - q)) ^ (((t : ℝ) - 2) * Real.log 2 /
        Real.log 3)) = ∑ m ∈ S, ((2 - 2 * q) ^ t * (q / (1 - q)) ^ (((t : ℝ) - 2) *
        Real.log 2 / Real.log 3)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S, w q t m := by
        apply sum_le_sum
        intro m hm
        rw [mem_filter, mem_Ico] at hm
        have hl := odd_count_lower hm.1.2 hm.2 ht
        have hj : ((t : ℝ) - 2) * Real.log 2 / Real.log 3 ≤ (shortcutOddCount t m : ℝ) := by
          rw [div_le_iff₀ hlog3]; exact hl.le
        rw [w_eq hq1, ← Real.rpow_natCast (q / (1 - q))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hj) hb
    _ ≤ ∑ m ∈ Ico H (2 * H), w q t m :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun m _ _ => w_nonneg (by linarith) hq1 t m)

/-- `p = 1/log₂ 3`. -/
noncomputable def p : ℝ := Real.log 2 / Real.log 3

/-- `c₀ = ((1-p)/p)^{2p}` (≈ 0.508). -/
noncomputable def c0 : ℝ := ((1 - p) / p) ^ (2 * p)

/-- `γ = 1 - H₂(p)` (≈ 0.0500). -/
noncomputable def gamma : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

theorem p_pos : 0 < p := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem p_lt_one : p < 1 := by
  rw [p, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem half_le_p : 1 / 2 ≤ p := by
  rw [p, le_div_iff₀ (Real.log_pos (by norm_num))]
  have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

/-- The minimal weight at `q = p` is `c₀ 2^{γ t}`. -/
theorem min_weight_eq (t : ℕ) :
    (2 - 2 * p) ^ t * (p / (1 - p)) ^ (((t : ℝ) - 2) * Real.log 2 / Real.log 3) =
      c0 * (2 : ℝ) ^ (gamma * t) := by
  have hp := p_pos
  have hp1 : 0 < 1 - p := by linarith [p_lt_one]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : ((t : ℝ) - 2) * Real.log 2 / Real.log 3 = ((t : ℝ) - 2) * p := by
    rw [p, mul_div_assoc]
  have hb : (0 : ℝ) < 2 - 2 * p := by linarith [p_lt_one]
  have ha : 0 < p / (1 - p) := div_pos hp hp1
  have hc : 0 < c0 := Real.rpow_pos_of_pos (div_pos hp1 hp) _
  have hL : 0 < (2 - 2 * p) ^ t * (p / (1 - p)) ^ (((t : ℝ) - 2) * p) :=
    mul_pos (pow_pos hb _) (Real.rpow_pos_of_pos ha _)
  have hR : 0 < c0 * (2 : ℝ) ^ (gamma * t) := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  rw [hexp]
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr hL) (Set.mem_Ioi.mpr hR) ?_
  rw [Real.log_mul (pow_pos hb _).ne' (Real.rpow_pos_of_pos ha _).ne', Real.log_pow,
    Real.log_rpow ha, Real.log_mul hc.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    c0, Real.log_rpow (div_pos hp1 hp), Real.log_rpow (by norm_num),
    Real.log_div hp.ne' hp1.ne', Real.log_div hp1.ne' hp.ne',
    show (2 : ℝ) - 2 * p = 2 * (1 - p) by ring, Real.log_mul (by norm_num) hp1.ne', gamma]
  field_simp
  ring

/-- **Tilted survival bound, `γ` form** (`q = p`): `#Surv · c₀ · 2^{γ t} ≤ ∑ w_p`. -/
theorem tilted_survival_bound_gamma {H t : ℕ} (ht : t ≤ 2 * H) :
    (((Ico H (2 * H)).filter (fun m => ∀ i ≤ t, H ≤ shortcutStep^[i] m)).card : ℝ) *
        (c0 * (2 : ℝ) ^ (gamma * t)) ≤ ∑ m ∈ Ico H (2 * H), w p t m := by
  rw [← min_weight_eq]
  exact tilted_survival_bound half_le_p p_lt_one ht

/-- **In the Terras range** (`H = 2^K`, `t ≤ K`, where `R_t = 1`): `#Surv · c₀ 2^{γ t} ≤ 2^K`. -/
theorem survival_bound_terras {t K : ℕ} (htK : t ≤ K) :
    (((Ico (2 ^ K) (2 * 2 ^ K)).filter
        (fun m => ∀ i ≤ t, 2 ^ K ≤ shortcutStep^[i] m)).card : ℝ) *
        (c0 * (2 : ℝ) ^ (gamma * t)) ≤ 2 ^ K := by
  have ht : t ≤ 2 * 2 ^ K := by
    have := Nat.lt_two_pow_self (n := K)
    omega
  have h := tilted_survival_bound_gamma ht
  rw [show 2 * 2 ^ K = 2 ^ (K + 1) by ring, terras_sum p_lt_one htK] at h
  rwa [show 2 * 2 ^ K = 2 ^ (K + 1) by ring]

end CollatzConjecture.TiltedSurvivalBound
