import Mathlib

/-!
# Weighted restricted Cassia sums: recurrences, poles, the `α` phase transition and `ρ_∞`

Parity words (`1` = odd step, `0` = even step) weighted by `q = 3^s` per `1`.

* `W0_rec`, `W0_init`: words avoiding `0^{Z+1}` satisfy
  `a(N+Z+1) = q Σ_{i ≤ Z} a(N+i)` with `a(M) = (1+q)^M` for `M ≤ Z`
  (generating function `S_Z(x)/(1 - q x S_Z(x))`); `W1_rec`, `W1_init`: the dual family avoiding
  `1^{L+1}`, `b(N+L+1) = Σ_{i ≤ L} q^i b(N+L-i)` (generating function `S_L(qx)/(1 - x S_L(qx))`).
* `xS_eq_unique`: the dominant pole (`x S_Z(x) = c`) is unique; `den0`, `den1` are the typical
  odd densities at the pole and `den0_add_den1` is their exact bit-flip symmetry.
* `alpha = log 2 / log 3 = 1/log₂ 3` with `5/8 < α < 12/19` (`alpha_gt`, `alpha_lt`).
* Phase transition: `no00_pole` (`x = φ⁻¹`, ratio `φ/2`, density `(5 + √5)/10`),
  `no00_density_gt_alpha`; `no000_pole` (`x₂ ∈ (0.5436, 0.5437)`, density
  `1/(1 + x₂²(1 + 2x₂)) < 5/8 < α`).
* Unrestricted optimum: `rhoU q = (1+q)/(2q^α)`, `rhoU_strict_min` (strict minimum at
  `q_* = α/β`), `rhoU_opt` (`ρ_∞ = 1/(2 α^α β^β)`), `rhoU_sqrt_three` (`s = 1/2` gives the hosted
  `cassiaRatio = (1 + √3)/(2√2)`), `rhoInf_lt_cassiaRatio`.
* Dual `L = 1`: `no11_density` (`< 1/2 < α` for every tilt), `no11_density_zero`
  (`(5 - √5)/10`), `rho11_pole`, `rho11_bounds`, `rho11_decay`
  (`(1/2)(√3/2)^s < ρ ≤ (1/2)(√3/2)^s + 2^{-(s+1)}`).
* Perron root of the counting matrix `A_Z`: `gwRoot` (unique positive root of
  `3λ^{Z+1} = 1 + ⋯ + λ^Z`), `gwRoot_one = (1 + √13)/6`, `gwRoot_two = 1`,
  `gwRoot_three_bounds`, `gwRoot_strictMono`, `gwRoot_lt` (`< 4/3`), `gwRoot_gap`
  (`4/3 - μ = 1/(3μ^{Z+1})`), `gwRoot_tendsto` (`μ_GW(Z) ↑ 4/3`).

Connection to Collatz: these are the exact weighted counts and decay ratios of the
parity-restricted harmonic (Cassia-type) sums over backward Collatz trees; the phase transition
at density `α` decides whether tilting by `3^s` lowers the ratio.
-/

namespace CollatzConjecture.RestrictedCassiaWeighted

open Finset

/-! ### Weighted word counts -/

/-- All binary words of length `M` (`true` = odd step `1`, `false` = even step `0`). -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | M + 1 => (allWords M).map (List.cons true) ++ (allWords M).map (List.cons false)

/-- Sum of `q ^ (number of ones)` over the length-`M` words satisfying `p`. -/
noncomputable def wsum (p : List Bool → Bool) (q : ℝ) (M : ℕ) : ℝ :=
  ((allWords M).map (fun w => if p w then q ^ w.count true else 0)).sum

theorem wsum_succ (p : List Bool → Bool) (q : ℝ) (M : ℕ) :
    wsum p q (M + 1) = q * wsum (fun w => p (true :: w)) q M + wsum (fun w => p (false :: w)) q M := by
  simp only [wsum, allWords, List.map_append, List.map_map, List.sum_append]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp, List.count_cons_self]
  split_ifs <;> ring

theorem wsum_congr {p p' : List Bool → Bool} (h : ∀ w, p w = p' w) (q : ℝ) (M : ℕ) :
    wsum p q M = wsum p' q M := by
  have : p = p' := funext h
  rw [this]

theorem wsum_false (q : ℝ) (M : ℕ) : wsum (fun _ => false) q M = 0 := by
  simp [wsum]

/-- `avoid0 Z k w`: reading `w` after a run of `k` zeros, no run of `Z + 1` zeros appears. -/
def avoid0 (Z : ℕ) : ℕ → List Bool → Bool
  | _, [] => true
  | _, true :: w => avoid0 Z 0 w
  | k, false :: w => decide (k < Z) && avoid0 Z (k + 1) w

/-- `avoid1 L k w`: reading `w` after a run of `k` ones, no run of `L + 1` ones appears. -/
def avoid1 (L : ℕ) : ℕ → List Bool → Bool
  | _, [] => true
  | _, false :: w => avoid1 L 0 w
  | k, true :: w => decide (k < L) && avoid1 L (k + 1) w

/-- Weighted count of length-`M` words avoiding `0^{Z+1}` (after an initial zero run `k`). -/
noncomputable def W0 (Z k M : ℕ) (q : ℝ) : ℝ := wsum (avoid0 Z k) q M

/-- Weighted count of length-`M` words avoiding `1^{L+1}` (after an initial one run `k`). -/
noncomputable def W1 (L k M : ℕ) (q : ℝ) : ℝ := wsum (avoid1 L k) q M

theorem W0_succ (Z k M : ℕ) (q : ℝ) :
    W0 Z k (M + 1) q = q * W0 Z 0 M q + if k < Z then W0 Z (k + 1) M q else 0 := by
  unfold W0
  rw [wsum_succ]
  congr 1
  split_ifs with h
  · exact wsum_congr (fun w => by simp [avoid0, h]) q M
  · rw [← wsum_false q M]; exact wsum_congr (fun w => by simp [avoid0, h]) q M

theorem W1_succ (L k M : ℕ) (q : ℝ) :
    W1 L k (M + 1) q = (if k < L then q * W1 L (k + 1) M q else 0) + W1 L 0 M q := by
  unfold W1
  rw [wsum_succ]
  congr 1
  split_ifs with h
  · congr 1; exact wsum_congr (fun w => by simp [avoid1, h]) q M
  · rw [wsum_congr (fun w => by simp [avoid1, h] : ∀ w, avoid1 L k (true :: w) = false) q M,
      wsum_false, mul_zero]

theorem W0_unroll (Z N : ℕ) (q : ℝ) : ∀ j k, k + j = Z →
    W0 Z k (N + j + 1) q = q * ∑ i ∈ range (j + 1), W0 Z 0 (N + i) q
  | 0, k, h => by
    rw [W0_succ, ite_eq_right (by omega)]
    simp
  | j + 1, k, h => by
    rw [show N + (j + 1) + 1 = (N + j + 1) + 1 by ring, W0_succ, ite_eq_left (by omega),
      W0_unroll Z N q j (k + 1) (by omega), sum_range_succ _ (j + 1),
      show N + (j + 1) = N + j + 1 by ring]
    ring

/-- **Weighted `(Z+1)`-step recurrence** for words avoiding `0^{Z+1}` (weight `q` per `1`);
equivalently the generating function is `S_Z(x) / (1 - q x S_Z(x))`, `S_Z = 1 + x + ⋯ + x^Z`. -/
theorem W0_rec (Z N : ℕ) (q : ℝ) :
    W0 Z 0 (N + Z + 1) q = q * ∑ i ∈ range (Z + 1), W0 Z 0 (N + i) q :=
  W0_unroll Z N q Z 0 (by omega)

/-- Initial values: below length `Z + 1` nothing is excluded. -/
theorem W0_init (Z : ℕ) (q : ℝ) : ∀ M k, k + M ≤ Z → W0 Z k M q = (1 + q) ^ M
  | 0, k, _ => by simp [W0, wsum, allWords, avoid0]
  | M + 1, k, h => by
    rw [W0_succ, ite_eq_left (by omega), W0_init Z q M 0 (by omega),
      W0_init Z q M (k + 1) (by omega)]
    ring

theorem W1_unroll (L N : ℕ) (q : ℝ) : ∀ j k, k + j = L →
    W1 L k (N + j + 1) q = ∑ i ∈ range (j + 1), q ^ i * W1 L 0 (N + (j - i)) q
  | 0, k, h => by
    rw [W1_succ, ite_eq_right (by omega)]
    simp
  | j + 1, k, h => by
    rw [show N + (j + 1) + 1 = (N + j + 1) + 1 by ring, W1_succ, ite_eq_left (by omega),
      W1_unroll L N q j (k + 1) (by omega), sum_range_succ' _ (j + 1), mul_sum]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, one_mul, pow_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- **Dual weighted recurrence** for words avoiding `1^{L+1}`: generating function
`S_L(q x) / (1 - x S_L(q x))`. -/
theorem W1_rec (L N : ℕ) (q : ℝ) :
    W1 L 0 (N + L + 1) q = ∑ i ∈ range (L + 1), q ^ i * W1 L 0 (N + (L - i)) q :=
  W1_unroll L N q L 0 (by omega)

theorem W1_init (L : ℕ) (q : ℝ) : ∀ M k, k + M ≤ L → W1 L k M q = (1 + q) ^ M
  | 0, k, _ => by simp [W1, wsum, allWords, avoid1]
  | M + 1, k, h => by
    rw [W1_succ, ite_eq_left (by omega), W1_init L q M 0 (by omega),
      W1_init L q M (k + 1) (by omega)]
    ring

/-! ### The exponent `α = 1 / log₂ 3` -/

/-- `α = log 2 / log 3 = 1 / log₂ 3 ≈ 0.630930`, the critical odd density. -/
noncomputable def alpha : ℝ := Real.log 2 / Real.log 3

/-- `β = 1 - α ≈ 0.369070`. -/
noncomputable def beta : ℝ := 1 - alpha

theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

/-- `3^5 < 2^8` gives `α > 5/8`. -/
theorem alpha_gt : 5 / 8 < alpha := by
  unfold alpha
  rw [lt_div_iff₀ log3_pos]
  have h : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- `2^19 < 3^12` gives `α < 12/19`. -/
theorem alpha_lt : alpha < 12 / 19 := by
  unfold alpha
  rw [div_lt_iff₀ log3_pos]
  have h : Real.log ((2 : ℝ) ^ 19) < Real.log ((3 : ℝ) ^ 12) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem alpha_pos : 0 < alpha := by linarith [alpha_gt]

theorem beta_pos : 0 < beta := by unfold beta; linarith [alpha_lt]

theorem three_rpow_alpha : (3 : ℝ) ^ alpha = 2 := by
  rw [Real.rpow_def_of_pos (by norm_num), alpha, mul_div_cancel₀ _ log3_pos.ne',
    Real.exp_log (by norm_num)]

/-- With `q = 3^s` one has `q^α = 2^s`. -/
theorem three_rpow_rpow_alpha (s : ℝ) : ((3 : ℝ) ^ s) ^ alpha = 2 ^ s := by
  rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), three_rpow_alpha]

/-! ### The unrestricted optimum `ρ_∞` -/

/-- The unrestricted harmonic ratio at tilt `q = 3^s`: `2^{-(s+1)} (1 + 3^s) = (1 + q)/(2 q^α)`. -/
noncomputable def rhoU (q : ℝ) : ℝ := (1 + q) / (2 * q ^ alpha)

theorem rhoU_three_rpow (s : ℝ) : rhoU (3 ^ s) = (1 + 3 ^ s) / 2 ^ (s + 1) := by
  rw [rhoU, three_rpow_rpow_alpha, Real.rpow_add_one (by norm_num), mul_comm]

theorem rhoU_pos {q : ℝ} (hq : 0 < q) : 0 < rhoU q := by
  unfold rhoU; positivity

theorem log_rhoU {q : ℝ} (hq : 0 < q) :
    Real.log (rhoU q) = Real.log (1 + q) - Real.log 2 - alpha * Real.log q := by
  unfold rhoU
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hq]
  ring

/-- **`q_* = α/β` is the strict global minimiser of the unrestricted ratio** (weighted AM-GM /
strict concavity of `log`). -/
theorem rhoU_strict_min {q : ℝ} (hq : 0 < q) (hne : q ≠ alpha / beta) :
    rhoU (alpha / beta) < rhoU q := by
  have ha := alpha_pos
  have hb := beta_pos
  have hab : alpha + beta = 1 := by unfold beta; ring
  have hx : q / alpha ≠ 1 / beta := by
    intro h
    apply hne
    field_simp at h ⊢
    linarith
  have key := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr (div_pos hq ha))
    (Set.mem_Ioi.mpr (div_pos one_pos hb)) hx ha hb hab
  simp only [smul_eq_mul] at key
  rw [show alpha * (q / alpha) + beta * (1 / beta) = 1 + q by field_simp; ring,
    Real.log_div hq.ne' ha.ne', Real.log_div one_ne_zero hb.ne', Real.log_one] at key
  rw [← Real.log_lt_log_iff (rhoU_pos (div_pos ha hb)) (rhoU_pos hq), log_rhoU hq,
    log_rhoU (div_pos ha hb), show 1 + alpha / beta = 1 / beta by field_simp; linarith,
    Real.log_div one_ne_zero hb.ne', Real.log_one, Real.log_div ha.ne' hb.ne']
  have hb' : beta * Real.log beta = Real.log beta - alpha * Real.log beta := by
    unfold beta; ring
  nlinarith

theorem rhoU_min {q : ℝ} (hq : 0 < q) : rhoU (alpha / beta) ≤ rhoU q := by
  rcases eq_or_ne q (alpha / beta) with h | h
  · rw [h]
  · exact (rhoU_strict_min hq h).le

/-- **Closed form**: `ρ_∞ = (1 + q_*)/(2 q_*^α) = 1/(2 α^α β^β)`. -/
theorem rhoU_opt : rhoU (alpha / beta) = 1 / (2 * alpha ^ alpha * beta ^ beta) := by
  have ha := alpha_pos
  have hb := beta_pos
  have hsum : beta ^ alpha * beta ^ beta = beta := by
    rw [← Real.rpow_add hb, show alpha + beta = 1 by unfold beta; ring, Real.rpow_one]
  have h1 : (0 : ℝ) < alpha ^ alpha := by positivity
  have h2 : (0 : ℝ) < beta ^ alpha := by positivity
  have h3 : (0 : ℝ) < beta ^ beta := by positivity
  rw [rhoU, Real.div_rpow ha.le hb.le, show 1 + alpha / beta = 1 / beta by
    field_simp; unfold beta; ring]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linear_combination hsum

/-- At `s = 1/2` (`q = √3`) the unrestricted ratio is the hosted `cassiaRatio = (1+√3)/(2√2)`. -/
theorem rhoU_sqrt_three : rhoU (√3) = (1 + √3) / (2 * √2) := by
  have h : (√3) ^ alpha = √2 := by
    rw [Real.sqrt_eq_rpow 3, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), three_rpow_alpha, Real.sqrt_eq_rpow]
  rw [rhoU, h]

theorem alpha_div_beta_ne_sqrt_three : alpha / beta ≠ √3 := by
  intro h
  have hb := beta_pos
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 12 / 7 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have : alpha = √3 * (1 - alpha) := by
    rw [div_eq_iff hb.ne'] at h; unfold beta at h; exact h
  nlinarith [alpha_lt]

/-- **`ρ_∞ < cassiaRatio`**: the unrestricted optimum `1/(2 α^α β^β) ≈ 0.96590655` lies strictly
below the hosted `(1 + √3)/(2√2) ≈ 0.96592583`, because `q_* = α/β ≠ √3`. -/
theorem rhoInf_lt_cassiaRatio : 1 / (2 * alpha ^ alpha * beta ^ beta) < (1 + √3) / (2 * √2) := by
  rw [← rhoU_opt, ← rhoU_sqrt_three]
  exact rhoU_strict_min (by positivity) (alpha_div_beta_ne_sqrt_three).symm

/-! ### Dominant poles and typical odd densities -/

/-- `S_Z(x) = 1 + x + ⋯ + x^Z`. -/
noncomputable def S (Z : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (Z + 1), x ^ i

theorem one_le_S (Z : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ S Z x := by
  unfold S
  rw [sum_range_succ', pow_zero]
  have : 0 ≤ ∑ i ∈ range Z, x ^ (i + 1) := sum_nonneg fun i _ => by positivity
  linarith

theorem xS_strictMono (Z : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : x * S Z x < y * S Z y := by
  have h : S Z x ≤ S Z y := sum_le_sum fun i _ => pow_le_pow_left₀ hx hxy.le i
  calc x * S Z x ≤ x * S Z y := mul_le_mul_of_nonneg_left h hx
    _ < y * S Z y := mul_lt_mul_of_pos_right hxy (by linarith [one_le_S Z (hx.trans hxy.le)])

theorem xS_lt_iff (Z : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * S Z x < y * S Z y ↔ x < y := by
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.mp h').lt_or_eq with h'' | h''
    · exact absurd h (not_lt.mpr (xS_strictMono Z hy h'').le)
    · rw [h''] at h; exact lt_irrefl _ h
  · exact xS_strictMono Z hx

/-- **The dominant pole is well defined**: for every `c > 0` exactly one `x > 0` has
`x S_Z(x) = c` (for the no-`0^{Z+1}` series with weight `q`, `c = 1/q`). -/
theorem xS_eq_unique (Z : ℕ) {c : ℝ} (hc : 0 < c) : ∃! x, 0 < x ∧ x * S Z x = c := by
  have hcont : ContinuousOn (fun x => x * S Z x) (Set.Icc 0 c) := by
    have : Continuous (fun x : ℝ => x * ∑ i ∈ range (Z + 1), x ^ i) :=
      continuous_id.mul (continuous_finsetSum (range (Z + 1)) fun i _ => continuous_pow i)
    exact this.continuousOn
  have h0 : (0 : ℝ) * S Z 0 ≤ c := by rw [zero_mul]; exact hc.le
  have hc' : c ≤ c * S Z c := by nlinarith [one_le_S Z hc.le]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (f := fun x => x * S Z x) hc.le hcont
    (show c ∈ Set.Icc _ _ from ⟨h0, hc'⟩)
  have hx0 : 0 < x := by
    rcases hx.1.lt_or_eq with h | h
    · exact h
    · subst h; simp at hfx; linarith
  refine ⟨x, ⟨hx0, hfx⟩, fun y ⟨hy, hfy⟩ => ?_⟩
  rcases lt_trichotomy y x with h | h | h
  · have := xS_strictMono Z hy.le h; simp only at hfx; linarith
  · exact h
  · have := xS_strictMono Z hx0.le h; simp only at hfx; linarith

/-- Typical density of ones at the pole `x` of the no-`0^{Z+1}` series:
`d = d log(1/x_*) / d log q = S/(S + x S') = Σ x^i / Σ (i+1) x^i`. -/
noncomputable def den0 (Z : ℕ) (x : ℝ) : ℝ :=
  S Z x / ∑ i ∈ range (Z + 1), ((i : ℝ) + 1) * x ^ i

/-- Typical density of ones at the pole of the no-`1^{L+1}` series, as a function of
`y = q x_*`: `d = E/(1+E)`, `E = y S'(y)/S(y)`, i.e. `Σ i y^i / Σ (i+1) y^i`. -/
noncomputable def den1 (L : ℕ) (y : ℝ) : ℝ :=
  (∑ i ∈ range (L + 1), (i : ℝ) * y ^ i) / ∑ i ∈ range (L + 1), ((i : ℝ) + 1) * y ^ i

/-- **Exact symmetry**: `den0 L y + den1 L y = 1` (bit-flip duality of the two families). -/
theorem den0_add_den1 (L : ℕ) {y : ℝ} (hy : 0 ≤ y) : den0 L y + den1 L y = 1 := by
  have hpos : 0 < ∑ i ∈ range (L + 1), ((i : ℝ) + 1) * y ^ i := by
    rw [sum_range_succ']; simp only [CharP.cast_eq_zero, zero_add, pow_zero, one_mul]
    have : 0 ≤ ∑ i ∈ range L, (((i + 1 : ℕ) : ℝ) + 1) * y ^ (i + 1) :=
      sum_nonneg fun i _ => by positivity
    linarith
  rw [den0, den1, S, ← add_div, div_eq_one_iff_eq hpos.ne', ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem inv_gold_eq : Real.goldenRatio⁻¹ = (√5 - 1) / 2 := by
  rw [Real.inv_goldenRatio, Real.goldenConj]; ring

/-- **`Z = 1` (no `00`), `s = 0`**: the pole is `x = φ⁻¹` (`x (1 + x) = 1`), the ratio is
`(1/2)/x = φ/2`, and the typical odd density is `(5 + √5)/10`. -/
theorem no00_pole : Real.goldenRatio⁻¹ * S 1 Real.goldenRatio⁻¹ = 1 ∧
    (1 / 2) / Real.goldenRatio⁻¹ = Real.goldenRatio / 2 ∧
    den0 1 Real.goldenRatio⁻¹ = (5 + √5) / 10 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √5 := by positivity
  refine ⟨?_, by field_simp, ?_⟩
  · rw [inv_gold_eq]; simp [S, sum_range_succ]; linear_combination h5 / 4
  · rw [inv_gold_eq]; simp only [den0, S, sum_range_succ, range_zero, sum_empty]
    norm_num
    rw [div_eq_div_iff (by nlinarith) (by norm_num)]
    linear_combination (-1 : ℝ) * h5

/-- **Phase transition, `Z = 1`**: the no-`00` typical density `(5 + √5)/10` exceeds
`α = 1/log₂ 3`, so the untilted `s = 0` is optimal. -/
theorem no00_density_gt_alpha : alpha < den0 1 Real.goldenRatio⁻¹ := by
  rw [no00_pole.2.2]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have : 5 / 3 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  linarith [alpha_lt]

/-- **`Z = 2` (no `000`), `s = 0`**: the pole `x₂` (root of `x³ + x² + x = 1`) lies in
`(0.5436, 0.5437)`, and the typical odd density is `1/(1 + x₂²(1 + 2x₂)) < 5/8 < α`:
tilting strictly helps. -/
theorem no000_pole {x : ℝ} (hx : 0 < x) (h : x * S 2 x = 1) :
    0.5436 < x ∧ x < 0.5437 ∧ den0 2 x = 1 / (1 + x ^ 2 * (1 + 2 * x)) ∧ den0 2 x < 5 / 8 ∧
      den0 2 x < alpha := by
  have hS : ∀ t : ℝ, t * S 2 t = t + t ^ 2 + t ^ 3 := fun t => by
    simp [S, sum_range_succ]; ring
  have h1 : 0.5436 < x := by
    rw [← xS_lt_iff 2 (by norm_num) hx.le, h, hS]; norm_num
  have h2 : x < 0.5437 := by
    rw [← xS_lt_iff 2 hx.le (by norm_num), h, hS]; norm_num
  have hd : den0 2 x = 1 / (1 + x ^ 2 * (1 + 2 * x)) := by
    rw [hS] at h
    simp only [den0, S, sum_range_succ, range_zero, sum_empty]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * x ^ 2 + x) * h
  have hd' : den0 2 x < 5 / 8 := by
    rw [hd, div_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨h1, h2, hd, hd', hd'.trans alpha_gt⟩

theorem no000_pole_exists : ∃! x, 0 < x ∧ x * S 2 x = 1 := xS_eq_unique 2 one_pos

/-! ### The dual family no-`1^{L+1}`, `L = 1` -/

/-- Dual densities at `L = 1`: `y/(1 + 2y) < 1/2 < α` for every `y ≥ 0`, so no tilt reaches the
critical density; at `s = 0` (`y = φ⁻¹`) it equals `(5 - √5)/10`. -/
theorem no11_density (y : ℝ) (hy : 0 ≤ y) : den1 1 y = y / (1 + 2 * y) ∧ den1 1 y < 1 / 2 := by
  have e : den1 1 y = y / (1 + 2 * y) := by
    simp only [den1, sum_range_succ, range_zero, sum_empty]; norm_num
  refine ⟨e, ?_⟩
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem no11_density_zero : den1 1 Real.goldenRatio⁻¹ = (5 - √5) / 10 := by
  have h := den0_add_den1 1 (inv_nonneg.mpr Real.goldenRatio_pos.le)
  rw [no00_pole.2.2] at h
  linarith

/-- The no-`11` harmonic ratio at tilt `q`: `ρ = 2^{-(s+1)}/x_* = 1/(2 q^α x_*)` where
`q x_*² + x_* = 1`; closed form `(1 + √(1 + 4q))/(4 q^α)`. -/
noncomputable def rho11 (q : ℝ) : ℝ := (1 + √(1 + 4 * q)) / (4 * q ^ alpha)

theorem rho11_pole {q : ℝ} (hq : 0 < q) :
    let x := 2 / (1 + √(1 + 4 * q))
    0 < x ∧ q * x ^ 2 + x = 1 ∧ rho11 q = 1 / (2 * q ^ alpha * x) := by
  intro x
  have hs : √(1 + 4 * q) ^ 2 = 1 + 4 * q := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(1 + 4 * q) := Real.sqrt_nonneg _
  simp only [x, rho11]
  set r := √(1 + 4 * q) with hr
  have hp : (0 : ℝ) < q ^ alpha := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    linear_combination (-(1 : ℝ)) * hs
  · field_simp
    ring

/-- **Two-sided bound for the no-`11` ratio**: `√q/(2q^α) < ρ(q) ≤ (1 + √q)/(2q^α)`. -/
theorem rho11_bounds {q : ℝ} (hq : 0 < q) :
    √q / (2 * q ^ alpha) < rho11 q ∧ rho11 q ≤ (1 + √q) / (2 * q ^ alpha) := by
  have hp : (0 : ℝ) < q ^ alpha := by positivity
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq.le
  have hlo : 2 * √q < √(1 + 4 * q) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  have hhi : √(1 + 4 * q) ≤ 1 + 2 * √q := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, by nlinarith [Real.sqrt_nonneg q]⟩
  unfold rho11
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_nonneg q]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **No-`11` decay in `s`**: `(1/2)(√3/2)^s < ρ_1^{odd}(s) ≤ (1/2)(√3/2)^s + 2^{-(s+1)}`,
so the ratio tends to `0` like `(1/2)(√3/2)^s`. -/
theorem rho11_decay (s : ℝ) :
    (1 / 2) * (√3 / 2) ^ s < rho11 (3 ^ s) ∧
      rho11 (3 ^ s) ≤ (1 / 2) * (√3 / 2) ^ s + 1 / (2 * 2 ^ s) := by
  have hq : (0 : ℝ) < 3 ^ s := by positivity
  have h1 : √((3 : ℝ) ^ s) = √3 ^ s := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have h2 : (√3 / 2) ^ s = √3 ^ s / 2 ^ s := Real.div_rpow (by positivity) (by norm_num) s
  obtain ⟨hlo, hhi⟩ := rho11_bounds hq
  rw [three_rpow_rpow_alpha, h1] at hlo hhi
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  constructor
  · rw [h2]; convert hlo using 1; field_simp
  · rw [h2]; convert hhi using 1; field_simp; ring

/-! ### The Perron root `μ_GW(Z)` of the counting matrix `A_Z` -/

/-- For `λ > 0`: `3λ^{Z+1} = 1 + λ + ⋯ + λ^Z` iff `x = 1/λ` solves `x S_Z(x) = 3`
(the no-`0^{Z+1}` pole at weight `q = 1/3`). -/
theorem gw_iff_inv (Z : ℕ) {l : ℝ} (hl : 0 < l) :
    3 * l ^ (Z + 1) = S Z l ↔ l⁻¹ * S Z l⁻¹ = 3 := by
  have key : l ^ (Z + 1) * (l⁻¹ * S Z l⁻¹) = S Z l := by
    unfold S
    conv_rhs => rw [← sum_range_reflect]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have e : l ^ (Z + 1) = l ^ (Z + 1 - 1 - i) * l ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e, inv_pow]
    field_simp
    ring
  rw [← key]
  constructor
  · intro h
    have hp : l ^ (Z + 1) ≠ 0 := by positivity
    exact (mul_left_cancel₀ hp (by linarith)).symm
  · intro h; rw [h]; ring

/-- For `λ ≠ 1`: `3λ^{Z+1} = 1 + ⋯ + λ^Z` iff `λ^{Z+1}(4 - 3λ) = 1`. -/
theorem gw_iff_alt (Z : ℕ) {l : ℝ} (hl : l ≠ 1) :
    3 * l ^ (Z + 1) = S Z l ↔ l ^ (Z + 1) * (4 - 3 * l) = 1 := by
  have hg : S Z l * (l - 1) = l ^ (Z + 1) - 1 := geom_sum_mul l (Z + 1)
  have hl1 : l - 1 ≠ 0 := sub_ne_zero.mpr hl
  constructor
  · intro h; rw [← h] at hg; linear_combination -hg
  · intro h
    apply mul_right_cancel₀ hl1
    linear_combination -hg - h

/-- The Perron root `μ_GW(Z)`: the unique positive root of `3λ^{Z+1} = 1 + λ + ⋯ + λ^Z`. -/
noncomputable def gwRoot (Z : ℕ) : ℝ := (Classical.choose (xS_eq_unique Z (by norm_num : (0 : ℝ) < 3)))⁻¹

theorem gwRoot_spec (Z : ℕ) : 0 < gwRoot Z ∧ 3 * gwRoot Z ^ (Z + 1) = S Z (gwRoot Z) := by
  obtain ⟨⟨hx, hxS⟩, -⟩ := Classical.choose_spec (xS_eq_unique Z (by norm_num : (0 : ℝ) < 3))
  have hpos : 0 < gwRoot Z := inv_pos.mpr hx
  refine ⟨hpos, (gw_iff_inv Z hpos).mpr ?_⟩
  rw [gwRoot, inv_inv]; exact hxS

theorem gwRoot_unique (Z : ℕ) {l : ℝ} (hl : 0 < l) (h : 3 * l ^ (Z + 1) = S Z l) :
    l = gwRoot Z := by
  obtain ⟨-, huniq⟩ := Classical.choose_spec (xS_eq_unique Z (by norm_num : (0 : ℝ) < 3))
  have := huniq l⁻¹ ⟨inv_pos.mpr hl, (gw_iff_inv Z hl).mp h⟩
  rw [gwRoot, ← this, inv_inv]

/-- `μ_GW(1) = (1 + √13)/6 ≈ 0.7676`. -/
theorem gwRoot_one : gwRoot 1 = (1 + √13) / 6 := by
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  symm
  apply gwRoot_unique 1 (by positivity)
  simp only [S, sum_range_succ, range_zero, sum_empty]
  linear_combination (1 / 12 : ℝ) * h13

/-- `μ_GW(2) = 1` exactly (critical). -/
theorem gwRoot_two : gwRoot 2 = 1 := by
  symm
  apply gwRoot_unique 2 one_pos
  norm_num [S, sum_range_succ]

theorem gwRoot_lt (Z : ℕ) : gwRoot Z < 4 / 3 := by
  obtain ⟨hpos, h⟩ := gwRoot_spec Z
  rcases eq_or_ne (gwRoot Z) 1 with h1 | h1
  · rw [h1]; norm_num
  · have := (gw_iff_alt Z h1).mp h
    by_contra hc
    have : gwRoot Z ^ (Z + 1) * (4 - 3 * gwRoot Z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith

/-- `μ_GW(Z)` is strictly increasing in `Z`. -/
theorem gwRoot_strictMono : StrictMono gwRoot := by
  apply strictMono_nat_of_lt_succ
  intro Z
  obtain ⟨h0, h⟩ := gwRoot_spec Z
  obtain ⟨h0', h'⟩ := gwRoot_spec (Z + 1)
  rw [gw_iff_inv Z h0] at h
  rw [gw_iff_inv (Z + 1) h0'] at h'
  have hS : S (Z + 1) (gwRoot (Z + 1))⁻¹ = S Z (gwRoot (Z + 1))⁻¹ + (gwRoot (Z + 1))⁻¹ ^ (Z + 1) := by
    simp only [S]; rw [sum_range_succ]
  have hlt : (gwRoot (Z + 1))⁻¹ * S Z (gwRoot (Z + 1))⁻¹ < (gwRoot Z)⁻¹ * S Z (gwRoot Z)⁻¹ := by
    rw [h, ← h', hS, mul_add]
    have : 0 < (gwRoot (Z + 1))⁻¹ * (gwRoot (Z + 1))⁻¹ ^ (Z + 1) := by positivity
    linarith
  rw [xS_lt_iff Z (by positivity) (by positivity)] at hlt
  exact (inv_lt_inv₀ h0' h0).mp hlt

theorem one_lt_gwRoot {Z : ℕ} (hZ : 3 ≤ Z) : 1 < gwRoot Z := by
  rw [← gwRoot_two]; exact gwRoot_strictMono (by omega)

/-- `4/3 - μ_GW(Z) = 1/(3 μ_GW(Z)^{Z+1})` for `Z ≠ 2`. -/
theorem gwRoot_gap {Z : ℕ} (hZ : Z ≠ 2) : 4 / 3 - gwRoot Z = 1 / (3 * gwRoot Z ^ (Z + 1)) := by
  obtain ⟨h0, h⟩ := gwRoot_spec Z
  have h1 : gwRoot Z ≠ 1 := by
    intro h1
    rw [h1] at h
    simp [S] at h
    norm_cast at h
    omega
  have := (gw_iff_alt Z h1).mp h
  field_simp
  linear_combination this

/-- **`μ_GW(Z) ↑ 4/3`**, with geometric speed. -/
theorem gwRoot_tendsto : Filter.Tendsto gwRoot Filter.atTop (nhds (4 / 3)) := by
  have h3 := one_lt_gwRoot (le_refl 3)
  have hr : (gwRoot 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h3
  have hlim : Filter.Tendsto (fun Z : ℕ => 4 / 3 - (1 / 3) * (gwRoot 3)⁻¹ ^ (Z + 1))
      Filter.atTop (nhds (4 / 3)) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul (1 / 3)
    simpa using (tendsto_const_nhds (x := (4 / 3 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with Z hZ
    rw [show gwRoot Z = 4 / 3 - (4 / 3 - gwRoot Z) by ring, gwRoot_gap (by omega)]
    have hm : gwRoot 3 ≤ gwRoot Z := gwRoot_strictMono.monotone hZ
    have hg3 : 0 < gwRoot 3 := (gwRoot_spec 3).1
    have hp : gwRoot 3 ^ (Z + 1) ≤ gwRoot Z ^ (Z + 1) := pow_le_pow_left₀ hg3.le hm _
    have hp0 : 0 < 3 * gwRoot 3 ^ (Z + 1) := mul_pos (by norm_num) (pow_pos hg3 _)
    have : 1 / (3 * gwRoot Z ^ (Z + 1)) ≤ 1 / 3 * (gwRoot 3)⁻¹ ^ (Z + 1) := by
      calc 1 / (3 * gwRoot Z ^ (Z + 1)) ≤ 1 / (3 * gwRoot 3 ^ (Z + 1)) :=
            one_div_le_one_div_of_le hp0 (by linarith)
        _ = 1 / 3 * (gwRoot 3)⁻¹ ^ (Z + 1) := by rw [inv_pow]; field_simp
    linarith
  · exact Filter.Eventually.of_forall fun Z => (gwRoot_lt Z).le

/-- `μ_GW(3) ∈ (1.1258, 1.1259)`. -/
theorem gwRoot_three_bounds : 1.1258 < gwRoot 3 ∧ gwRoot 3 < 1.1259 := by
  obtain ⟨h0, h⟩ := gwRoot_spec 3
  rw [gw_iff_inv 3 h0] at h
  have e : ∀ t : ℝ, t * S 3 t = t + t ^ 2 + t ^ 3 + t ^ 4 := fun t => by
    simp [S, sum_range_succ]; ring
  constructor
  · rw [← inv_lt_inv₀ h0 (by norm_num), ← xS_lt_iff 3 (by positivity) (by norm_num), h, e]
    norm_num
  · rw [← inv_lt_inv₀ (by norm_num) h0, ← xS_lt_iff 3 (by norm_num) (by positivity), h, e]
    norm_num

end CollatzConjecture.RestrictedCassiaWeighted
