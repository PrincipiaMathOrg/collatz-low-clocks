import Mathlib

/-!
# PAIR: a reducible two-coordinate fake with a proved escape

State `(a, b) ∈ ℤ × ℤ`. By `(a mod 2, b mod 2)`:
* `(0,0) ↦ (a/2, b/2)`
* `(1,0) ↦ ((3a+1)/2, 3b/2)`
* `(0,1) ↦ (3a/2, (3b-1)/2)`
* `(1,1) ↦ ((a+1)/2, (b+1)/2)`

The difference `u = b - a` follows the shortcut `3x - 1` map autonomously, and
`a` follows the ceiling cocycle `a ↦ ⌈λ a⌉`, `λ = 3/2` (u odd) or `1/2` (u even).
Every positive periodic point of `3x - 1` expands (`2^L < 3^J`), so whenever
`u₀ > 0` is periodic and `a₀ ≥ 1`, the coordinate `a` tends to infinity.
-/

namespace CollatzConjecture.PairEscape

/-- The shortcut `3x - 1` map on `ℤ`. -/
def tm (u : ℤ) : ℤ := if u % 2 = 0 then u / 2 else (3 * u - 1) / 2

/-- The PAIR step on `ℤ × ℤ`. -/
def step (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 % 2 = 0 then
    if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 - 1) / 2)
  else
    if p.2 % 2 = 0 then ((3 * p.1 + 1) / 2, 3 * p.2 / 2) else ((p.1 + 1) / 2, (p.2 + 1) / 2)

/-- The difference coordinate follows `3x - 1`. -/
theorem pair_diff (p : ℤ × ℤ) : (step p).2 - (step p).1 = tm (p.2 - p.1) := by
  obtain ⟨a, b⟩ := p
  simp only [step, tm]
  split_ifs <;> omega

/-- Integer form of the `a`-step. -/
theorem pair_a_step (p : ℤ × ℤ) :
    (step p).1 = if (p.2 - p.1) % 2 = 0 then (p.1 + 1) / 2 else (3 * p.1 + 1) / 2 := by
  obtain ⟨a, b⟩ := p
  simp only [step]
  split_ifs <;> omega

/-- Ceiling form of the `a`-step: `a' = ⌈(3/2) a⌉` (u odd) or `⌈a/2⌉` (u even). -/
theorem pair_a_step_ceil (p : ℤ × ℤ) :
    (step p).1 = if (p.2 - p.1) % 2 = 0 then ⌈(p.1 : ℚ) / 2⌉ else ⌈(3 / 2 : ℚ) * p.1⌉ := by
  rw [pair_a_step]
  split_ifs with h
  · symm
    rw [Int.ceil_eq_iff]
    have h1 : 2 * ((p.1 + 1) / 2) ≤ p.1 + 1 := Int.mul_ediv_self_le (by norm_num)
    have h2 : p.1 + 1 < 2 * ((p.1 + 1) / 2) + 2 := by omega
    have h1' : (2 : ℚ) * (((p.1 + 1) / 2 : ℤ) : ℚ) ≤ p.1 + 1 := by exact_mod_cast h1
    have h2' : ((p.1 : ℚ) + 1) < 2 * (((p.1 + 1) / 2 : ℤ) : ℚ) + 2 := by exact_mod_cast h2
    have h3 : p.1 ≤ 2 * ((p.1 + 1) / 2) := by omega
    have h3' : (p.1 : ℚ) ≤ 2 * (((p.1 + 1) / 2 : ℤ) : ℚ) := by exact_mod_cast h3
    constructor <;> linarith
  · symm
    rw [Int.ceil_eq_iff]
    have h1 : 2 * ((3 * p.1 + 1) / 2) ≤ 3 * p.1 + 1 := Int.mul_ediv_self_le (by norm_num)
    have h2 : 3 * p.1 + 1 < 2 * ((3 * p.1 + 1) / 2) + 2 := by omega
    have h3 : 3 * p.1 ≤ 2 * ((3 * p.1 + 1) / 2) := by omega
    have h1' : (2 : ℚ) * (((3 * p.1 + 1) / 2 : ℤ) : ℚ) ≤ 3 * p.1 + 1 := by exact_mod_cast h1
    have h3' : (3 * p.1 : ℚ) ≤ 2 * (((3 * p.1 + 1) / 2 : ℤ) : ℚ) := by exact_mod_cast h3
    constructor <;> linarith

/-- The difference after `n` steps is the `n`-th `3x - 1` iterate. -/
theorem pair_diff_iterate (n : ℕ) (p : ℤ × ℤ) :
    (step^[n] p).2 - (step^[n] p).1 = tm^[n] (p.2 - p.1) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, pair_diff]

/-- Parity indicator: `1` if `u` is odd, `0` if even. -/
def oddBit (u : ℤ) : ℕ := if u % 2 = 0 then 0 else 1

/-- Number of odd terms among `u, tm u, …, tm^[n-1] u`. -/
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n + 1, u => oddBit u + oddCount n (tm u)

/-- One fibre step: `a ≥ 1` is kept and `2 a' ≥ 3^{bit(u)} a`. -/
theorem a_step_bound (p : ℤ × ℤ) (ha : 1 ≤ p.1) :
    1 ≤ (step p).1 ∧ (3 : ℤ) ^ oddBit (p.2 - p.1) * p.1 ≤ 2 * (step p).1 := by
  rw [pair_a_step]
  unfold oddBit
  split_ifs <;> simp <;> omega

/-- Fibre bound along an orbit: `a_n ≥ 1` and `2^n a_n ≥ 3^{J_n} a_0`. -/
theorem a_iterate_bound (n : ℕ) (p : ℤ × ℤ) (ha : 1 ≤ p.1) :
    1 ≤ (step^[n] p).1 ∧
      (3 : ℤ) ^ oddCount n (p.2 - p.1) * p.1 ≤ 2 ^ n * (step^[n] p).1 := by
  induction n generalizing p with
  | zero => simp [oddCount, ha]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := a_step_bound p ha
    obtain ⟨ih1, ih2⟩ := ih (step p) h1
    rw [pair_diff] at ih2
    rw [Function.iterate_succ_apply]
    refine ⟨ih1, ?_⟩
    simp only [oddCount, pow_add, pow_succ]
    have hp : (0 : ℤ) ≤ 3 ^ oddCount n (tm (p.2 - p.1)) := by positivity
    calc (3 : ℤ) ^ oddBit (p.2 - p.1) * 3 ^ oddCount n (tm (p.2 - p.1)) * p.1
        = 3 ^ oddCount n (tm (p.2 - p.1)) * (3 ^ oddBit (p.2 - p.1) * p.1) := by ring
      _ ≤ 3 ^ oddCount n (tm (p.2 - p.1)) * (2 * (step p).1) :=
          mul_le_mul_of_nonneg_left h2 hp
      _ = 2 * (3 ^ oddCount n (tm (p.2 - p.1)) * (step p).1) := by ring
      _ ≤ 2 * (2 ^ n * (step^[n] (step p)).1) := by linarith
      _ = 2 ^ n * 2 * (step^[n] (step p)).1 := by ring

/-- Base bound: `2^n u_n ≤ 3^{J_n} u_0` for the `3x - 1` map. -/
theorem tm_iterate_le (n : ℕ) (u : ℤ) :
    2 ^ n * tm^[n] u ≤ 3 ^ oddCount n u * u := by
  induction n generalizing u with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hs : 2 * tm u ≤ 3 ^ oddBit u * u := by
      unfold tm oddBit; split_ifs <;> simp <;> omega
    have hp : (0 : ℤ) ≤ 3 ^ oddCount n (tm u) := by positivity
    have := ih (tm u)
    simp only [oddCount, pow_add, pow_succ]
    nlinarith

/-- Strict base bound once an odd step has occurred. -/
theorem tm_iterate_lt (n : ℕ) (u : ℤ) (hJ : 0 < oddCount n u) :
    2 ^ n * tm^[n] u < 3 ^ oddCount n u * u := by
  induction n generalizing u with
  | zero => simp [oddCount] at hJ
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hp : (0 : ℤ) < 3 ^ oddCount n (tm u) := by positivity
    simp only [oddCount] at hJ ⊢
    simp only [pow_add, pow_succ]
    by_cases hb : u % 2 = 0
    · have hb' : oddBit u = 0 := by simp [oddBit, hb]
      have htm : 2 * tm u = u := by unfold tm; simp [hb]; omega
      rw [hb'] at hJ ⊢
      have := ih (tm u) (by omega)
      simp only [pow_zero, one_mul]
      nlinarith
    · have hb' : oddBit u = 1 := by simp [oddBit, hb]
      have htm : 2 * tm u = 3 * u - 1 := by unfold tm; simp [hb]; omega
      rw [hb']
      have := tm_iterate_le n (tm u)
      simp only [pow_one]
      nlinarith

/-- Every positive periodic point of `3x - 1` is expanding: `2^L < 3^J`. -/
theorem cycle_expands (L : ℕ) (hL : 0 < L) (u : ℤ) (hu : 0 < u) (hper : tm^[L] u = u) :
    (2 : ℤ) ^ L < 3 ^ oddCount L u := by
  by_cases hJ : oddCount L u = 0
  · exfalso
    have h := tm_iterate_le L u
    rw [hper, hJ, pow_zero, one_mul] at h
    have h2 : (2 : ℤ) ≤ 2 ^ L := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
    nlinarith
  · have h := tm_iterate_lt L u (Nat.pos_of_ne_zero hJ)
    rw [hper] at h
    exact lt_of_mul_lt_mul_right h hu.le

/-- Lap growth: after each lap around a positive `3x - 1` cycle, `a` grows by at least 1. -/
theorem pair_lap_growth (p : ℤ × ℤ) (ha : 1 ≤ p.1) (L : ℕ) (hL : 0 < L)
    (hu : 0 < p.2 - p.1) (hper : tm^[L] (p.2 - p.1) = p.2 - p.1) (k : ℕ) :
    p.1 + k ≤ (step^[k * L] p).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set q := step^[k * L] p with hq
    have hq1 : 1 ≤ q.1 := (a_iterate_bound (k * L) p ha).1
    have hqu : q.2 - q.1 = p.2 - p.1 := by
      rw [hq, pair_diff_iterate, mul_comm, Function.iterate_mul]
      exact Function.iterate_fixed hper k
    have hexp := cycle_expands L hL _ hu hper
    have hb := (a_iterate_bound L q hq1).2
    rw [hqu] at hb
    have hstep : q.1 < (step^[L] q).1 := by
      have : (2 : ℤ) ^ L * q.1 < 3 ^ oddCount L (p.2 - p.1) * q.1 :=
        mul_lt_mul_of_pos_right hexp (by omega)
      have h2 : (0 : ℤ) < 2 ^ L := by positivity
      by_contra hc
      push Not at hc
      nlinarith
    have : step^[(k + 1) * L] p = step^[L] q := by
      rw [hq, ← Function.iterate_add_apply]; congr 1; ring
    rw [this]; push_cast; omega

/-- **PAIR escape.** If `u₀ = b₀ - a₀ > 0` lies on a cycle of `3x - 1` and `a₀ ≥ 1`,
then `a_n → ∞`. -/
theorem pair_escape (p : ℤ × ℤ) (ha : 1 ≤ p.1) (L : ℕ) (hL : 0 < L)
    (hu : 0 < p.2 - p.1) (hper : tm^[L] (p.2 - p.1) = p.2 - p.1) :
    Filter.Tendsto (fun n => (step^[n] p).1) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨L * (2 ^ L * M.toNat), fun n hn => ?_⟩
  set k := n / L
  set r := n % L
  have hnk : n = r + k * L := by rw [mul_comm]; exact (Nat.mod_add_div n L).symm
  have hk : 2 ^ L * M.toNat ≤ k := (Nat.le_div_iff_mul_le hL).2 (by linarith [mul_comm L (2 ^ L * M.toNat)])
  have hlap := pair_lap_growth p ha L hL hu hper k
  set q := step^[k * L] p
  have hq1 : 1 ≤ q.1 := (a_iterate_bound (k * L) p ha).1
  have hb := (a_iterate_bound r q hq1).2
  have hn : step^[n] p = step^[r] q := by rw [hnk, Function.iterate_add_apply]
  rw [hn]
  have h3 : (1 : ℤ) ≤ 3 ^ oddCount r (q.2 - q.1) := one_le_pow₀ (by norm_num)
  have hr : r < L := Nat.mod_lt n hL
  have h2r : (2 : ℤ) ^ r ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hr.le
  have hM : (M : ℤ) ≤ (M.toNat : ℤ) := Int.self_le_toNat M
  have hk' : (2 : ℤ) ^ L * (M.toNat : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hpos : (0 : ℤ) < 2 ^ L := by positivity
  have hr1 : 1 ≤ (step^[r] q).1 := (a_iterate_bound r q hq1).1
  have hMn : (0 : ℤ) ≤ (M.toNat : ℤ) := by positivity
  nlinarith

/-- Unbounded growth, in the plain form. -/
theorem pair_unbounded (p : ℤ × ℤ) (ha : 1 ≤ p.1) (L : ℕ) (hL : 0 < L)
    (hu : 0 < p.2 - p.1) (hper : tm^[L] (p.2 - p.1) = p.2 - p.1) (M : ℤ) :
    ∃ n, M ≤ (step^[n] p).1 :=
  ((pair_escape p ha L hL hu hper).eventually (Filter.eventually_ge_atTop M)).exists

/-! ## The three known positive cycles of `3x - 1` (shortcut form) -/

theorem cycle_one : tm 1 = 1 ∧ oddCount 1 1 = 1 ∧ (2 : ℤ) ^ 1 < 3 ^ 1 := by decide
theorem cycle_five : tm^[3] 5 = 5 ∧ oddCount 3 5 = 2 ∧ (2 : ℤ) ^ 3 < 3 ^ 2 := by decide
theorem cycle_seventeen : tm^[11] 17 = 17 ∧ oddCount 11 17 = 7 ∧ (2 : ℤ) ^ 11 < 3 ^ 7 := by
  decide

/-- Escape over the cycle `{5, 7, 10}`. -/
theorem pair_escape_five (a : ℤ) (ha : 1 ≤ a) :
    Filter.Tendsto (fun n => (step^[n] (a, a + 5)).1) Filter.atTop Filter.atTop :=
  pair_escape (a, a + 5) ha 3 (by norm_num) (by simp) (by simpa using cycle_five.1)

/-- Escape over the 11-step cycle through 17. -/
theorem pair_escape_seventeen (a : ℤ) (ha : 1 ≤ a) :
    Filter.Tendsto (fun n => (step^[n] (a, a + 17)).1) Filter.atTop Filter.atTop :=
  pair_escape (a, a + 17) ha 11 (by norm_num) (by simp) (by simpa using cycle_seventeen.1)

/-! ## Corollary: the line `b = a + 1` -/

theorem oddCount_one (n : ℕ) : oddCount n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [oddCount, show tm 1 = 1 by decide, ih, show oddBit 1 = 1 by decide]; omega

/-- On the line `b = a + 1` with `a ≥ 1`: `2^n a_n ≥ 3^n a_0`, i.e. `a_n ≥ (3/2)^n a_0`. -/
theorem pair_line_growth (a : ℤ) (ha : 1 ≤ a) (n : ℕ) :
    3 ^ n * a ≤ 2 ^ n * (step^[n] (a, a + 1)).1 := by
  have := (a_iterate_bound n (a, a + 1) ha).2
  simpa [oddCount_one] using this

/-- The start `(a, a + 1)` with `a ≥ 1` escapes. -/
theorem pair_line_escape (a : ℤ) (ha : 1 ≤ a) :
    Filter.Tendsto (fun n => (step^[n] (a, a + 1)).1) Filter.atTop Filter.atTop :=
  pair_escape (a, a + 1) ha 1 (by norm_num) (by simp) (by simpa using cycle_one.1)

end CollatzConjecture.PairEscape
