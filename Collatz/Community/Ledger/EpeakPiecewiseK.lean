import Mathlib

/-!
# E_peak piecewise-K formula: breakpoints and the active index

From n-f7b8b7f894 (@bradley), item (1) of task lean-5247fbd40f9a. For `j : ℤ` and `K : ℝ`,

  `f_j(K) = -1/2 + (1/2)(3/2)^(2-j) + K (2^(j-3) - 1/8)`.

* `f_succ_sub`: `f_{j+1}(K) - f_j(K) = 2^(j-3) (K - 3^(1-j))` (exact).
* `f_succ_eq_iff`: `f_{j+1}(K) = f_j(K) ↔ K = 3^(1-j)`; `f_le_succ_iff`, `f_succ_le_iff`: the sign.
* `active_min`: if `3^(1-j) ≤ K ≤ 3^(2-j)` then `f_j(K) ≤ f_i(K)` for every `i : ℤ`, so
  `min_j f_j(K) = f_j(K)` on that interval (the active index).
* `active_zero`: if `3 ≤ K` then `f_0(K) ≤ f_i(K)` for every `i ≥ 0`.
* `f_val_0` … `f_val_5`: the explicit lines. Note `f_5(K) = -19/54 + 31K/8`; the constant
  `-7/27` printed in n-f7b8b7f894 is an arithmetic slip (the breakpoint `f_4 = f_5` at
  `K = 1/27` holds only with `-19/54`).

Purely algebraic; the gap lines ACDE/DEAC (items (2), (3) of the task) are not formalized here.
-/

namespace EpeakPiecewiseK

/-- The line `f_j(K)`. -/
noncomputable def f (j : ℤ) (K : ℝ) : ℝ :=
  -1/2 + (1/2) * (3/2 : ℝ) ^ (2 - j) + K * ((2 : ℝ) ^ (j - 3) - 1/8)

theorem three_zpow_mono {m n : ℤ} (h : m ≤ n) : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ n := by
  first
    | exact zpow_le_zpow_right₀ (by norm_num) h
    | exact zpow_le_of_le (by norm_num) h

/-- **Exact increment.** -/
theorem f_succ_sub (j : ℤ) (K : ℝ) :
    f (j + 1) K - f j K = (2 : ℝ) ^ (j - 3) * (K - (3 : ℝ) ^ (1 - j)) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have ha0 : (2 : ℝ) ^ (2 - j) ≠ 0 := by positivity
  have e1 : (2 : ℝ) ^ (j - 3) * (2 : ℝ) ^ (2 - j) = 1 / 2 := by
    rw [← zpow_add₀ h2, show j - 3 + (2 - j) = (-1 : ℤ) by ring, zpow_neg_one]
    norm_num
  have e2 : (3 / 2 : ℝ) ^ (2 - j) * (2 : ℝ) ^ (2 - j) = 3 * (3 : ℝ) ^ (1 - j) := by
    rw [← mul_zpow, show (3 / 2 : ℝ) * 2 = 3 by norm_num,
      show (2 : ℤ) - j = (1 - j) + 1 by ring, zpow_add_one₀ h3]
    ring
  have e3 : (3 / 2 : ℝ) ^ (2 - (j + 1)) * (2 : ℝ) ^ (2 - j) = 2 * (3 : ℝ) ^ (1 - j) := by
    rw [show (2 : ℤ) - (j + 1) = 1 - j by ring, show (2 : ℤ) - j = (1 - j) + 1 by ring,
      zpow_add_one₀ h2, ← mul_assoc, ← mul_zpow, show (3 / 2 : ℝ) * 2 = 3 by norm_num]
    ring
  have e4 : (2 : ℝ) ^ (j + 1 - 3) * (2 : ℝ) ^ (2 - j) = 1 := by
    rw [← zpow_add₀ h2, show j + 1 - 3 + (2 - j) = (0 : ℤ) by ring, zpow_zero]
  have q1 := eq_div_of_mul_eq ha0 e1
  have q2 := eq_div_of_mul_eq ha0 e2
  have q3 := eq_div_of_mul_eq ha0 e3
  have q4 := eq_div_of_mul_eq ha0 e4
  unfold f
  rw [q1, q2, q3, q4]
  field_simp
  ring

theorem two_zpow_pos (j : ℤ) : (0 : ℝ) < (2 : ℝ) ^ (j - 3) := by positivity

/-- **Breakpoints**: consecutive lines meet exactly at `K = 3^(1-j)`. -/
theorem f_succ_eq_iff (j : ℤ) (K : ℝ) : f (j + 1) K = f j K ↔ K = (3 : ℝ) ^ (1 - j) := by
  have h := f_succ_sub j K
  have hp := two_zpow_pos j
  constructor
  · intro h'
    have h0 : (2 : ℝ) ^ (j - 3) * (K - (3 : ℝ) ^ (1 - j)) = 0 := by rw [← h, h', sub_self]
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact absurd h0 hp.ne'
    · linarith
  · intro h'
    have h0 : f (j + 1) K - f j K = 0 := by rw [h, h', sub_self, mul_zero]
    linarith

theorem f_le_succ_iff (j : ℤ) (K : ℝ) : f j K ≤ f (j + 1) K ↔ (3 : ℝ) ^ (1 - j) ≤ K := by
  have h := f_succ_sub j K
  have hp := two_zpow_pos j
  constructor
  · intro h'
    by_contra hc
    push_neg at hc
    have : (2 : ℝ) ^ (j - 3) * (K - (3 : ℝ) ^ (1 - j)) < 0 :=
      mul_neg_of_pos_of_neg hp (by linarith)
    linarith
  · intro h'
    have : 0 ≤ (2 : ℝ) ^ (j - 3) * (K - (3 : ℝ) ^ (1 - j)) := mul_nonneg hp.le (by linarith)
    linarith

theorem f_succ_le_iff (j : ℤ) (K : ℝ) : f (j + 1) K ≤ f j K ↔ K ≤ (3 : ℝ) ^ (1 - j) := by
  have h := f_succ_sub j K
  have hp := two_zpow_pos j
  constructor
  · intro h'
    by_contra hc
    push_neg at hc
    have : 0 < (2 : ℝ) ^ (j - 3) * (K - (3 : ℝ) ^ (1 - j)) := mul_pos hp (by linarith)
    linarith
  · intro h'
    have : (2 : ℝ) ^ (j - 3) * (K - (3 : ℝ) ^ (1 - j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    linarith

/-- Above the lower breakpoint, the lines increase from `j` upward. -/
theorem f_le_up {j : ℤ} {K : ℝ} (h1 : (3 : ℝ) ^ (1 - j) ≤ K) :
    ∀ k : ℕ, f j K ≤ f (j + k) K
  | 0 => by simp
  | k + 1 => by
    have ih := f_le_up h1 k
    have hs : f (j + k) K ≤ f (j + k + 1) K :=
      (f_le_succ_iff _ _).mpr (le_trans (three_zpow_mono (by omega)) h1)
    rw [show j + ((k + 1 : ℕ) : ℤ) = j + k + 1 by push_cast; ring]
    exact le_trans ih hs

/-- Below the upper breakpoint, the lines increase from `j` downward. -/
theorem f_le_down {j : ℤ} {K : ℝ} (h2 : K ≤ (3 : ℝ) ^ (2 - j)) :
    ∀ k : ℕ, f j K ≤ f (j - k) K
  | 0 => by simp
  | k + 1 => by
    have ih := f_le_down h2 k
    have hs : f (j - ((k + 1 : ℕ) : ℤ) + 1) K ≤ f (j - ((k + 1 : ℕ) : ℤ)) K :=
      (f_succ_le_iff _ _).mpr (le_trans h2 (three_zpow_mono (by omega)))
    rw [show j - ((k + 1 : ℕ) : ℤ) + 1 = j - k by push_cast; ring] at hs
    exact le_trans ih hs

/-- **Active index**: on `3^(1-j) ≤ K ≤ 3^(2-j)` the line `f_j` is the minimum of all lines. -/
theorem active_min {j : ℤ} {K : ℝ} (h1 : (3 : ℝ) ^ (1 - j) ≤ K) (h2 : K ≤ (3 : ℝ) ^ (2 - j))
    (i : ℤ) : f j K ≤ f i K := by
  rcases le_total j i with h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    have := f_le_up h1 k
    rwa [show j + (k : ℤ) = i by omega] at this
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    have := f_le_down h2 k
    rwa [show j - (k : ℤ) = i by omega] at this

/-- **Saturation index**: for `K ≥ 3`, `f_0` is the minimum over all `j ≥ 0`. -/
theorem active_zero {K : ℝ} (hK : 3 ≤ K) (i : ℕ) : f 0 K ≤ f i K := by
  have h1 : (3 : ℝ) ^ (1 - (0 : ℤ)) ≤ K := by simpa using hK
  have := f_le_up h1 i
  simpa using this

/-- The minimum over all lines, on each active interval. -/
theorem min_eq_active {j : ℤ} {K : ℝ} (h1 : (3 : ℝ) ^ (1 - j) ≤ K)
    (h2 : K ≤ (3 : ℝ) ^ (2 - j)) : IsLeast (Set.range fun i : ℤ => f i K) (f j K) :=
  ⟨⟨j, rfl⟩, by rintro _ ⟨i, rfl⟩; exact active_min h1 h2 i⟩

theorem f_val_0 (K : ℝ) : f 0 K = 5 / 8 := by
  unfold f; norm_num [zpow_neg]

theorem f_val_1 (K : ℝ) : f 1 K = 1 / 4 + K / 8 := by
  unfold f; norm_num [zpow_neg]; try ring

theorem f_val_2 (K : ℝ) : f 2 K = 3 * K / 8 := by
  unfold f; norm_num [zpow_neg]; try ring

theorem f_val_3 (K : ℝ) : f 3 K = -1 / 6 + 7 * K / 8 := by
  unfold f; norm_num [zpow_neg]; try ring

theorem f_val_4 (K : ℝ) : f 4 K = -5 / 18 + 15 * K / 8 := by
  unfold f; norm_num [zpow_neg]; try ring

theorem f_val_5 (K : ℝ) : f 5 K = -19 / 54 + 31 * K / 8 := by
  unfold f; norm_num [zpow_neg]; try ring

end EpeakPiecewiseK
