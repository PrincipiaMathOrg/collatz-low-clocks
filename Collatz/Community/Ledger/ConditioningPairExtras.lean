import Collatz.Community.Ledger.ConditioningPairEta
import Collatz.Community.Ledger.ConditioningPairAllSteps

/-!
# ConditioningPairEta extras (part lean-4cf6a88a8ca7, a duplicate of lean-2b06983504a3)

`cond_tv_max`, `mAll`, `mAll_swap`, `even_le`, `odd_le` and `eventually_le_all` are already
landed in `ConditioningPairAllSteps` (bradley). This file adds only what that file lacks:
* `cond_tv_max_sharp`: equality in `cond_tv_max` at `x = a, u = 0, x' = 0, u' = a'`, with both
  sides `1`. `div_max_le_div_min`: `d/max ≤ d/min`.
* `odd_index_form`: the exact odd index form `TV_{2k+1} ≤ q^k TV_1 + C_odd (1 - q^k)`, with
  `C_odd = (e₁ + r₁ e₂)/(1-q)`.
* `even_eventually`, `odd_eventually`, `all_eventually`: the eventual bounds (`C_even + ε`,
  `C_odd + ε`, and `mAll + ε` over all `n`) with **no sign hypothesis on `e₁, e₂`**; the landed
  `eventually_le_all` assumes `e₁, e₂ ≥ 0`.
Rates `r₁, r₂ ≥ 0` and `q = r₁ r₂ < 1` as before.
-/

namespace CollatzConjecture.ConditioningPairExtras

/-- `d / max ≤ d / min`: `cond_tv_max` is at least as strong as the landed `cond_tv`. -/
theorem div_max_le_div_min (d a ap : ℝ) (hd : 0 ≤ d) (ha : 0 < a) (hap : 0 < ap) :
    d / max a ap ≤ d / min a ap := by
  have hmax : 0 < max a ap := lt_max_of_lt_left ha
  have hmin : 0 < min a ap := lt_min ha hap
  rw [div_le_div_iff₀ hmax hmin]
  exact mul_le_mul_of_nonneg_left min_le_max hd

theorem sharp_lhs (a ap : ℝ) (ha : 0 < a) :
    |a / (a + 0) - 0 / (0 + ap)| = 1 := by
  rw [add_zero, zero_div, sub_zero, div_self ha.ne', abs_one]

theorem sharp_d (a ap : ℝ) (ha : 0 < a) (hap : 0 < ap) :
    (|a - 0| + |0 - ap| + |(a + 0) - (0 + ap)|) / 2 = max (a + 0) (0 + ap) := by
  rw [add_zero, zero_add, sub_zero, zero_sub, abs_neg, abs_of_pos ha, abs_of_pos hap]
  rcases le_total a ap with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

/-- Sharpness of `cond_tv_max`: equality at `x = a, u = 0, x' = 0, u' = a'` (both sides `1`). -/
theorem cond_tv_max_sharp (a ap : ℝ) (ha : 0 < a) (hap : 0 < ap) :
    |a / (a + 0) - 0 / (0 + ap)| =
      ((|a - 0| + |0 - ap| + |(a + 0) - (0 + ap)|) / 2) / max (a + 0) (0 + ap) := by
  rw [sharp_lhs a ap ha, sharp_d a ap ha hap,
    div_self (lt_max_of_lt_left (show (0 : ℝ) < a + 0 by linarith)).ne']

/-! ## (b) Odd-index and all-steps forms -/

/-- Exact odd index form: `TV_{2k+1} ≤ q^k TV_1 + C_odd (1 - q^k)`. -/
theorem odd_index_form (TV : ℕ → ℝ) (r1 r2 e1 e2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hq : r1 * r2 < 1)
    (hev : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hod : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2) (k : ℕ) :
    TV (2 * k + 1) ≤ (r1 * r2) ^ k * TV 1 +
      (e1 + r1 * e2) / (1 - r1 * r2) * (1 - (r1 * r2) ^ k) := by
  have hev' : ∀ k, TV (2 * k + 1 + 1) ≤ r2 * TV (2 * k + 1) + e2 := by
    intro k
    have h := hod k
    rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring] at h
    exact h
  have hod' : ∀ k, TV (2 * k + 2 + 1) ≤ r1 * TV (2 * k + 1 + 1) + e1 := by
    intro k
    have h := hev (k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at h
    exact h
  have h := ConditioningPairEta.index_form (fun n => TV (n + 1)) r2 r1 e2 e1 hr2 hr1
    (by rw [mul_comm]; exact hq) hev' hod' k
  rw [mul_comm r2 r1, add_comm (r1 * e2) e1] at h
  exact h

/-- Eventual even bound with no sign hypothesis on `e₁, e₂`. -/
theorem even_eventually (TV : ℕ → ℝ) (r1 r2 e1 e2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hq : r1 * r2 < 1)
    (hev : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hod : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, TV (2 * k) ≤ (r2 * e1 + e2) / (1 - r1 * r2) + ε := by
  set C := (r2 * e1 + e2) / (1 - r1 * r2) with hC
  have hq0 : 0 ≤ r1 * r2 := mul_nonneg hr1 hr2
  have ht : Filter.Tendsto (fun k : ℕ => (r1 * r2) ^ k * (TV 0 - C)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (TV 0 - C)
    rw [zero_mul] at this
    exact this
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨K, fun k hk => ?_⟩
  have hi := ConditioningPairEta.index_form TV r1 r2 e1 e2 hr1 hr2 hq hev hod k
  rw [← hC] at hi
  have hb : (r1 * r2) ^ k * (TV 0 - C) < ε := hK k hk
  nlinarith

/-- Eventual odd bound: `TV_{2k+1} ≤ (e₁ + r₁ e₂)/(1 - q) + ε` eventually. -/
theorem odd_eventually (TV : ℕ → ℝ) (r1 r2 e1 e2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hq : r1 * r2 < 1)
    (hev : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hod : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, TV (2 * k + 1) ≤ (e1 + r1 * e2) / (1 - r1 * r2) + ε := by
  set C := (e1 + r1 * e2) / (1 - r1 * r2) with hC
  have hq0 : 0 ≤ r1 * r2 := mul_nonneg hr1 hr2
  have ht : Filter.Tendsto (fun k : ℕ => (r1 * r2) ^ k * (TV 1 - C)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (TV 1 - C)
    rw [zero_mul] at this
    exact this
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨K, fun k hk => ?_⟩
  have hi := odd_index_form TV r1 r2 e1 e2 hr1 hr2 hq hev hod k
  rw [← hC] at hi
  have hb : (r1 * r2) ^ k * (TV 1 - C) < ε := hK k hk
  nlinarith

/-- All-steps bound: for every `ε > 0`, eventually (over all `n`) `TV_n ≤ mAll + ε`. -/
theorem all_eventually (TV : ℕ → ℝ) (r1 r2 e1 e2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hq : r1 * r2 < 1)
    (hev : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hod : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, TV n ≤ ConditioningPairAllSteps.mAll r1 r2 e1 e2 + ε := by
  obtain ⟨K1, hK1⟩ := even_eventually TV r1 r2 e1 e2 hr1 hr2 hq hev hod ε hε
  obtain ⟨K2, hK2⟩ := odd_eventually TV r1 r2 e1 e2 hr1 hr2 hq hev hod ε hε
  have hCe : (r2 * e1 + e2) / (1 - r1 * r2) ≤ ConditioningPairAllSteps.mAll r1 r2 e1 e2 :=
    ConditioningPairAllSteps.cEven_le_mAll hq
  have hCo : (e1 + r1 * e2) / (1 - r1 * r2) ≤ ConditioningPairAllSteps.mAll r1 r2 e1 e2 :=
    ConditioningPairAllSteps.cOdd_le_mAll hq
  refine ⟨2 * (K1 + K2) + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have hkK : k ≥ K1 := by omega
    have := hK1 k hkK
    rw [hk]
    linarith
  · have hkK : k ≥ K2 := by omega
    have := hK2 k hkK
    rw [hk]
    linarith

end CollatzConjecture.ConditioningPairExtras
