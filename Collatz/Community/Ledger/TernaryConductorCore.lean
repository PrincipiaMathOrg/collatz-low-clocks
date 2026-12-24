import Collatz.Community.Ledger.SelectorThreeMergers

/- Ternary conductor tail (lean-8ff705ab8e89), staged arithmetic core.
   Hockey-stick identity and conductor exponent facts. NOT established:
   the 3^(-delta*h)/sqrt(h) mass estimate, application to genuine finite
   chart families, or uniform translated-pattern bounds. Collatz not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.TernaryConductorCore

open Finset

/-- Hockey-stick identity: sum_{j=h}^{N} C(j,h) = C(N+1,h+1). -/
theorem hockey_stick (h N : ℕ) (hN : h ≤ N) :
    ∑ j ∈ Finset.Ico h (N + 1), Nat.choose j h = Nat.choose (N + 1) (h + 1) := by
  induction N with
  | zero =>
    interval_cases h <;> simp
  | succ N ih =>
    by_cases hle : h ≤ N
    · rw [Finset.sum_Ico_succ_top (by omega : h ≤ N + 1), ih hle]
      rw [add_comm]; exact (Nat.choose_succ_succ (N + 1) h).symm
    · have : h = N + 1 := by omega
      subst this
      simp

/-- Range form of hockey-stick. -/
theorem hockey_stick_range (h N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), Nat.choose (j + h) h = Nat.choose (N + h + 1) (h + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : N + 1 + h = N + h + 1 := by omega
    rw [h1]
    rw [add_comm]; exact (Nat.choose_succ_succ (N + h + 1) h).symm

/-- Binomial coefficients are bounded by the full row sum. -/
theorem choose_le_two_pow (N h : ℕ) : Nat.choose N h ≤ 2 ^ N := by
  have h1 : ∑ k ∈ Finset.range (N + 1), Nat.choose N k = 2 ^ N := by
    rw [← Nat.sum_range_choose]
  by_cases hh : h ≤ N
  · calc Nat.choose N h ≤ ∑ k ∈ Finset.range (N + 1), Nat.choose N k :=
        Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ N := h1
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; positivity

/-- Conductor exponent: alpha = log_3 2 satisfies 3^alpha = 2. -/
theorem three_rpow_logb_two : (3 : ℝ) ^ (Real.logb 3 2) = 2 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

theorem logb_three_two_pos : 0 < Real.logb 3 2 := by
  apply Real.logb_pos (by norm_num) (by norm_num)

theorem logb_three_two_lt_one : Real.logb 3 2 < 1 := by
  rw [Real.logb, div_lt_one (Real.log_pos (by norm_num : (1:ℝ) < 3))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Geometric tail bound, abstract form used for conductor tails:
    a summand bounded by C * r^j with r < 1 has tail at most C * r^N/(1-r)
    over any finite window, stated here as the finite geometric sum. -/
theorem geom_sum_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1) N]
  have hpos : (0:ℝ) < 1 - r := by linarith
  have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [heq]
  have hle : r ^ N ≤ 1 := pow_le_one₀ hr0 (le_of_lt hr1)
  have hnum : 1 - r ^ N ≤ 1 := by linarith [pow_nonneg hr0 N]
  gcongr

/-- Entropy exponent delta = 1 - H2(alpha) is below 1, where
    H2(p) = -p log2 p - (1-p) log2 (1-p) is nonnegative on (0,1). -/
theorem entropy_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  have h1 : Real.logb 2 p ≤ 0 := by
    apply Real.logb_nonpos (by norm_num) (le_of_lt hp0) (le_of_lt hp1)
  have h2 : Real.logb 2 (1 - p) ≤ 0 := by
    apply Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
  have t1 : 0 ≤ -p * Real.logb 2 p := by
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp0) h1
    linarith
  have t2 : 0 ≤ -(1 - p) * Real.logb 2 (1 - p) := by
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ 1 - p) h2
    linarith
  linarith

end CollatzConjecture.TernaryConductorCore
