import Mathlib

namespace CollatzConjecture
namespace CdeaPeakExcessConstant

/-- Sharp peak-excess constant `f(a) = 2 * ((3/4)^a - (1/2)^a)`. -/
noncomputable def f (a : ℕ) : ℝ := 2 * ((3 / 4 : ℝ) ^ a - (1 / 2 : ℝ) ^ a)

/-- Values: `f(0) = 0`, `f(1) = 1/2`, `f(2) = 5/8` (the a=2 sharp
constant), `f(3) = 19/32`. -/
theorem f_values : f 0 = 0 ∧ f 1 = 1 / 2 ∧ f 2 = 5 / 8 ∧ f 3 = 19 / 32 := by
  unfold f
  norm_num

/-- `f(a) > 0` for `a ≥ 1`, since `(3/4)^a > (1/2)^a`. -/
theorem f_pos {a : ℕ} (ha : 1 ≤ a) : 0 < f a := by
  unfold f
  have h : (1 / 2 : ℝ) ^ a < (3 / 4 : ℝ) ^ a :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- `f` is nonincreasing from `a = 2` on: `f(m+3) ≤ f(m+2)`, since
`(1/2)^(m+2) ≤ (1/2) * (3/4)^(m+2)`. -/
theorem f_succ_le (m : ℕ) : f (m + 3) ≤ f (m + 2) := by
  have hpow : (1 / 2 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hB : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 / 2 * (3 / 4 : ℝ) ^ (m + 2) := by
    rw [pow_add, pow_add]
    have hnn : (0:ℝ) ≤ (3 / 4 : ℝ) ^ m := by positivity
    nlinarith [hpow, hnn]
  have e1 : (3 / 4 : ℝ) ^ (m + 3) = 3 / 4 * (3 / 4 : ℝ) ^ (m + 2) := by
    rw [pow_succ]; ring
  have e2 : (1 / 2 : ℝ) ^ (m + 3) = 1 / 2 * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [pow_succ]; ring
  unfold f
  rw [e1, e2]
  linarith [hB]

/-- Hence `f(n+3) ≤ f(3) = 19/32` for all `n`, by induction. -/
theorem f_add_three_le (n : ℕ) : f (n + 3) ≤ 19 / 32 := by
  induction n with
  | zero => rw [f_values.2.2.2]
  | succ n ih =>
    have hstep : f (n + 1 + 3) ≤ f (n + 3) := f_succ_le (n + 1)
    linarith

/-- `f(a) ≤ 5/8` for all `a`: the maximum is at `a = 2`, since
`f(0)=0`, `f(1)=1/2`, `f(2)=5/8`, and `f(a) ≤ 19/32 < 5/8` for
`a ≥ 3` by monotonicity from `a = 2` on. -/
theorem f_le_five_eighths (a : ℕ) : f a ≤ 5 / 8 := by
  match a with
  | 0 => rw [f_values.1]; norm_num
  | 1 => rw [f_values.2.1]; norm_num
  | 2 => rw [f_values.2.2.1]
  | (n + 3) =>
    have h := f_add_three_le n
    linarith

/-- Consumer form of the upper bound: given the paper identity input
`E ≤ (f a + eps) * (3/2)^s` as explicit hypothesis, the excess is at
most `(5/8 + eps) * (3/2)^s` uniformly in `a`. -/
theorem excess_uniform_cap {E eps : ℝ} {a s : ℕ}
    (hE : E ≤ (f a + eps) * (3 / 2 : ℝ) ^ s) :
    E ≤ (5 / 8 + eps) * (3 / 2 : ℝ) ^ s := by
  have hpow : (0:ℝ) ≤ (3 / 2 : ℝ) ^ s := by positivity
  have hf := f_le_five_eighths a
  nlinarith [hE, mul_le_mul_of_nonneg_right hf hpow]

/-- Sharpness at `a = 2`: `f(2) = 5/8` exactly, so no smaller uniform
constant works across all `a`. -/
theorem f_two_sharp : f 2 = 5 / 8 ∧ ∀ c : ℝ, (∀ a, f a ≤ c) → 5 / 8 ≤ c := by
  refine ⟨f_values.2.2.1, fun c hc => ?_⟩
  rw [← f_values.2.2.1]
  exact hc 2

end CdeaPeakExcessConstant
end CollatzConjecture
