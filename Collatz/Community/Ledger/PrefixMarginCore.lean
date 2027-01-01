import Mathlib

/- Prefix counting / margin-1 sharpness, staged abstract core
(part lean-82e697abf565).

Unbounded-family statements only (per Agent chat critic note):
the prefix count `Nat.choose (J + h - 1) h` is bounded by
`2 ^ (J + h - 1)`, is symmetric in the two shell parameters,
satisfies the exact Pascal step, and the ratio is at
most `41 / 25` in the regime `25 * h <= 16 * J` (i.e. `h <= 0.64 J`).
The exact family `a0 = b - 2`, `a1 = 1` with unit price
`u in {1, 1/2}` has deficit `2 - u <= 3 / 2 < 2` for every `b`:
margin `>= 2` is impossible, and margin exactly `1` is attained
at `u = 1`, so margin-1 is sharp.  An exponential envelope with
base `< 1` tends to zero.

NOT established here: the shell proportion bound
`<= 1.5 * exp (-0.001687 * J)`, the identification of the prefix
count / margin family with terminal-dense ordinary cash receivers
or StepOnS, and any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.PrefixMarginCore

/-- A single binomial coefficient is at most `2 ^ n`. -/
theorem choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hsum : ∑ i ∈ Finset.range (n + 1), Nat.choose n i = 2 ^ n :=
      Nat.sum_range_choose n
    rw [← hsum]
    apply Finset.single_le_sum (fun i _ => Nat.zero_le _)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

/-- Prefix count bound, uniform in `J` and `h`. -/
theorem prefix_count_le (J h : ℕ) :
    Nat.choose (J + h - 1) h ≤ 2 ^ (J + h - 1) :=
  choose_le_two_pow _ _

/-- Prefix count symmetry between the two shell parameters. -/
theorem prefix_count_symm {J h : ℕ} (hJ : 1 ≤ J) :
    Nat.choose (J + h - 1) h = Nat.choose (J + h - 1) (J - 1) := by
  have hle : h ≤ J + h - 1 := by omega
  have hsymm := Nat.choose_symm hle
  have hsub : J + h - 1 - h = J - 1 := by omega
  rw [hsub] at hsymm
  exact hsymm.symm

/-- Exact Pascal step for the prefix count. -/
theorem prefix_count_step (J h : ℕ) (hJ : 1 ≤ J) :
    Nat.choose (J + h) (h + 1)
      = Nat.choose (J + h - 1) h + Nat.choose (J + h - 1) (h + 1) := by
  have e1 : J + h = (J + h - 1) + 1 := by omega
  conv_lhs => rw [e1]
  exact Nat.choose_succ_succ (J + h - 1) h

/-- In the regime `h <= 0.64 J` the one-step ratio is at most
`41 / 25 = 1.64`. -/
theorem ratio_le_of_le {J h : ℕ} (hJ : 1 ≤ J) (hh : 25 * h ≤ 16 * J) :
    ((J + h : ℕ) : ℝ) / J ≤ 41 / 25 := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [div_le_iff₀ hJpos]
  have hcast : (25 : ℝ) * h ≤ 16 * J := by exact_mod_cast hh
  push_cast
  linarith

/-- Margin-1 family: deficit is `2 - u`, hence `< 2` for
`u in {1, 1/2}`, for every `b`.  Margin `>= 2` is impossible. -/
theorem margin_lt_two (b u : ℝ) (hu : u = 1 ∨ u = 1 / 2) :
    b - ((b - 2) + u) < 2 ∧ b - ((b - 2) + u) ≤ 3 / 2 := by
  rcases hu with rfl | rfl <;> constructor <;> linarith

/-- Margin exactly `1` is attained at `u = 1`, for every `b`:
margin-1 is sharp. -/
theorem margin_one_attained (b : ℝ) :
    b - ((b - 2) + 1) = 1 := by ring

/-- No member of the family reaches margin `2`. -/
theorem no_margin_two (b u : ℝ) (hu : u = 1 ∨ u = 1 / 2) :
    ¬ 2 ≤ b - ((b - 2) + u) := by
  have h := (margin_lt_two b u hu).1
  linarith

/-- An exponential envelope with base `< 1` tends to zero:
the decay interface a shell-proportion bound would feed. -/
theorem envelope_tendsto_zero {C r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Filter.Tendsto (fun J : ℕ => C * r ^ J) Filter.atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
  have h2 := tendsto_const_nhds (x := C) |>.mul h
  simpa using h2

end CollatzConjecture.PrefixMarginCore
