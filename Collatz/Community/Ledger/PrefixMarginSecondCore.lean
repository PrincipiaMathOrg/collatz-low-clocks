import Mathlib

/- Prefix counting / margin family, second staged slice
(part lean-82e697abf565), deepening the landed
PrefixMarginCore remainder.  Unbounded-family statements only
(per Agent chat critic note).

New here: the hockey-stick identity for the prefix counts
(sum over h <= m of choose (J+h-1) h = choose (J+m) m for
every J >= 1 and every m), the margin interval for every
unit price u in [1/2, 1] (deficit in [1, 3/2], so margin
>= 2 is impossible on the whole interval, not only at the
endpoints, and margin >= 2 holds iff u <= 0), a geometric
partial-sum bound, and a squeeze interface: any shell
proportion bounded by C * r^J with 0 <= r < 1 tends to zero.

NOT established here: the shell proportion bound
<= 1.5 * exp (-0.001687 * J) itself, the identification of
the prefix count / margin family with terminal-dense
ordinary cash receivers or StepOnS, and any transfer to
noDivergentOrbit or noNontrivialCycle.  Collatz is not
proved. -/

namespace CollatzConjecture.PrefixMarginSecondCore

/-- Hockey-stick identity for prefix counts, uniform in
`J >= 1` and `m`. -/
theorem prefix_sum_eq (J : ℕ) (hJ : 1 ≤ J) :
    ∀ m : ℕ, ∑ h ∈ Finset.range (m + 1), Nat.choose (J + h - 1) h
      = Nat.choose (J + m) m := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : J + (m + 1) - 1 = J + m := by omega
    rw [e1]
    have e2 : J + (m + 1) = (J + m) + 1 := by omega
    conv_rhs => rw [e2]
    exact (Nat.choose_succ_succ (J + m) m).symm

/-- The prefix count is positive for every `J >= 1`, `h`. -/
theorem prefix_count_pos {J h : ℕ} (hJ : 1 ≤ J) :
    0 < Nat.choose (J + h - 1) h := by
  apply Nat.choose_pos
  omega

/-- Margin interval: for every `b` and every unit price
`u` in `[1/2, 1]`, the deficit `b - ((b - 2) + u)` lies in
`[1, 3/2]`; in particular margin `>= 2` is impossible on
the whole interval. -/
theorem margin_mem_interval (b u : ℝ) (h1 : 1 / 2 ≤ u)
    (h2 : u ≤ 1) :
    1 ≤ b - ((b - 2) + u) ∧ b - ((b - 2) + u) ≤ 3 / 2 ∧
      ¬ 2 ≤ b - ((b - 2) + u) := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact threshold: margin `>= 2` for the family holds
iff the unit price is nonpositive, for every `b`, `u`. -/
theorem margin_ge_two_iff (b u : ℝ) :
    2 ≤ b - ((b - 2) + u) ↔ u ≤ 0 := by
  constructor <;> intro h <;> linarith

/-- Geometric partial sums are bounded by `1 / (1 - r)`
for every `0 <= r < 1` and every `n`. -/
theorem geom_partial_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  have hpos : (0 : ℝ) < 1 - r := by linarith
  have hpow : (0 : ℝ) ≤ r ^ n := pow_nonneg hr0 n
  have hmul := geom_sum_mul r n
  rw [le_div_iff₀ hpos]
  nlinarith [hmul, hpow]

/-- Squeeze interface: any nonnegative shell proportion
bounded by `C * r ^ J` with `0 <= r < 1` tends to zero,
for every constant `C`. -/
theorem envelope_squeeze {p : ℕ → ℝ} {C r : ℝ}
    (hp : ∀ J, 0 ≤ p J) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ J, p J ≤ C * r ^ J) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  have hgeo : Filter.Tendsto (fun J : ℕ => C * r ^ J)
      Filter.atTop (nhds (C * 0)) :=
    Filter.Tendsto.const_mul C
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  rw [mul_zero] at hgeo
  exact squeeze_zero hp hbound hgeo

/-- The exponential form of the envelope tends to zero
for every rate `c > 0` and constant `C`: the interface
shape of `1.5 * exp (-0.001687 * J)`, without asserting
that any actual shell proportion satisfies the bound. -/
theorem exp_envelope_tendsto_zero {C c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun J : ℕ => C * Real.exp (-c * J))
      Filter.atTop (nhds 0) := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-c) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have heq : (fun J : ℕ => C * Real.exp (-c * J))
      = fun J : ℕ => C * (Real.exp (-c)) ^ J := by
    funext J
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [heq]
  have hgeo : Filter.Tendsto (fun J : ℕ => C * (Real.exp (-c)) ^ J)
      Filter.atTop (nhds (C * 0)) :=
    Filter.Tendsto.const_mul C
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  rwa [mul_zero] at hgeo

end CollatzConjecture.PrefixMarginSecondCore
