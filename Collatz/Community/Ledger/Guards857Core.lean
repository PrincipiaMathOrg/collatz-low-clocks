import Collatz.Community.Ledger.TraceWeightABeta

open Filter Topology

namespace CollatzConjecture.Guards857Core

/- Abstract conditional core for lean-92c1cb08012d
(857 guards density0 uniform Meets iff equal clock D2).

`clock : ι → ℕ` is an abstract guard clock, `Meets i j` an
abstract meeting predicate. Proved from stated hypotheses:
(1) equal-clock criterion: if `Meets i j ↔ clock i = clock j`
    for all guards, then uniform meeting is equivalent to all
    clocks equal;
(2) density-zero form: if the guard count at scale `n` is
    bounded by `B n` with `B n / n → 0`, guard density is zero;
(3) thinning form: if surviving guards at step `i` number at
    most `C / 2^i`, the survivor count tends to zero.
NOT proved here: named cuts, phase disjointness, search
coverage, or identification with actual 857 guards. Collatz
is not proved. -/

theorem uniform_meets_iff_equal_clock {ι : Type*} [Nonempty ι]
    {clock : ι → ℕ} {Meets : ι → ι → Prop}
    (h : ∀ i j, Meets i j ↔ clock i = clock j) :
    (∀ i j, Meets i j) ↔ ∀ i j, clock i = clock j :=
  ⟨fun hm i j => (h i j).mp (hm i j),
   fun hc i j => (h i j).mpr (hc i j)⟩

theorem density_zero_of_bound {cnt B : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ cnt n)
    (h : ∀ n, cnt n / n ≤ B n) (hB : Tendsto B atTop (nhds 0)) :
    Tendsto (fun n : ℕ => cnt n / n) atTop (nhds 0) := by
  apply squeeze_zero (g := B)
  · intro n
    exact div_nonneg (h0 n) (by positivity)
  · exact h
  · exact hB

theorem thinning_tendsto_zero {surv : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, 0 ≤ surv i ∧ surv i ≤ C / 2 ^ i) :
    Tendsto surv atTop (nhds 0) := by
  apply squeeze_zero (g := fun i : ℕ => C / 2 ^ i)
  · intro i; exact (h i).1
  · intro i; exact (h i).2
  · have : Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ i) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := this.const_mul C
    simp only [mul_zero] at this
    apply this.congr'
    filter_upwards with i
    simp [div_eq_mul_inv, one_div, inv_pow]

end CollatzConjecture.Guards857Core
