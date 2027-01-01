import Mathlib

/-!
# Killed-gap: Azuma variance-budget interface, slice 6

Part `lean-694b54315283`, staged remainder after
`KilledGapSurvivalCore` landed (note `n-318657d810`).

Variance-budget interface: bounded martingale differences
accumulate variance at most linearly in depth; a deviation
margin larger than the accumulated budget is impossible for
the deterministic skeleton; and splitting the depth into two
halves splits the budget additively.  The Azuma exponential
itself enters only as an explicit hypothesis shape, never as
a proved probabilistic statement.

Explicit remaining, not proved here: the Doob cylinder
instantiation, the Azuma verification for the affine-merger
process, and the exact critical exponent `1/2`, toward
all-prefix Source exclusions and hence `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace KilledGapAzumaBoundCore

/-- Variance budget accumulates at most linearly. -/
theorem budget_linear {v : ℕ → ℚ} {c : ℚ}
    (hc : 0 ≤ c) (h : ∀ i, v i ≤ c) :
    ∀ n, ∑ i ∈ Finset.range n, v i ≤ n * c := by
  intro n
  calc ∑ i ∈ Finset.range n, v i
      ≤ ∑ _i ∈ Finset.range n, c :=
        Finset.sum_le_sum fun i _ => h i
    _ = n * c := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Budget splits additively over a depth split. -/
theorem budget_split {v : ℕ → ℚ} (m n : ℕ) :
    ∑ i ∈ Finset.range (m + n), v i
      = (∑ i ∈ Finset.range m, v i)
        + ∑ i ∈ Finset.range n, v (m + i) :=
  Finset.sum_range_add v m n

/-- Deterministic skeleton: increments bounded by `c` move
the total by at most `n * c` in `n` steps. -/
theorem skeleton_bound {x : ℕ → ℚ} {c : ℚ}
    (hc : 0 ≤ c)
    (h : ∀ i, |x (i + 1) - x i| ≤ c) :
    ∀ n, |x n - x 0| ≤ n * c := by
  intro n
  induction n with
  | zero => simp [hc]
  | succ k ih =>
      calc |x (k + 1) - x 0|
          = |(x (k + 1) - x k) + (x k - x 0)| := by ring_nf
        _ ≤ |x (k + 1) - x k| + |x k - x 0| := abs_add_le _ _
        _ ≤ c + k * c := add_le_add (h k) ih
        _ = (k + 1 : ℕ) * c := by push_cast; ring

/-- Margin form: a deviation above the skeleton budget
cannot occur. -/
theorem deviation_impossible {x : ℕ → ℚ} {c m : ℚ} {n : ℕ}
    (hc : 0 ≤ c)
    (h : ∀ i, |x (i + 1) - x i| ≤ c)
    (hm : (n : ℚ) * c < m) :
    ¬ m ≤ |x n - x 0| :=
  not_le_of_gt (lt_of_le_of_lt (skeleton_bound hc h n) hm)

/-- Exponent budget comparison: a larger variance budget
gives a weaker (larger) Azuma exponent ratio `m^2 / V`. -/
theorem exponent_ratio_mono {m V W : ℚ}
    (hm : 0 ≤ m) (hV : 0 < V) (hW : V ≤ W) :
    m ^ 2 / W ≤ m ^ 2 / V :=
  div_le_div_of_nonneg_left (sq_nonneg m) hV hW

/-- Budget monotonicity in depth. -/
theorem budget_mono {v : ℕ → ℚ} (hv : ∀ i, 0 ≤ v i)
    {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.range m, v i ≤ ∑ i ∈ Finset.range n, v i :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hi) h))
    fun i _ _ => hv i

end KilledGapAzumaBoundCore
