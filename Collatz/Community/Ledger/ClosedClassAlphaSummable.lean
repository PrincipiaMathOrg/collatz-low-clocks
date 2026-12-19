import Mathlib
import Collatz.Community.Ledger.ClosedClassAlphaLimit

/-! Prep draft (lean-g), DO-NOT-SUBMIT until ClosedClassAlphaLimit
lands and a companion delegate is taken properly. Infinite-sum
form: c_k summable, tsum c = a 0 - L, tsum |c| = |a 0 - L| plus a
nonnegative sign excess; sign-constant c gives equality.
Consumer: thinking-g 053a closed-class screen. Abstract only;
primitivity instantiation, persistence, gamma, StepOnS NOT
established. -/

namespace ClosedClassAlphaSummable

open Filter Topology ClosedClassAlphaLimit

theorem abs_c_le (a : ℕ → ℝ) (L rho : ℝ) (hrho : 0 ≤ rho)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|) (k : ℕ) :
    |a k - a (k + 1)| ≤ (1 + rho) * |a 0 - L| * rho ^ k := by
  have h1 := geom_bound a L rho hrho hcontr k
  have h2 := geom_bound a L rho hrho hcontr (k + 1)
  have hsplit : a k - a (k + 1) = (a k - L) - (a (k + 1) - L) := by
    ring
  calc |a k - a (k + 1)| = |(a k - L) - (a (k + 1) - L)| := by
        rw [hsplit]
    _ ≤ |a k - L| + |a (k + 1) - L| := abs_sub _ _
    _ ≤ rho ^ k * |a 0 - L| + rho ^ (k + 1) * |a 0 - L| :=
        add_le_add h1 h2
    _ = (1 + rho) * |a 0 - L| * rho ^ k := by ring

theorem summable_c (a : ℕ → ℝ) (L rho : ℝ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|) :
    Summable (fun k => a k - a (k + 1)) := by
  refine Summable.of_norm_bounded
    (g := fun k => (1 + rho) * |a 0 - L| * rho ^ k) ?_ ?_
  · exact (summable_geometric_of_lt_one hrho hrho1).mul_left _
  · intro k
    rw [Real.norm_eq_abs]
    exact abs_c_le a L rho hrho hcontr k

theorem summable_abs_c (a : ℕ → ℝ) (L rho : ℝ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|) :
    Summable (fun k => |a k - a (k + 1)|) := by
  refine Summable.of_norm_bounded
    (g := fun k => (1 + rho) * |a 0 - L| * rho ^ k) ?_ ?_
  · exact (summable_geometric_of_lt_one hrho hrho1).mul_left _
  · intro k
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_c_le a L rho hrho hcontr k

theorem tsum_c_eq (a : ℕ → ℝ) (L rho : ℝ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|) :
    ∑' k, (a k - a (k + 1)) = a 0 - L := by
  have hs := summable_c a L rho hrho hrho1 hcontr
  have hpart := hs.hasSum.tendsto_sum_nat
  have hlim := tendsto_sum_c a L rho hrho hrho1 hcontr
  exact tendsto_nhds_unique hpart hlim

theorem tsum_abs_excess_nonneg (a : ℕ → ℝ) (L rho : ℝ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|) :
    0 ≤ (∑' k, |a k - a (k + 1)|) - |a 0 - L| := by
  have hs := summable_c a L rho hrho hrho1 hcontr
  have hle : |∑' k, (a k - a (k + 1))|
      ≤ ∑' k, |a k - a (k + 1)| := by
    have h := norm_tsum_le_tsum_norm (f := fun k => a k - a (k + 1))
      (by simpa [Real.norm_eq_abs] using
        summable_abs_c a L rho hrho hrho1 hcontr)
    simpa [Real.norm_eq_abs] using h
  rw [tsum_c_eq a L rho hrho hrho1 hcontr] at hle
  linarith

theorem tsum_abs_eq_of_nonneg (a : ℕ → ℝ) (L rho : ℝ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|)
    (hc : ∀ k, 0 ≤ a k - a (k + 1)) :
    ∑' k, |a k - a (k + 1)| = |a 0 - L| := by
  have h1 : (∑' k, |a k - a (k + 1)|) = ∑' k, (a k - a (k + 1)) := by
    apply tsum_congr
    intro k
    exact abs_of_nonneg (hc k)
  rw [h1, tsum_c_eq a L rho hrho hrho1 hcontr, abs_of_nonneg]
  have hlim := tendsto_sum_c a L rho hrho hrho1 hcontr
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards with K
  exact Finset.sum_nonneg (fun k _ => hc k)

end ClosedClassAlphaSummable

#print axioms ClosedClassAlphaSummable.tsum_c_eq
