import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A moment bound for the upper binomial tail

`T m` is the number of subsets of a `5 m`-set with at least `3 m` elements,
`T m = ∑ k ∈ (Finset.range (5 * m + 1)).filter (3 * m ≤ ·), (5 * m).choose k`.

* `tail_bound`: `3 ^ (3 * m) * 2 ^ (2 * m) * T m ≤ 5 ^ (5 * m)`.
* `upperTail_weighted`: the general form.  For weights `b ≤ a`, size `n` and cutoff `c ≤ n`,
  `a ^ c * b ^ (n - c) * upperTail n c ≤ (a + b) ^ n`.  Each term with `c ≤ k` is compared with
  its weight `a ^ k * b ^ (n - k)` and the binomial formula sums the weights.
* `half_le_upperTail`: the tail from the middle is at least half of all subsets,
  `2 ^ n ≤ 2 * upperTail n (n / 2)`.  It shows that the bound fails with the cutoff `5 * m / 2`
  at `m = 24` (`cutoff_half_fails`).
-/

namespace CollatzConjecture.HeightOneBinomialMoment

open Finset

/-- The number of subsets of an `n`-set with at least `c` elements. -/
def upperTail (n c : ℕ) : ℕ := ∑ k ∈ (range (n + 1)).filter (fun k => c ≤ k), n.choose k

/-- The tail of the ticket: `n = 5 m`, cutoff `3 m`. -/
def T (m : ℕ) : ℕ := ∑ k ∈ (range (5 * m + 1)).filter (fun k => 3 * m ≤ k), (5 * m).choose k

theorem T_eq_upperTail (m : ℕ) : T m = upperTail (5 * m) (3 * m) := rfl

/-- A term at or above the cutoff carries at least the cutoff's weight. -/
theorem weight_le {a b n c k : ℕ} (order : b ≤ a) (above : c ≤ k) (inside : k ≤ n) :
    a ^ c * b ^ (n - c) ≤ a ^ k * b ^ (n - k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le above
  have split : n - c = j + (n - (c + j)) := by omega
  rw [split, pow_add, pow_add]
  have step : b ^ j ≤ a ^ j := Nat.pow_le_pow_left order j
  calc a ^ c * (b ^ j * b ^ (n - (c + j))) ≤ a ^ c * (a ^ j * b ^ (n - (c + j))) := by gcongr
    _ = a ^ c * a ^ j * b ^ (n - (c + j)) := by ring

/-- The weighted bound on an upper binomial tail. -/
theorem upperTail_weighted {a b : ℕ} (order : b ≤ a) (n c : ℕ) :
    a ^ c * b ^ (n - c) * upperTail n c ≤ (a + b) ^ n := by
  rw [add_pow, upperTail, mul_sum]
  calc ∑ k ∈ (range (n + 1)).filter (fun k => c ≤ k), a ^ c * b ^ (n - c) * n.choose k
      ≤ ∑ k ∈ (range (n + 1)).filter (fun k => c ≤ k), a ^ k * b ^ (n - k) * n.choose k := by
        refine sum_le_sum fun k member => ?_
        obtain ⟨inside, above⟩ := mem_filter.mp member
        exact Nat.mul_le_mul_right _ (weight_le order above (Nat.lt_succ_iff.mp (mem_range.mp inside)))
    _ ≤ ∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * n.choose k :=
        sum_le_sum_of_subset (filter_subset _ _)

/-- The bound of the ticket. -/
theorem tail_bound (m : ℕ) : 3 ^ (3 * m) * 2 ^ (2 * m) * T m ≤ 5 ^ (5 * m) := by
  have general := upperTail_weighted (a := 3) (b := 2) (by norm_num) (5 * m) (3 * m)
  have exponent : 5 * m - 3 * m = 2 * m := by omega
  rwa [exponent] at general

/-- Literal checks at `m = 0` and `m = 1`. -/
example : T 0 = 1 := by decide
example : T 1 = 16 := by decide
example : 3 ^ (3 * 0) * 2 ^ (2 * 0) * T 0 ≤ 5 ^ (5 * 0) := by decide
example : 3 ^ (3 * 1) * 2 ^ (2 * 1) * T 1 ≤ 5 ^ (5 * 1) := by decide

/-- The tail from the middle is at least half of all subsets. -/
theorem half_le_upperTail (n : ℕ) : 2 ^ n ≤ 2 * upperTail n (n / 2) := by
  have total : ∑ k ∈ range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  have parts := sum_filter_add_sum_filter_not (range (n + 1)) (fun k => n / 2 ≤ k) (fun k => n.choose k)
  have reflect : ∑ k ∈ (range (n + 1)).filter (fun k => ¬ n / 2 ≤ k), n.choose k ≤
      ∑ k ∈ (range (n + 1)).filter (fun k => n / 2 ≤ k), n.choose k := by
    have image : ((range (n + 1)).filter (fun k => ¬ n / 2 ≤ k)).image (fun k => n - k) ⊆
        (range (n + 1)).filter (fun k => n / 2 ≤ k) := by
      intro j member
      obtain ⟨k, low, rfl⟩ := mem_image.mp member
      obtain ⟨inside, below⟩ := mem_filter.mp low
      have := mem_range.mp inside
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    have injective : Set.InjOn (fun k => n - k) ((range (n + 1)).filter (fun k => ¬ n / 2 ≤ k)) := by
      intro x hx y hy equal
      have boundX := mem_range.mp (mem_filter.mp (mem_coe.mp hx)).1
      have boundY := mem_range.mp (mem_filter.mp (mem_coe.mp hy)).1
      have : n - x = n - y := equal
      omega
    calc ∑ k ∈ (range (n + 1)).filter (fun k => ¬ n / 2 ≤ k), n.choose k
        = ∑ k ∈ (range (n + 1)).filter (fun k => ¬ n / 2 ≤ k), n.choose (n - k) := by
          refine sum_congr rfl fun k member => ?_
          have := mem_range.mp (mem_filter.mp member).1
          exact (Nat.choose_symm (by omega)).symm
      _ = ∑ j ∈ ((range (n + 1)).filter (fun k => ¬ n / 2 ≤ k)).image (fun k => n - k),
            n.choose j := (sum_image injective).symm
      _ ≤ ∑ k ∈ (range (n + 1)).filter (fun k => n / 2 ≤ k), n.choose k :=
          sum_le_sum_of_subset image
  rw [upperTail]
  linarith

/-- The tail with the cutoff `5 * m / 2` (natural division). -/
def Thalf (m : ℕ) : ℕ := ∑ k ∈ (range (5 * m + 1)).filter (fun k => 5 * m / 2 ≤ k), (5 * m).choose k

theorem Thalf_eq_upperTail (m : ℕ) : Thalf m = upperTail (5 * m) (5 * m / 2) := rfl

/-- With the cutoff `5 * m / 2` the proposed inequality fails at `m = 24`. -/
theorem cutoff_half_fails : ¬ 3 ^ (3 * 24) * 2 ^ (2 * 24) * Thalf 24 ≤ 5 ^ (5 * 24) := by
  have half : 2 ^ (5 * 24) ≤ 2 * Thalf 24 := by
    rw [Thalf_eq_upperTail]
    exact half_le_upperTail (5 * 24)
  intro bound
  have scaled : 3 ^ (3 * 24) * 2 ^ (2 * 24) * 2 ^ (5 * 24) ≤ 2 * 5 ^ (5 * 24) :=
    calc 3 ^ (3 * 24) * 2 ^ (2 * 24) * 2 ^ (5 * 24) ≤ 3 ^ (3 * 24) * 2 ^ (2 * 24) * (2 * Thalf 24) :=
          Nat.mul_le_mul_left _ half
      _ = 2 * (3 ^ (3 * 24) * 2 ^ (2 * 24) * Thalf 24) := by ring
      _ ≤ 2 * 5 ^ (5 * 24) := Nat.mul_le_mul_left _ bound
  norm_num at scaled

#print axioms tail_bound
#print axioms upperTail_weighted
#print axioms half_le_upperTail
#print axioms cutoff_half_fails

end CollatzConjecture.HeightOneBinomialMoment
