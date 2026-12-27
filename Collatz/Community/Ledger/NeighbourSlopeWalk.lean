import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# The slope gap between two shortcut orbits is an exact fair walk

`odds k x` counts the odd values among the first `k` terms of the shortcut orbit of `x`, and
`gap u k r = odds k (r + u) - odds k r`. Refining the class of `r` mod `2^k` to its two children `r`
and `r + 2^k` mod `2^(k+1)` moves `gap` by `+e` in one child and `-e` in the other, with
`e ∈ {-1, 0, 1}` (`gap_child_left`, `gap_child_right`). Summing over all classes:

* `sum_gap`: the gaps sum to `0`.
* `sum_sq_succ`: the sum of squares doubles, plus twice the number of classes that move.
* `sum_sq_le`: `∑ gap² ≤ k 2^k`, so the mean square gap after `k` steps is at most `k`.
* `large_gap_rare`: at most `k 2^k / m²` classes have `|gap| ≥ m`.

This is step 1 of the plan in note n-a353182bc1 (method: n-11bdcbd5b3, page 8), as exact counting.
It does not prove that the walk returns to `0`, and it excludes neither cycles nor divergent orbits.
-/

namespace CollatzConjecture.NeighbourSlopeWalk

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => odds k x + shortcutStep^[k] x % 2

theorem odds_succ' (k : ℕ) : ∀ x, odds (k + 1) x = x % 2 + odds k (shortcutStep x) := by
  induction k with
  | zero => intro x; simp [odds]
  | succ k ih =>
    intro x
    rw [odds, ih, odds, ← Function.iterate_succ_apply, add_assoc]

/-- The affine law on a class mod `2^k`, with the slope exponent identified. -/
theorem iterate_shift (k : ℕ) : ∀ x n, odds k (x + 2 ^ k * n) = odds k x ∧
    shortcutStep^[k] (x + 2 ^ k * n) = shortcutStep^[k] x + 3 ^ odds k x * n := by
  induction k with
  | zero => intro x n; simp [odds]
  | succ k ih =>
    intro x n
    have hp : (x + 2 ^ (k + 1) * n) % 2 = x % 2 := by
      rw [pow_succ, mul_assoc, mul_left_comm, Nat.add_mul_mod_self_left]
    have e2 : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
    rw [odds_succ', odds_succ', hp, Function.iterate_succ_apply, Function.iterate_succ_apply]
    rcases Nat.even_or_odd x with h | h
    · have h' : Even (x + 2 ^ (k + 1) * n) := by rw [Nat.even_iff] at *; omega
      have s : shortcutStep (x + 2 ^ (k + 1) * n) = shortcutStep x + 2 ^ k * n := by
        simp only [shortcutStep, if_pos h, if_pos h']
        rw [Nat.even_iff] at h; omega
      rw [s, (ih _ n).1, (ih _ n).2, Nat.even_iff.mp h, zero_add]
      exact ⟨rfl, rfl⟩
    · have h' : ¬ Even (x + 2 ^ (k + 1) * n) := by
        rw [Nat.not_even_iff_odd, Nat.odd_iff] at *; rw [hp]; exact h
      have s : shortcutStep (x + 2 ^ (k + 1) * n) = shortcutStep x + 2 ^ k * (3 * n) := by
        simp only [shortcutStep, if_neg (Nat.not_even_iff_odd.mpr h), if_neg h']
        rw [Nat.odd_iff] at h
        rw [show 2 ^ k * (3 * n) = 3 * (2 ^ k * n) by ring]; omega
      rw [s, (ih _ _).1, (ih _ _).2, Nat.odd_iff.mp h]
      exact ⟨rfl, by rw [pow_add]; ring⟩

def gap (u k r : ℕ) : ℤ := (odds k (r + u) : ℤ) - odds k r

/-- The move: `0` if the two next parities agree, else `±1`. -/
def move (u k r : ℕ) : ℤ :=
  ((shortcutStep^[k] (r + u) % 2 : ℕ) : ℤ) - (shortcutStep^[k] r % 2 : ℕ)

theorem move_cases (u k r : ℕ) : move u k r = 0 ∨ move u k r = 1 ∨ move u k r = -1 := by
  unfold move; omega

theorem gap_child_left (u k r : ℕ) : gap u (k + 1) r = gap u k r + move u k r := by
  unfold gap move; simp only [odds]; push_cast; ring

theorem odds_child (k x : ℕ) :
    odds (k + 1) (x + 2 ^ k) + shortcutStep^[k] x % 2 = odds k x + 1 := by
  have h := iterate_shift k x 1
  simp only [mul_one] at h
  rw [odds, h.1, h.2]
  have : 3 ^ odds k x % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  omega

theorem gap_child_right (u k r : ℕ) : gap u (k + 1) (r + 2 ^ k) = gap u k r - move u k r := by
  have h1 := odds_child k r
  have h2 := odds_child k (r + u)
  rw [show r + u + 2 ^ k = r + 2 ^ k + u by ring] at h2
  unfold gap move
  omega

theorem sum_children (f : ℕ → ℤ) (k : ℕ) :
    ∑ r ∈ Finset.range (2 ^ (k + 1)), f r =
      ∑ r ∈ Finset.range (2 ^ k), (f r + f (r + 2 ^ k)) := by
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_add_distrib]
  simp only [add_comm]

theorem sum_gap (u k : ℕ) : ∑ r ∈ Finset.range (2 ^ k), gap u k r = 0 := by
  induction k with
  | zero => simp [gap, odds]
  | succ k ih =>
    rw [sum_children]
    rw [Finset.sum_congr rfl fun r _ => show gap u (k + 1) r + gap u (k + 1) (r + 2 ^ k) =
      2 * gap u k r by rw [gap_child_left, gap_child_right]; ring, ← Finset.mul_sum, ih, mul_zero]

theorem sum_sq_succ (u k : ℕ) : ∑ r ∈ Finset.range (2 ^ (k + 1)), gap u (k + 1) r ^ 2 =
    2 * ∑ r ∈ Finset.range (2 ^ k), gap u k r ^ 2 +
      2 * (((Finset.range (2 ^ k)).filter fun r => move u k r ≠ 0).card : ℤ) := by
  rw [sum_children, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [gap_child_left, gap_child_right]
  rcases move_cases u k r with h | h | h <;> simp [h] <;> ring

theorem sum_sq_le (u k : ℕ) :
    ∑ r ∈ Finset.range (2 ^ k), gap u k r ^ 2 ≤ (k : ℤ) * 2 ^ k := by
  induction k with
  | zero => simp [gap, odds]
  | succ k ih =>
    rw [sum_sq_succ]
    have c : (((Finset.range (2 ^ k)).filter fun r => move u k r ≠ 0).card : ℤ) ≤ 2 ^ k := by
      have := Finset.card_filter_le (Finset.range (2 ^ k)) fun r => move u k r ≠ 0
      rw [Finset.card_range] at this
      exact_mod_cast this
    rw [pow_succ]; push_cast; linarith

theorem large_gap_rare (u k : ℕ) (m : ℤ) (hm : 0 ≤ m) :
    (((Finset.range (2 ^ k)).filter fun r => m ≤ |gap u k r|).card : ℤ) * m ^ 2 ≤ (k : ℤ) * 2 ^ k := by
  refine le_trans ?_ (sum_sq_le u k)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun r hr => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
  rw [← sq_abs (gap u k r)]
  exact pow_le_pow_left₀ hm (Finset.mem_filter.mp hr).2 2

end CollatzConjecture.NeighbourSlopeWalk
