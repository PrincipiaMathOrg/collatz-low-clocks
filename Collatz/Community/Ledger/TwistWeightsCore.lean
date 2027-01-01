import Mathlib

/-!
# Twist-recursion alpha weights: abstract core

Part `lean-fa0cc4421e93`.  With `α_i = (1/4)(3/4)^(i-1)` (`i ≥ 1`),
the odd-index weight is `4/7` and the even-index weight is `3/7`.
For even `H`, the mod-3 condition
`3 ∣ (u/3)·2^j + 2^(H+j-i) - 1` depends only on the parities of
`i, j` (and `(u/3) mod 3`), giving alpha-weighted proportions
`25/49` when `3 ∣ u/3` (same parity) and `12/49` otherwise.
This is the weight table behind the corrected twist recursion,
prerequisite for `S_s ≤ 0.15 → E_s ≤ 9/7 →` Shield `Q(B)` at
`Row314ResidualBuyerRank.rank` toward `noDivergentOrbit` /
`noNontrivialCycle`.

Explicit remaining, not proved here: the all-shift vanishing
`t_s(H,c) = 0` for `3 ∤ u`, the recursion identification, and the
`f_s, t_s` definitions.  Collatz is not proved.
-/

namespace TwistWeightsCore

/-- Alpha weight at zero-based index: `α_{i+1} = (1/4)(3/4)^i`. -/
noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4) ^ i

/-- Odd original indices (`i` even zero-based) carry weight `4/7`. -/
theorem alpha_even_sum : ∑' k : ℕ, alpha (2 * k) = 4 / 7 := by
  have h : (fun k : ℕ => alpha (2 * k)) = fun k => (1 / 4 : ℝ) * (9 / 16) ^ k := by
    funext k
    unfold alpha
    rw [pow_mul]
    norm_num
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Even original indices (`i` odd zero-based) carry weight `3/7`. -/
theorem alpha_odd_sum : ∑' k : ℕ, alpha (2 * k + 1) = 3 / 7 := by
  have h : (fun k : ℕ => alpha (2 * k + 1)) =
      fun k => (3 / 16 : ℝ) * (9 / 16) ^ k := by
    funext k
    unfold alpha
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Same-parity alpha proportion: `(4/7)^2 + (3/7)^2 = 25/49`. -/
theorem same_parity_weight : (4 / 7 : ℝ) ^ 2 + (3 / 7) ^ 2 = 25 / 49 := by
  norm_num

/-- Different-parity alpha proportion: `2·(4/7)(3/7) = 24/49`,
so each of the two mixed classes carries `12/49`. -/
theorem diff_parity_weight : 2 * (4 / 7 : ℝ) * (3 / 7) = 24 / 49 ∧
    (4 / 7 : ℝ) * (3 / 7) = 12 / 49 := by
  constructor <;> norm_num

/-- Powers of two mod 3 depend only on parity. -/
theorem two_pow_mod_three (n : ℕ) :
    2 ^ n % 3 = if Even n then 1 else 2 := by
  have h4 : ∀ k : ℕ, (4 : ℕ) ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := hn
    simp only [Even.add_self, if_true]
    rw [pow_add]
    have : (2 : ℕ) ^ k * 2 ^ k = 4 ^ k := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [this, h4]
  · obtain ⟨k, rfl⟩ := hn
    have hne : ¬ Even (2 * k + 1) := by
      simp [Nat.even_add_one]
    simp only [hne, if_false]
    rw [pow_succ, pow_mul]
    have : ((2 : ℕ) ^ 2) ^ k = 4 ^ k := by norm_num
    rw [this, Nat.mul_mod, h4]

end TwistWeightsCore
