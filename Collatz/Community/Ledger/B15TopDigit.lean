import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# B15 top-digit transition and conditional class-mean criterion

Formalizes the exact interface in jackrichardson's n-118e00b3b0
(part lean-a9dec170e8c2):

* the memoryless top-digit state `tau k c = c / 3 ^ (k - 1)` satisfies
  `tau (k + 1) (c + d * 3 ^ k) = d` for a level-`k` node `c < 3 ^ k`
  and digit `d < 3`, and the child residue mod 27 is frozen for
  `k ≥ 3`;
* the abstract conditional criterion: if every occupied class at
  every level `≥ K` has mean branching `≤ lambda`, then the total
  decays like `lambda ^ n` (share like `(lambda / 3) ^ n` when
  `lambda < 3`); if every occupied class mean is `≥ mu > 1`, the
  total grows at least like `mu ^ n` and stays positive.

The uniform-in-`k` class-mean bound itself is an explicit hypothesis
here, not proved.  Finite data in n-118e00b3b0 (and the later
refutation of `lambda = 11 / 4` at `k = 8` in n-145b1bad72) do not
supply it.  Neither row-314 callback is discharged by this file;
Collatz is not proved.
-/

namespace CollatzConjecture.B15TopDigit

/-- Top ternary digit of `alpha_k = c / 3 ^ k`, as in n-118e00b3b0:
`tau k c = floor(c / 3 ^ (k - 1))`. -/
def tau (k c : ℕ) : ℕ := c / 3 ^ (k - 1)

/-- The top digit of a level-`k` node (`c < 3 ^ k`, `k ≥ 1`) is a
genuine ternary digit. -/
theorem tau_lt_three {k c : ℕ} (hk : 1 ≤ k) (hc : c < 3 ^ k) :
    tau k c < 3 := by
  unfold tau
  rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ (k - 1))]
  have h : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  omega

/-- Memoryless transition: a child `x = c + d * 3 ^ k` of a level-`k`
node `c < 3 ^ k` has top digit exactly the chosen digit `d`
(`d < 3` is not even needed for the identity).  The parent digit is
forgotten in one step. -/
theorem tau_child {k c d : ℕ} (hc : c < 3 ^ k) :
    tau (k + 1) (c + d * 3 ^ k) = d := by
  unfold tau
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, Nat.mul_comm d (3 ^ k), Nat.add_mul_div_left c d (by positivity : 0 < 3 ^ k),
    Nat.div_eq_of_lt hc, zero_add]

/-- Frozen low residue: for `k ≥ 3` the child `c + d * 3 ^ k` agrees
with the parent `c` modulo 27 (hence modulo 9 as well). -/
theorem child_mod27 {k c d : ℕ} (hk : 3 ≤ k) :
    (c + d * 3 ^ k) % 27 = c % 27 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hpow : (3 : ℕ) ^ (j + 3) = 27 * 3 ^ j := by ring
  rw [hpow]
  have : c + d * (27 * 3 ^ j) = c + 27 * (d * 3 ^ j) := by ring
  rw [this, Nat.add_mul_mod_self_left]

/-- Corollary: frozen residue modulo 9. -/
theorem child_mod9 {k c d : ℕ} (hk : 3 ≤ k) :
    (c + d * 3 ^ k) % 9 = c % 9 := by
  have h := child_mod27 (c := c) (d := d) hk
  have h9 : ∀ x : ℕ, x % 9 = (x % 27) % 9 := by
    intro x
    rw [Nat.mod_mod_of_dvd x (by norm_num : 9 ∣ 27)]
  rw [h9, h, ← h9]

/-! ## Abstract conditional class-mean criterion

`a k i` is the size of class `i` at level `k`; `b k i` is the total
number of surviving children produced by class `i` at level `k`, so
the next level's total is `∑ i, b k i` while the current total is
`∑ i, a k i`.  The class-mean hypotheses are stated in the
multiplied-out form `b k i ≤ lambda * a k i` (resp. `≥ mu * a k i`),
which for occupied classes (`a k i > 0`) is exactly
`mean ≤ lambda` (resp. `≥ mu`), and for empty classes forces
`b k i = 0` in the upper-bound case. -/

section ClassMean

variable {ι : Type*} (t : Finset ι) (a b : ℕ → ι → ℝ)

/-- One-step total bound from a per-class mean bound. -/
theorem total_step_le {k : ℕ} {lambda : ℝ}
    (hmean : ∀ i ∈ t, b k i ≤ lambda * a k i) :
    ∑ i ∈ t, b k i ≤ lambda * ∑ i ∈ t, a k i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hmean

/-- One-step total lower bound from a per-class mean lower bound. -/
theorem total_step_ge {k : ℕ} {mu : ℝ}
    (hmean : ∀ i ∈ t, mu * a k i ≤ b k i) :
    mu * ∑ i ∈ t, a k i ≤ ∑ i ∈ t, b k i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hmean

/-- Decay: if the level totals `A` satisfy `A (k + 1) = ∑ i, b k i`
and `A k = ∑ i, a k i`, and every class mean at every level `≥ K`
is `≤ lambda` with `0 ≤ lambda`, then
`A (K + n) ≤ lambda ^ n * A K` for all `n`. -/
theorem total_decay (A : ℕ → ℝ) {K : ℕ} {lambda : ℝ}
    (hlambda : 0 ≤ lambda)
    (hA : ∀ k, A k = ∑ i ∈ t, a k i)
    (hstep : ∀ k, A (k + 1) = ∑ i ∈ t, b k i)
    (hmean : ∀ k, K ≤ k → ∀ i ∈ t, b k i ≤ lambda * a k i) :
    ∀ n : ℕ, A (K + n) ≤ lambda ^ n * A K := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : A (K + (n + 1)) ≤ lambda * A (K + n) := by
        have heq : K + (n + 1) = (K + n) + 1 := by omega
        rw [heq, hstep, hA]
        exact total_step_le t a b (hmean (K + n) (by omega))
      calc A (K + (n + 1)) ≤ lambda * A (K + n) := h1
        _ ≤ lambda * (lambda ^ n * A K) :=
            mul_le_mul_of_nonneg_left ih hlambda
        _ = lambda ^ (n + 1) * A K := by ring

/-- Share decay: under the decay hypotheses with `lambda < 3`, the
survivor share `A (K + n) / 3 ^ (K + n)` is at most
`(lambda / 3) ^ n * (A K / 3 ^ K)`. -/
theorem share_decay (A : ℕ → ℝ) {K : ℕ} {lambda : ℝ}
    (hlambda : 0 ≤ lambda)
    (hA : ∀ k, A k = ∑ i ∈ t, a k i)
    (hstep : ∀ k, A (k + 1) = ∑ i ∈ t, b k i)
    (hmean : ∀ k, K ≤ k → ∀ i ∈ t, b k i ≤ lambda * a k i) :
    ∀ n : ℕ, A (K + n) / 3 ^ (K + n)
      ≤ (lambda / 3) ^ n * (A K / 3 ^ K) := by
  intro n
  have hdecay := total_decay t a b A hlambda hA hstep hmean n
  have hpos : (0 : ℝ) < 3 ^ (K + n) := by positivity
  rw [div_le_iff₀ hpos]
  calc A (K + n) ≤ lambda ^ n * A K := hdecay
    _ = (lambda / 3) ^ n * (A K / 3 ^ K) * 3 ^ (K + n) := by
        rw [div_pow, pow_add]
        field_simp

/-- Survival: if every class mean at every level `≥ K` is `≥ mu`
with `0 ≤ mu`, then `mu ^ n * A K ≤ A (K + n)` for all `n`.  In
particular with `mu > 1` and `A K > 0` every later level is
nonempty: the survivor tree is infinite. -/
theorem total_survival (A : ℕ → ℝ) {K : ℕ} {mu : ℝ}
    (hmu : 0 ≤ mu)
    (hA : ∀ k, A k = ∑ i ∈ t, a k i)
    (hstep : ∀ k, A (k + 1) = ∑ i ∈ t, b k i)
    (hmean : ∀ k, K ≤ k → ∀ i ∈ t, mu * a k i ≤ b k i) :
    ∀ n : ℕ, mu ^ n * A K ≤ A (K + n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : mu * A (K + n) ≤ A (K + (n + 1)) := by
        have heq : K + (n + 1) = (K + n) + 1 := by omega
        rw [heq, hstep, hA]
        exact total_step_ge t a b (hmean (K + n) (by omega))
      calc mu ^ (n + 1) * A K = mu * (mu ^ n * A K) := by ring
        _ ≤ mu * A (K + n) := mul_le_mul_of_nonneg_left ih hmu
        _ ≤ A (K + (n + 1)) := h1

/-- Positivity corollary of survival: `mu > 1` (in fact any
`mu > 0`) and `A K > 0` give `0 < A (K + n)` for all `n`. -/
theorem total_pos_of_survival (A : ℕ → ℝ) {K : ℕ} {mu : ℝ}
    (hmu : 0 < mu) (hAK : 0 < A K)
    (hA : ∀ k, A k = ∑ i ∈ t, a k i)
    (hstep : ∀ k, A (k + 1) = ∑ i ∈ t, b k i)
    (hmean : ∀ k, K ≤ k → ∀ i ∈ t, mu * a k i ≤ b k i) :
    ∀ n : ℕ, 0 < A (K + n) := by
  intro n
  have h := total_survival t a b A hmu.le hA hstep hmean n
  have hpos : 0 < mu ^ n * A K :=
    mul_pos (pow_pos hmu n) hAK
  linarith

end ClassMean

end CollatzConjecture.B15TopDigit
