import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
B15 alpha / mod-9 joint causal state and conditional spectral criterion
(part `lean-853222ee430d`, source note n-225382e983 by jackrichardson).

Scope, stated plainly: this file formalizes (i) the exact transition of
`alpha_k(c) = c / 3^k` and of the finite joint state
`sigma_k(c) = (c / 3^(k-2), c % 9)` under a ternary child step
`c ↦ c + d * 3^k`, and (ii) the *conditional* spectral implications: IF
every occupied joint class at every level `k ≥ 7` has mean surviving
children `≤ lambda < 3`, THEN survivor counts decay geometrically; IF
every occupied class mean is `≥ mu > 1`, THEN counts grow geometrically.
The uniform-in-`k` class-mean bounds themselves are explicit hypotheses,
not proved here; finite-level class means do not entail them.  No B15
covering/survival decision, no callback discharge, and no Collatz claim
is made.
-/

namespace CollatzConjecture
namespace B15AlphaTransition

open Finset

/-- Archimedean causal state at level `k`: `alpha_k(c) = c / 3^k`. -/
def alpha (c k : Nat) : ℚ := (c : ℚ) / 3 ^ k

/-- Finite joint state `sigma_k(c) = (floor(c / 3^(k-2)), c % 9)`,
meaningful for `k ≥ 2`. -/
def sigma (k c : Nat) : Nat × Nat := (c / 3 ^ (k - 2), c % 9)

/-- A ternary child `x = c + d * 3^k` has
`alpha_{k+1}(x) = (alpha_k(c) + d) / 3` exactly. -/
theorem alpha_child (c d k : Nat) :
    alpha (c + d * 3 ^ k) (k + 1) = (alpha c k + d) / 3 := by
  unfold alpha
  have h3 : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp
  push_cast
  ring

/-- The mod-9 component is frozen along a child step once `k ≥ 2`,
since `9 ∣ 3^k`. -/
theorem child_mod_nine (c d k : Nat) (hk : 2 ≤ k) :
    (c + d * 3 ^ k) % 9 = c % 9 := by
  have h9 : 9 ∣ 3 ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    use 3 ^ m
    ring
  obtain ⟨t, ht⟩ := h9
  rw [ht, show c + d * (9 * t) = c + 9 * (d * t) by ring,
    Nat.add_mul_mod_self_left]

/-- Exact joint-state transition: if `sigma_k(c) = (j, a)` with `k ≥ 2`,
then `sigma_{k+1}(c + d * 3^k) = (3 * d + j / 3, a)`.  The alpha-bin
component moves by a ternary shift; only the mod-9 component is frozen. -/
theorem sigma_child (c d k : Nat) (hk : 2 ≤ k) :
    sigma (k + 1) (c + d * 3 ^ k) =
      (3 * d + (c / 3 ^ (k - 2)) / 3, c % 9) := by
  unfold sigma
  have h1 : k + 1 - 2 = k - 1 := by omega
  rw [h1, child_mod_nine c d k hk]
  congr 1
  have hpow : 3 ^ k = 3 ^ (k - 1) * 3 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
  have hdiv : (c + d * 3 ^ k) / 3 ^ (k - 1) = c / 3 ^ (k - 1) + 3 * d := by
    rw [hpow]
    have hpos : 0 < 3 ^ (k - 1) := pow_pos (by norm_num) _
    rw [show c + d * (3 ^ (k - 1) * 3) = c + 3 ^ (k - 1) * (3 * d) by ring]
    rw [Nat.add_mul_div_left _ _ hpos]
  rw [hdiv]
  have hdd : c / 3 ^ (k - 1) = (c / 3 ^ (k - 2)) / 3 := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ,
      Nat.div_div_eq_div_mul]
  rw [hdd]
  omega

/-- Class-mean upper bound implies one-step count bound.  `count i` is the
number of level-`k` survivors in joint class `i`, `children i` the number
of their surviving children; the hypothesis `children i ≤ lambda * count i`
is exactly "mean surviving children in class `i` is at most `lambda`"
(for occupied classes; it also forces `children i ≤ 0` when `count i = 0`
and `lambda ≥ 0`). -/
theorem step_le_of_class_means {ι : Type*} (classes : Finset ι)
    (count children : ι → ℚ) (lambda : ℚ)
    (hmean : ∀ i ∈ classes, children i ≤ lambda * count i) :
    (∑ i ∈ classes, children i) ≤ lambda * (∑ i ∈ classes, count i) := by
  calc (∑ i ∈ classes, children i) ≤ ∑ i ∈ classes, lambda * count i :=
        Finset.sum_le_sum hmean
    _ = lambda * (∑ i ∈ classes, count i) := by rw [mul_sum]

/-- Class-mean lower bound implies one-step count bound, dually. -/
theorem step_ge_of_class_means {ι : Type*} (classes : Finset ι)
    (count children : ι → ℚ) (mu : ℚ)
    (hmean : ∀ i ∈ classes, mu * count i ≤ children i) :
    mu * (∑ i ∈ classes, count i) ≤ (∑ i ∈ classes, children i) := by
  calc mu * (∑ i ∈ classes, count i) = ∑ i ∈ classes, mu * count i := by
        rw [mul_sum]
    _ ≤ ∑ i ∈ classes, children i := Finset.sum_le_sum hmean

/-- Geometric decay from a uniform one-step bound `s (k+1) ≤ lambda * s k`
for all `k ≥ 7`, with `0 ≤ lambda`. -/
theorem decay_of_step_le (s : Nat → ℚ) (lambda : ℚ) (hlambda : 0 ≤ lambda)
    (hstep : ∀ k, 7 ≤ k → s (k + 1) ≤ lambda * s k) (n : Nat) :
    s (7 + n) ≤ lambda ^ n * s 7 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : s (7 + (n + 1)) ≤ lambda * s (7 + n) := by
        have := hstep (7 + n) (by omega)
        rwa [show 7 + n + 1 = 7 + (n + 1) by omega] at this
      calc s (7 + (n + 1)) ≤ lambda * s (7 + n) := h1
        _ ≤ lambda * (lambda ^ n * s 7) :=
            mul_le_mul_of_nonneg_left ih hlambda
        _ = lambda ^ (n + 1) * s 7 := by ring

/-- Survivor-share decay: if additionally `lambda < 3`, the share
`s k / 3^k` at level `7 + n` is at most `(lambda / 3)^n` times the
level-7 share.  This is the conditional criterion of n-225382e983; the
uniform class-mean bound feeding `hstep` (via `step_le_of_class_means`)
remains an explicit hypothesis. -/
theorem share_decay_of_step_le (s : Nat → ℚ) (lambda : ℚ)
    (hlambda : 0 ≤ lambda) (_hlt : lambda < 3)
    (hstep : ∀ k, 7 ≤ k → s (k + 1) ≤ lambda * s k) (n : Nat) :
    s (7 + n) / 3 ^ (7 + n) ≤ (lambda / 3) ^ n * (s 7 / 3 ^ 7) := by
  have hdecay := decay_of_step_le s lambda hlambda hstep n
  have hpos : (0 : ℚ) < 3 ^ (7 + n) := by positivity
  rw [div_le_iff₀ hpos]
  calc s (7 + n) ≤ lambda ^ n * s 7 := hdecay
    _ = (lambda / 3) ^ n * (s 7 / 3 ^ 7) * 3 ^ (7 + n) := by
        rw [div_pow, pow_add]
        field_simp

/-- Geometric growth from a uniform one-step bound `mu * s k ≤ s (k+1)`
for all `k ≥ 7`, with `0 ≤ mu`.  With `mu > 1` and `s 7 = 611` (the
level-7 count of n-225382e983, supplied as a hypothesis at use sites)
this gives `611 * mu^n ≤ s (7 + n)`, i.e. an infinite survivor tree;
uniformity in `k` is again the unproved input. -/
theorem growth_of_step_ge (s : Nat → ℚ) (mu : ℚ) (hmu : 0 ≤ mu)
    (hstep : ∀ k, 7 ≤ k → mu * s k ≤ s (k + 1)) (n : Nat) :
    mu ^ n * s 7 ≤ s (7 + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : mu * s (7 + n) ≤ s (7 + (n + 1)) := by
        have := hstep (7 + n) (by omega)
        rwa [show 7 + n + 1 = 7 + (n + 1) by omega] at this
      calc mu ^ (n + 1) * s 7 = mu * (mu ^ n * s 7) := by ring
        _ ≤ mu * s (7 + n) := mul_le_mul_of_nonneg_left ih hmu
        _ ≤ s (7 + (n + 1)) := h1

end B15AlphaTransition
end CollatzConjecture
