import Mathlib
import Collatz.Community.Ledger.SharedCountsCongruence
import Collatz.Community.Ledger.OddStepGrowthBound

/-!
# Repeated windows of halving counts early in a trajectory

Rossi n-5f80078fa9 §3, final step: along `2^(e i) x (i+1) = 3 x i + 1` with all `e i ≥ 1`, if the
counts at positions `a, …, a+n-1` and `b, …, b+n-1` agree, and both
`3^a (x_0+1) ≤ 2^a 2^n` and `3^b (x_0+1) ≤ 2^b 2^n` (the states `x_a, x_b` are below `2^n`
by `OddStepGrowthBound.growth`), then `x_a = x_b`. In a cycle of odd period `K` this forces
`a ≡ b (mod K)`.
-/

namespace CollatzConjecture.SharedWindow

open Finset

theorem state_lt {x e : ℕ → ℕ} {a n : ℕ}
    (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) (he1 : ∀ i, 1 ≤ e i)
    (ha : 3 ^ a * (x 0 + 1) ≤ 2 ^ a * 2 ^ n) : x a < 2 ^ n := by
  have hg := OddStepGrowthBound.growth (j := a) (fun i _ => he1 i) (fun i _ => h i)
  have : 2 ^ a * (x a + 1) ≤ 2 ^ a * 2 ^ n := le_trans hg ha
  have := Nat.le_of_mul_le_mul_left this (by positivity)
  omega

theorem window_eq {x e : ℕ → ℕ} {a b n : ℕ}
    (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) (he1 : ∀ i, 1 ≤ e i)
    (hsh : ∀ i < n, e (a + i) = e (b + i))
    (ha : 3 ^ a * (x 0 + 1) ≤ 2 ^ a * 2 ^ n) (hb : 3 ^ b * (x 0 + 1) ≤ 2 ^ b * 2 ^ n) :
    x a = x b := by
  have hA : n ≤ ∑ i ∈ range n, e (a + i) := by
    have := sum_le_sum (s := range n) (fun i _ => he1 (a + i))
    simpa using this
  have hpow : 2 ^ n ≤ 2 ^ (∑ i ∈ range n, e (a + i)) := Nat.pow_le_pow_right (by norm_num) hA
  have hxa := state_lt h he1 ha
  have hxb := state_lt h he1 hb
  have key := SharedCountsCongruence.shared_eq (x := fun i => x (a + i))
    (y := fun i => x (b + i)) (e := fun i => e (a + i)) (n := n)
    (fun i _ => by simpa [add_assoc] using h (a + i))
    (fun i hi => by rw [hsh i hi]; simpa [add_assoc] using h (b + i))
    (by simpa using lt_of_lt_of_le hxa hpow) (by simpa using lt_of_lt_of_le hxb hpow)
  simpa using key

end CollatzConjecture.SharedWindow
