import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
Core arithmetic for jackrichardson's merging-tau note n-a27fe3b7c5, §§1, 2, 4.

Scope, stated plainly: this file formalizes the three arithmetic cores with
explicit hypotheses. It does not define surviving words, affine constants,
`F`, `E`, `W`, or `rho` from the ledger, and it does not discharge either
row-314 callback.

1. First divergence: if a difference has the form `2^i * u + 2^(i+1) * k`
   with `u` odd (the term at the first differing position plus higher terms),
   then `2^i` divides it and `2^(i+1)` does not. This is the divisibility
   content of `v2(diff) = i`; applied with `diff = 3^o * tau` and `3^o` odd
   it gives `i = v2(tau)`.
2. Odd-count bound: a sum of `n` terms each `< 1/3` is `< n/3`; hence
   `tau < (o-2)/3` implies `o > 3*tau+2`.
3. Rho-tail bound: termwise `contrib t ≤ rho t` implies the finite sums
   compare. The partition identity `sum_o W_{t,o} E_{H-t}(t,o) = W_H` is
   the explicit hypothesis that produces the termwise bound in the note.
-/

namespace CollatzConjecture.MergingTauCore

/-- First-divergence divisibility: an odd multiple of `2^i` plus a multiple
of `2^(i+1)` is divisible by `2^i` but not by `2^(i+1)`. -/
theorem first_divergence_dvd (i : ℕ) (u k : ℤ) (hu : Odd u) :
    (2 : ℤ) ^ i ∣ (2 : ℤ) ^ i * u + (2 : ℤ) ^ (i + 1) * k ∧
      ¬ (2 : ℤ) ^ (i + 1) ∣ (2 : ℤ) ^ i * u + (2 : ℤ) ^ (i + 1) * k := by
  constructor
  · use u + 2 * k
    ring
  · intro h
    obtain ⟨m, hm⟩ := h
    have h2i : (2 : ℤ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
    have hfact : (2 : ℤ) ^ i * u + (2 : ℤ) ^ (i + 1) * k
        = (2 : ℤ) ^ i * (u + 2 * k) := by ring
    rw [hfact] at hm
    have hm' : u + 2 * k = 2 * m := by
      apply mul_left_cancel₀ h2i
      rw [hm]; ring
    obtain ⟨v, hv⟩ := hu
    omega

/-- A finite sum of terms each strictly below `1/3` is below `n/3`. -/
theorem sum_lt_third (n : ℕ) (hn : 0 < n) (x : ℕ → ℚ)
    (hx : ∀ j, j < n → x j < 1 / 3) :
    ∑ j ∈ Finset.range n, x j < n / 3 := by
  calc ∑ j ∈ Finset.range n, x j
        < ∑ _j ∈ Finset.range n, (1 / 3 : ℚ) := by
          apply Finset.sum_lt_sum_of_nonempty
          · exact Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hn)
          · intro j hj
            exact hx j (Finset.mem_range.mp hj)
      _ = n / 3 := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]
          ring

/-- Odd-count bound: `tau < (o-2)/3` over the rationals implies
`o > 3*tau + 2` over the naturals. In the note, the hypothesis comes from
`tau = sum_{j=3}^o (2^{i_j} - 2^{i'_j}) / 3^j < sum_{j=3}^o 2^{i_j}/3^j`
with each term `< 1/3` by survival, plus forced OO cancelling `j = 1, 2`. -/
theorem odd_count_gt (o tau : ℕ) (h : (tau : ℚ) < (o - 2 : ℚ) / 3) :
    o > 3 * tau + 2 := by
  by_contra hle
  push_neg at hle
  have h1 : (o : ℚ) ≤ 3 * tau + 2 := by exact_mod_cast hle
  have h2 : (o - 2 : ℚ) ≤ 3 * tau := by linarith
  linarith

/-- Rho-tail bound, termwise form: if each time-`t` contribution is at most
`rho t`, the finite tail sum is at most the sum of `rho`. In the note the
termwise bound is produced from the partition identity
`sum_o W_{t,o} * E_{H-t}(t,o) = W_H`, kept here as the explicit hypothesis
`hterm`. -/
theorem rho_tail_le (T H : ℕ) (contrib rho : ℕ → ℚ)
    (hterm : ∀ t, T < t → t ≤ H → contrib t ≤ rho t) :
    ∑ t ∈ Finset.Ioc T H, contrib t ≤ ∑ t ∈ Finset.Ioc T H, rho t := by
  apply Finset.sum_le_sum
  intro t ht
  rw [Finset.mem_Ioc] at ht
  exact hterm t ht.1 ht.2

end CollatzConjecture.MergingTauCore

#print axioms CollatzConjecture.MergingTauCore.first_divergence_dvd
#print axioms CollatzConjecture.MergingTauCore.sum_lt_third
#print axioms CollatzConjecture.MergingTauCore.odd_count_gt
#print axioms CollatzConjecture.MergingTauCore.rho_tail_le
