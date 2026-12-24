import Mathlib

/-!
Exact base-2 digit-sum identity for shortcut Collatz cycles.

Source part `lean-dad121fa745e`, proved in full as stated: for
`s_2 n = (Nat.digits 2 n).sum` and the shortcut step
`f n = if n % 2 = 1 then (3n+1)/2 else n/2`, every cycle
`f^[k] x = x` satisfies the stated filtered-sum identity, and
equivalently the sum of `s_2 (3n+1)` over odd cycle elements equals
the sum of `s_2 n` over odd cycle elements.

Proof: `s_2 (2n) = s_2 n`; an even step preserves `s_2`, an odd step
sends `s_2 n` to `s_2 (3n+1)`; telescoping around the cycle and
cancelling the even terms gives the identity. This is an exact
necessary condition on cycles; it does not by itself prove
`noNontrivialCycle`, and neither open Collatz step is discharged.
-/

namespace CollatzConjecture.ShortcutCycleDigitSum

/-- Base-2 digit sum (popcount). -/
def s_2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- Shortcut Collatz step. -/
def shortcutStep (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

theorem s_2_two_mul (n : ℕ) : s_2 (2 * n) = s_2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [s_2]
  · unfold s_2
    rw [Nat.digits_def' (by norm_num) (by positivity : 0 < 2 * n)]
    simp

theorem s_2_step (n : ℕ) :
    s_2 (shortcutStep n) = if n % 2 = 1 then s_2 (3 * n + 1) else s_2 n := by
  unfold shortcutStep
  by_cases h : n % 2 = 1
  · rw [if_pos h, if_pos h]
    have heven : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    conv_rhs => rw [heven]
    rw [s_2_two_mul]
  · rw [if_neg h, if_neg h]
    have heven : n = 2 * (n / 2) := by omega
    conv_rhs => rw [heven]
    rw [s_2_two_mul]

/-- Equivalent form: over odd cycle elements, `∑ s_2 (3n+1) = ∑ s_2 n`. -/
theorem odd_sum_eq (x k : ℕ) (hk : shortcutStep^[k] x = x) :
    ∑ j ∈ (Finset.range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1),
        (s_2 (3 * shortcutStep^[j] x + 1) : ℤ)
      = ∑ j ∈ (Finset.range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1),
        (s_2 (shortcutStep^[j] x) : ℤ) := by
  set a : ℕ → ℤ := fun j => (s_2 (shortcutStep^[j] x) : ℤ) with ha
  have hstep : ∀ j, a (j + 1) =
      if (shortcutStep^[j] x) % 2 = 1 then (s_2 (3 * shortcutStep^[j] x + 1) : ℤ)
      else a j := by
    intro j
    have h1 : shortcutStep^[j + 1] x = shortcutStep (shortcutStep^[j] x) := by
      rw [Function.iterate_succ_apply']
    simp only [ha]
    rw [h1, s_2_step]
    split <;> simp
  have htele : ∑ j ∈ Finset.range k, a (j + 1) = ∑ j ∈ Finset.range k, a j := by
    have hak : a k = a 0 := by simp [ha, hk]
    have h1 := Finset.sum_range_succ' a k
    have h2 := Finset.sum_range_succ a k
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k)
    (fun j => (shortcutStep^[j] x) % 2 = 1) (fun j => a (j + 1))
  have hsplit' := Finset.sum_filter_add_sum_filter_not (Finset.range k)
    (fun j => (shortcutStep^[j] x) % 2 = 1) a
  rw [← htele] at hsplit'
  have hodd : ∀ j ∈ (Finset.range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1),
      a (j + 1) = (s_2 (3 * shortcutStep^[j] x + 1) : ℤ) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [hstep j, if_pos hj.2]
  have heven : ∀ j ∈ (Finset.range k).filter
        (fun j => ¬ (shortcutStep^[j] x) % 2 = 1), a (j + 1) = a j := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [hstep j, if_neg hj.2]
  rw [Finset.sum_congr rfl hodd, Finset.sum_congr rfl heven] at hsplit
  linarith [hsplit, hsplit']

/-- The identity exactly as stated in the part. -/
theorem digit_sum_identity (x k : ℕ) (hk : shortcutStep^[k] x = x) :
    ∑ j ∈ (Finset.range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1),
        ((s_2 (shortcutStep^[j] x) : ℤ) + s_2 (2 * shortcutStep^[j] x) + 1
          - s_2 (3 * shortcutStep^[j] x + 1))
      = ∑ j ∈ (Finset.range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1),
        ((s_2 (shortcutStep^[j] x) : ℤ) + 1) := by
  have h := odd_sum_eq x k hk
  have hterm : ∀ j ∈ (Finset.range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1),
      ((s_2 (shortcutStep^[j] x) : ℤ) + s_2 (2 * shortcutStep^[j] x) + 1
          - s_2 (3 * shortcutStep^[j] x + 1))
        = ((s_2 (shortcutStep^[j] x) : ℤ) + 1)
          + ((s_2 (shortcutStep^[j] x) : ℤ) - s_2 (3 * shortcutStep^[j] x + 1)) := by
    intro j _
    rw [s_2_two_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, h]
  simp

end CollatzConjecture.ShortcutCycleDigitSum
