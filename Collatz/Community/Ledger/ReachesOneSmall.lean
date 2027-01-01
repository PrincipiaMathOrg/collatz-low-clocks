import Mathlib
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.CycleShortPeriodThreeHundred

/-! # Every start up to 6724 reaches one

Verified descent gives convergence by strong induction (`reaches_of_descent`): if every
`2 ≤ x ≤ B` eventually falls below `x`, every `1 ≤ n ≤ B` reaches `1`.  With the kernel-checked
descent below `6725` (`CycleShortPeriodThreeHundred.descent_small`) this gives
`ReachesOne n` for `0 < n ≤ 6724` (`reachesOne_le`, extending
`reachesOne_of_pos_le_one_hundred`), and so the ordinary orbit of a start that does not reach
one stays above `6724` forever (`gt_of_not_reachesOne`). -/

namespace CollatzConjecture.ReachesOneSmall


open CollatzConjecture

theorem reaches_of_descent {B : ℕ} (hB : ∀ x, 2 ≤ x → x ≤ B → ∃ j, shortcutStep^[j] x < x) :
    ∀ n, 1 ≤ n → n ≤ B → ∃ i, shortcutStep^[i] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 hnB
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact ⟨0, h.symm⟩
    obtain ⟨j, hj⟩ := hB n h hnB
    have hpos := CycleOddFraction.iterate_pos (by omega : 0 < n) j
    obtain ⟨i, hi⟩ := ih _ hj hpos (by omega)
    exact ⟨i + j, by rw [Function.iterate_add_apply, hi]⟩

theorem reachesOne_le (n : ℕ) (hn : 0 < n) (hB : n ≤ 6724) : ReachesOne n :=
  (reachesOne_iff_shortcut n).2
    (reaches_of_descent CycleShortPeriodThreeHundred.descent_small n hn hB)

/-- A start that does not reach one has its whole ordinary orbit above `6724`. -/
theorem gt_of_not_reachesOne {n : ℕ} (hn : 0 < n) (h : ¬ ReachesOne n) (i : ℕ) :
    6724 < collatzStep^[i] n := by
  by_contra hle
  push_neg at hle
  have hpos : 0 < collatzStep^[i] n := by
    by_contra h0
    push_neg at h0
    have h0' : collatzStep^[i] n = 0 := by omega
    have hz : ∀ m, collatzStep^[m] n ≠ 0 := by
      intro m
      induction m with
      | zero => simpa using hn.ne'
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        intro h0
        apply ihm
        generalize collatzStep^[m] n = x at h0 ⊢
        unfold collatzStep at h0
        split_ifs at h0 with he
        obtain ⟨r, hr⟩ := he
        omega
    exact hz i h0'
  exact h ((reachesOne_iff_iterate i n).1 (reachesOne_le _ hpos hle))

end CollatzConjecture.ReachesOneSmall
