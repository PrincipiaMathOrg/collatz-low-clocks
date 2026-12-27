-- MeetsOneEight.lean
-- Meets c=1 terminal trivial (lean-5b83a3a624f4): an orbit reaching 1 from
-- outside {1, 2, 4} also meets 8 (the 9*1-1 arm of the trivial helper c=1):
-- the backward chain from 1 is forced, 1 <- 2 <- 4 <- 8, by the preimage
-- lemmas below. The exclusions are necessary: 1 and 2 lie in the terminal
-- cycle {1,2} and never meet 8, and 4 -> 2 -> 1 also never meets 8.
-- Source: tcejvan19 meets-c scan, findings n-3d192f3061 ("likely c=1 trivial
-- terminal").
--
-- Scope: terminal-cycle mechanics only. No reachability of 1 is proved for
-- any particular buyer; both row-314 callbacks remain open.
import Mathlib
import Collatz.Community.Ledger.ThreeLowPairRank

namespace CollatzConjecture.MeetsOneEight

/-- The terminal cycle: shortcutStep swaps 1 and 2. -/
theorem step_one : shortcutStep 1 = 2 := by decide

theorem step_two : shortcutStep 2 = 1 := by decide

/-- 8 reaches the cycle: 8 -> 4 -> 2 -> 1. -/
theorem eight_reaches_one : shortcutStep^[3] 8 = 1 := by decide

theorem preimage_one {n : ℕ} (h : shortcutStep n = 1) : n = 1 ∨ n = 2 := by
  simp only [shortcutStep] at h
  split_ifs at h with hc
  · obtain ⟨k, hk⟩ : Even n := by
      first
      | exact hc
      | omega
    omega
  · obtain ⟨k, hk⟩ : Odd n := by
      first
      | exact Nat.not_even_iff_odd.mp hc
      | omega
    omega

theorem preimage_two {n : ℕ} (h : shortcutStep n = 2) : n = 1 ∨ n = 4 := by
  simp only [shortcutStep] at h
  split_ifs at h with hc
  · obtain ⟨k, hk⟩ : Even n := by
      first
      | exact hc
      | omega
    omega
  · obtain ⟨k, hk⟩ : Odd n := by
      first
      | exact Nat.not_even_iff_odd.mp hc
      | omega
    omega

theorem preimage_four {n : ℕ} (h : shortcutStep n = 4) : n = 8 := by
  simp only [shortcutStep] at h
  split_ifs at h with hc
  · obtain ⟨k, hk⟩ : Even n := by
      first
      | exact hc
      | omega
    omega
  · obtain ⟨k, hk⟩ : Odd n := by
      first
      | exact Nat.not_even_iff_odd.mp hc
      | omega
    omega

/-- Reaching 2 implies reaching 1 one step later. -/
theorem reaches_one_of_reaches_two {x : ℕ} (h : ∃ i, shortcutStep^[i] x = 2) :
    ∃ i, shortcutStep^[i] x = 1 := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi, step_two]⟩

/-- Main lemma: an orbit reaching 1 from outside {1, 2, 4} meets 8.
Proof: take the least clock i with shortcutStep^[i] x = 1. Then i ≥ 3
(i = 1 forces x = 2, i = 2 forces x ∈ {1, 4}), and the preimage lemmas
force shortcutStep^[i-1] x = 2, shortcutStep^[i-2] x = 4 (the alternative
preimage 1 contradicting minimality), hence shortcutStep^[i-3] x = 8. -/
theorem meets_eight {x : ℕ} (hx : ∃ i, shortcutStep^[i] x = 1)
    (hx1 : x ≠ 1) (hx2 : x ≠ 2) (hx4 : x ≠ 4) :
    ∃ j, shortcutStep^[j] x = 8 := by
  classical
  set i := Nat.find hx with hi_def
  have hi1 : shortcutStep^[i] x = 1 := Nat.find_spec hx
  have hmin : ∀ j < i, shortcutStep^[j] x ≠ 1 := fun j hj => Nat.find_min hx hj
  have hi3 : 3 ≤ i := by
    by_contra hc
    have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi012 with hi | hi | hi
    · rw [hi] at hi1
      exact hx1 hi1
    · rw [hi] at hi1
      change shortcutStep x = 1 at hi1
      rcases preimage_one hi1 with h | h
      · exact hx1 h
      · exact hx2 h
    · rw [hi] at hi1
      have hTx : shortcutStep^[2] x = shortcutStep (shortcutStep x) := rfl
      rw [hTx] at hi1
      rcases preimage_one hi1 with h | h
      · rcases preimage_one h with h' | h'
        · exact hx1 h'
        · exact hx2 h'
      · rcases preimage_two h with h' | h'
        · exact hx1 h'
        · exact hx4 h'
  have step_back : ∀ k, shortcutStep^[k + 1] x = shortcutStep (shortcutStep^[k] x) :=
    fun k => Function.iterate_succ_apply' shortcutStep k x
  have e1 : shortcutStep^[i - 1] x = 2 := by
    have h := step_back (i - 1)
    rw [show i - 1 + 1 = i by omega, hi1] at h
    rcases preimage_one h.symm with h' | h'
    · exact absurd h' (hmin (i - 1) (by omega))
    · exact h'
  have e2 : shortcutStep^[i - 2] x = 4 := by
    have h := step_back (i - 2)
    rw [show i - 2 + 1 = i - 1 by omega, e1] at h
    rcases preimage_two h.symm with h' | h'
    · exact absurd h' (hmin (i - 2) (by omega))
    · exact h'
  have e8 : shortcutStep^[i - 3] x = 8 := by
    have h := step_back (i - 3)
    rw [show i - 3 + 1 = i - 2 by omega, e2] at h
    exact preimage_four h.symm
  exact ⟨i - 3, e8⟩

/-- Both terminal meets at once: reaching 1 (outside {1,2,4}) gives meets
of c = 1 and of 9*1 - 1 = 8. -/
theorem meets_one_and_eight {x : ℕ} (hx : ∃ i, shortcutStep^[i] x = 1)
    (hx1 : x ≠ 1) (hx2 : x ≠ 2) (hx4 : x ≠ 4) :
    (∃ i, shortcutStep^[i] x = 1) ∧ ∃ j, shortcutStep^[j] x = 8 :=
  ⟨hx, meets_eight hx hx1 hx2 hx4⟩

theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => exact Iff.rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply]
      exact (inv n).trans (ih (shortcutStep n))

/-- If both arms reach 1, every shortcut-invariant predicate agrees on them
(the direct-merger Paid alternative at the terminal value 1). -/
theorem q_of_reaches_one {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hx : ∃ i, shortcutStep^[i] x = 1) (hy : ∃ j, shortcutStep^[j] y = 1) :
    P x ↔ P y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ((label_iterate inv i x).trans (by rw [hi])).trans
    ((label_iterate inv j y).trans (by rw [hj])).symm

end CollatzConjecture.MeetsOneEight
