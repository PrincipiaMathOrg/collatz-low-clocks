import Mathlib

/-! # The rotation (cycle) lemma for real words with increments at most one

Let `a : ℕ → ℝ` have period `n > 0`, every `a i ≤ 1`, and total `D = ∑ j < n, a j > 0`.
Call a start `s` *good* when every partial sum `a s + ⋯ + a (s + k - 1)`, `1 ≤ k ≤ n`, is strictly
positive. Then `D ≤ #{s < n : s good}` (`rotation_lemma`).

Proof. With prefix sums `P t = ∑ j < t, a j` and window minima `W s = min_{j < n} P (s + j)`:
`W n = W 0 + D` by periodicity; `W (s + 1) - W s ≤ 1` at a good start (there `W s = P s` and
`W (s + 1) ≤ P (s + 1) = P s + a s`); and `W (s + 1) ≤ W s` at a start that is not good (some
`P (s + k) ≤ P s` with `1 ≤ k < n`, because the full period adds `D > 0`). Summing over one period
gives the bound.

This is the core rotation lemma asked for in the dyadic concentration lower bound on row zero
(n-11ee9e9240). It is pure combinatorics and proves no link. -/

namespace CollatzConjecture.CyclicRotationLemma

open Finset

noncomputable section

open Classical

variable {a : ℕ → ℝ} {n : ℕ}

/-- Prefix sums. -/
def P (a : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ range t, a j

/-- Every partial sum of length `1..n` from `s` is positive. -/
def Good (a : ℕ → ℝ) (n s : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → 0 < ∑ j ∈ range k, a (s + j)

theorem P_add (a : ℕ → ℝ) (s k : ℕ) : P a (s + k) = P a s + ∑ j ∈ range k, a (s + j) := by
  unfold P
  exact Finset.sum_range_add a s k

theorem P_period (a : ℕ → ℝ) (n : ℕ) (hper : ∀ i, a (i + n) = a i) (t : ℕ) :
    P a (n + t) = P a n + P a t := by
  have h : ∑ j ∈ range t, a (n + j) = ∑ j ∈ range t, a j :=
    Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm n j, hper])
  rw [P_add, h]
  rfl

/-- Window minimum of the prefix sums over `[s, s + n)`. -/
def W (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (s : ℕ) : ℝ :=
  (range n).inf' (nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hn)) (fun j => P a (s + j))

theorem W_le (hn : 0 < n) (s : ℕ) {j : ℕ} (hj : j < n) : W a n hn s ≤ P a (s + j) :=
  Finset.inf'_le (fun j => P a (s + j)) (mem_range.mpr hj)

theorem le_W (hn : 0 < n) (s : ℕ) {x : ℝ} (h : ∀ j, j < n → x ≤ P a (s + j)) :
    x ≤ W a n hn s :=
  Finset.le_inf' _ _ (fun j hj => h j (mem_range.mp hj))

theorem W_attained (hn : 0 < n) (s : ℕ) : ∃ j, j < n ∧ W a n hn s = P a (s + j) := by
  obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_inf'
    (nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hn)) (fun j => P a (s + j))
  exact ⟨j, mem_range.mp hj, e⟩

theorem W_period (hn : 0 < n) (hper : ∀ i, a (i + n) = a i) :
    W a n hn n = W a n hn 0 + P a n := by
  apply le_antisymm
  · have h1 : W a n hn n - P a n ≤ W a n hn 0 := by
      apply le_W
      intro j hj
      have h := W_le (a := a) hn n hj
      rw [P_period a n hper j] at h
      rw [Nat.zero_add]
      linarith
    linarith
  · apply le_W
    intro j hj
    have h := W_le (a := a) hn 0 hj
    rw [Nat.zero_add] at h
    rw [P_period a n hper j]
    linarith

theorem key (hn : 0 < n) (hper : ∀ i, a (i + n) = a i) (hle : ∀ i, a i ≤ 1)
    (hD : 0 < P a n) (s : ℕ) :
    W a n hn (s + 1) - W a n hn s ≤ if Good a n s then (1 : ℝ) else 0 := by
  by_cases g : Good a n s
  · rw [if_pos g]
    have h1 : W a n hn (s + 1) ≤ P a (s + 1 + 0) := W_le hn (s + 1) hn
    rw [Nat.add_zero] at h1
    have h2 : P a (s + 1) = P a s + a s := by
      unfold P
      exact Finset.sum_range_succ a s
    have h3 : P a s ≤ W a n hn s := by
      apply le_W
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | hp
      · rw [h0, Nat.add_zero]
      · rw [P_add]
        have := g j hp (le_of_lt hj)
        linarith
    have h4 := hle s
    linarith
  · rw [if_neg g]
    unfold Good at g
    push_neg at g
    obtain ⟨k, k1, kn, hk⟩ := g
    have full : P a (s + n) = P a s + P a n := by
      rw [Nat.add_comm s n, P_period a n hper s]
      ring
    have hk' : P a (s + k) ≤ P a s := by
      rw [P_add]
      linarith
    have kl : k < n := by
      rcases Nat.lt_or_ge k n with h | h
      · exact h
      · exfalso
        have e : k = n := le_antisymm kn h
        rw [e] at hk'
        linarith
    obtain ⟨j0, hj0, e0⟩ := W_attained (a := a) hn s
    have goal : W a n hn (s + 1) ≤ W a n hn s := by
      rcases Nat.eq_zero_or_pos j0 with h0 | hp
      · have h5 : W a n hn (s + 1) ≤ P a (s + 1 + (k - 1)) := W_le hn (s + 1) (by omega)
        have e5 : s + 1 + (k - 1) = s + k := by omega
        rw [e5] at h5
        rw [h0, Nat.add_zero] at e0
        linarith
      · have h5 : W a n hn (s + 1) ≤ P a (s + 1 + (j0 - 1)) := W_le hn (s + 1) (by omega)
        have e5 : s + 1 + (j0 - 1) = s + j0 := by omega
        rw [e5] at h5
        linarith
    linarith

/-- **Rotation lemma.** With period `n`, increments at most `1` and positive total `D`, at least
`D` of the `n` starting positions have all partial sums up to the period strictly positive. -/
theorem rotation_lemma (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hper : ∀ i, a (i + n) = a i)
    (hle : ∀ i, a i ≤ 1) (hD : 0 < ∑ j ∈ range n, a j) :
    ∑ j ∈ range n, a j ≤ (((range n).filter (Good a n)).card : ℝ) := by
  have hD' : 0 < P a n := hD
  have tel : ∑ s ∈ range n, (W a n hn (s + 1) - W a n hn s) = W a n hn n - W a n hn 0 :=
    Finset.sum_range_sub (fun s => W a n hn s) n
  have hW := W_period (a := a) hn hper
  have bound : ∑ s ∈ range n, (W a n hn (s + 1) - W a n hn s) ≤
      ∑ s ∈ range n, (if Good a n s then (1 : ℝ) else 0) :=
    Finset.sum_le_sum (fun s _ => key hn hper hle hD' s)
  have count : ∑ s ∈ range n, (if Good a n s then (1 : ℝ) else 0) =
      (((range n).filter (Good a n)).card : ℝ) := by
    first
      | exact Finset.sum_boole _ _
      | simp
  have e : ∑ j ∈ range n, a j = P a n := rfl
  rw [e]
  linarith

#print axioms rotation_lemma

end

end CollatzConjecture.CyclicRotationLemma
