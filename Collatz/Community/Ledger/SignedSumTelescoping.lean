import Mathlib

/-!
Signed-sum telescoping clause + defect identity + tail split
(thinking-g), abstract finite lemmas.

For signed terms `T : Fin m → ℝ` (in the application
`T_j = law_j · (D R^(m-1-j) f)`), let
`P = ∑ max(T_j,0)`, `N = ∑ max(-T_j,0)`, `S = ∑ |T_j|`.
Then `max(P,N) ≤ S`, the defect identity
`max(P,N) = S - min(P,N)` holds (since `P + N = S`), and
`S ≤ brow` whenever each `|T_j|` is bounded by its row-abs
term — which follows from nonnegative laws by the triangle
inequality.  Finally `S` splits over any finite grid predicate
(e.g. `j + k < 60`) into finite part plus explicit tail, and
`finite + tail ≤ F + eps` implies `S ≤ F + eps`.

Honest scope: abstract finite algebra only; no row-stochastic
assumption, no census, persistence not established.  Distinct
from the landed row-abs clauses (lean-f81e7de8cb09).
-/

namespace CollatzConjecture.SignedSumTelescoping

open Finset

variable {m : ℕ} (T : Fin m → ℝ)

/-- Positive part sum. -/
def posSum : ℝ := ∑ j, max (T j) 0

/-- Negative part sum. -/
def negSum : ℝ := ∑ j, max (-T j) 0

/-- Absolute sum `S_m`. -/
def absSum : ℝ := ∑ j, |T j|

theorem pos_add_neg : posSum T + negSum T = absSum T := by
  rw [posSum, negSum, absSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases le_total 0 (T j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
    ring

/-- (1a) `max(P,N) ≤ S_m`. -/
theorem max_pos_neg_le_absSum : max (posSum T) (negSum T) ≤ absSum T := by
  have hP : posSum T ≤ absSum T := by
    apply Finset.sum_le_sum
    intro j _
    exact max_le (le_abs_self (T j)) (abs_nonneg _)
  have hN : negSum T ≤ absSum T := by
    apply Finset.sum_le_sum
    intro j _
    have h1 : max (-T j) 0 ≤ |T j| := by
      rcases le_total 0 (T j) with h | h
      · rw [max_eq_right (by linarith)]; exact abs_nonneg _
      · rw [max_eq_left (by linarith), abs_of_nonpos h]
    exact h1
  exact max_le hP hN

/-- (2) Defect identity `max(P,N) = S_m - min(P,N)`. -/
theorem defect_identity :
    max (posSum T) (negSum T) = absSum T - min (posSum T) (negSum T) := by
  have h := pos_add_neg T
  rcases le_total (posSum T) (negSum T) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]; linarith
  · rw [max_eq_left hle, min_eq_right hle]; linarith

/-- Row-abs bound from nonnegative laws: `|∑ law_s v_s| ≤ ∑ law_s |v_s|`. -/
theorem abs_dot_le {n : ℕ} (law v : Fin n → ℝ)
    (hlaw : ∀ s, 0 ≤ law s) :
    |∑ s, law s * v s| ≤ ∑ s, law s * |v s| := by
  calc |∑ s, law s * v s| ≤ ∑ s, |law s * v s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, law s * |v s| := by
        apply Finset.sum_congr rfl
        intro s _
        rw [abs_mul, abs_of_nonneg (hlaw s)]

/-- (1b) `S_m ≤ brow_m` from per-term row-abs bounds. -/
theorem absSum_le_brow (browTerm : Fin m → ℝ)
    (h : ∀ j, |T j| ≤ browTerm j) :
    absSum T ≤ ∑ j, browTerm j :=
  Finset.sum_le_sum fun j _ => h j

/-- (1) Combined: `max(P,N) ≤ S_m ≤ brow_m`. -/
theorem max_le_absSum_le_brow (browTerm : Fin m → ℝ)
    (h : ∀ j, |T j| ≤ browTerm j) :
    max (posSum T) (negSum T) ≤ absSum T ∧
      absSum T ≤ ∑ j, browTerm j :=
  ⟨max_pos_neg_le_absSum T, absSum_le_brow T browTerm h⟩

/-- (3) Grid tail split: `S_m = finite + tail` over any predicate
(e.g. `fun j => j.val + k < 60`), and the bound transfers. -/
theorem tail_split (grid : Fin m → Prop) [DecidablePred grid]
    (F eps : ℝ)
    (hbound : (∑ j ∈ Finset.univ.filter grid, |T j|) +
      (∑ j ∈ Finset.univ.filter (fun j => ¬ grid j), |T j|) ≤ F + eps) :
    absSum T = (∑ j ∈ Finset.univ.filter grid, |T j|) +
      (∑ j ∈ Finset.univ.filter (fun j => ¬ grid j), |T j|) ∧
    absSum T ≤ F + eps := by
  have hsplit : absSum T = (∑ j ∈ Finset.univ.filter grid, |T j|) +
      (∑ j ∈ Finset.univ.filter (fun j => ¬ grid j), |T j|) := by
    rw [absSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ grid]
  exact ⟨hsplit, hsplit.symm ▸ hbound⟩

end CollatzConjecture.SignedSumTelescoping
