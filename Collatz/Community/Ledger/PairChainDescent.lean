import Mathlib

/-!
# Pair-chain descent: every `(0, b)` reaches the merge state

The folded pair chain of note n-40799f2529 tracks two shortcut orbits through
`z' = 3^m z + b` (with `z = n + 1`). Its coin is the parity of the primary orbit
(`false` = even). Reaching `(0, 0)` is exactly an equal-clock merge with the
right odd-count gap. This file proves the deterministic core of the measure-one
merge theorem: from every state `(0, b)` some coin word reaches `(0, 0)`.
-/

namespace CollatzConjecture.PairChainDescent

/-- One step of the folded pair chain. -/
def step : ℕ × ℤ → Bool → ℕ × ℤ
  | (m, b), c =>
    if b % 2 = 0 then
      (if c = false then (m, 3 * b / 2) else (m, (b + 1 - 3 ^ m) / 2))
    else if c = true then (m + 1, 3 * (b - 3 ^ m) / 2)
    else if 1 ≤ m then (m - 1, (b + 1) / 2)
    else (1, -3 * (b + 1) / 2)

theorem e1 (m : ℕ) (b b' : ℤ) (h : b % 2 = 0) (h' : 2 * b' = b + 1 - 3 ^ m) :
    step (m, b) true = (m, b') := by
  simp only [step, h, ite_true]; simp; omega

theorem o1 (m : ℕ) (b b' : ℤ) (h : b % 2 = 1) (h' : 2 * b' = 3 * (b - 3 ^ m)) :
    step (m, b) true = (m + 1, b') := by
  have : ¬ b % 2 = 0 := by omega
  simp only [step, this, ite_false, ite_true]; simp; omega

theorem o0 (m : ℕ) (b b' : ℤ) (h : b % 2 = 1) (hm : 1 ≤ m) (h' : 2 * b' = b + 1) :
    step (m, b) false = (m - 1, b') := by
  have : ¬ b % 2 = 0 := by omega
  simp only [step, this, ite_false, hm, ite_true]; simp; omega

theorem oz (b b' : ℤ) (h : b % 2 = 1) (h' : 2 * b' = -3 * (b + 1)) :
    step (0, b) false = (1, b') := by
  have : ¬ b % 2 = 0 := by omega
  simp only [step, this, ite_false]; simp; omega

/-- **Descent.** From `(0, b)` with `|b| ≥ 2` a coin word of length at most four
returns to `m = 0` with a strictly smaller `|b|`. -/
theorem descent (b : ℤ) (hb : 2 ≤ b.natAbs) :
    ∃ (w : List Bool) (b' : ℤ), w.foldl step (0, b) = (0, b') ∧ b'.natAbs < b.natAbs := by
  obtain ⟨q, r, hr, hr16, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 16 ∧ b = 16 * q + r :=
    ⟨b / 16, b % 16, by omega, by omega, by omega⟩
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨
      r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · refine ⟨[true], (8*q), ?_, by omega⟩
    simp only [List.foldl]
    rw [e1 0 (16 * q + 0) (8*q) (by omega) (by norm_num; omega)]
  · refine ⟨[true, true, false], (6*q), ?_, by omega⟩
    simp only [List.foldl]
    rw [o1 0 (16 * q + 1) (24*q) (by omega) (by norm_num; omega)]
    rw [e1 1 (24*q) (12*q - 1) (by omega) (by norm_num; omega)]
    rw [o0 1 (12*q - 1) (6*q) (by omega) (by norm_num) (by omega)]
  · refine ⟨[true], (8*q + 1), ?_, by omega⟩
    simp only [List.foldl]
    rw [e1 0 (16 * q + 2) (8*q + 1) (by omega) (by norm_num; omega)]
  · refine ⟨[false, true, true, false], (-3*q - 1), ?_, by omega⟩
    simp only [List.foldl]
    rw [oz (16 * q + 3) (-24*q - 6) (by omega) (by omega)]
    rw [e1 1 (-24*q - 6) (-12*q - 4) (by omega) (by norm_num; omega)]
    rw [e1 1 (-12*q - 4) (-6*q - 3) (by omega) (by norm_num; omega)]
    rw [o0 1 (-6*q - 3) (-3*q - 1) (by omega) (by norm_num) (by omega)]
  · refine ⟨[true], (8*q + 2), ?_, by omega⟩
    simp only [List.foldl]
    rw [e1 0 (16 * q + 4) (8*q + 2) (by omega) (by norm_num; omega)]
  · refine ⟨[false, false], (-12*q - 4), ?_, by omega⟩
    simp only [List.foldl]
    rw [oz (16 * q + 5) (-24*q - 9) (by omega) (by omega)]
    rw [o0 1 (-24*q - 9) (-12*q - 4) (by omega) (by norm_num) (by omega)]
  · refine ⟨[true], (8*q + 3), ?_, by omega⟩
    simp only [List.foldl]
    rw [e1 0 (16 * q + 6) (8*q + 3) (by omega) (by norm_num; omega)]
  · refine ⟨[false, true, false], (-6*q - 3), ?_, by omega⟩
    simp only [List.foldl]
    rw [oz (16 * q + 7) (-24*q - 12) (by omega) (by omega)]
    rw [e1 1 (-24*q - 12) (-12*q - 7) (by omega) (by norm_num; omega)]
    rw [o0 1 (-12*q - 7) (-6*q - 3) (by omega) (by norm_num) (by omega)]
  · refine ⟨[true], (8*q + 4), ?_, by omega⟩
    simp only [List.foldl]
    rw [e1 0 (16 * q + 8) (8*q + 4) (by omega) (by norm_num; omega)]
  · refine ⟨[true, true, false], (6*q + 3), ?_, by omega⟩
    simp only [List.foldl]
    rw [o1 0 (16 * q + 9) (24*q + 12) (by omega) (by norm_num; omega)]
    rw [e1 1 (24*q + 12) (12*q + 5) (by omega) (by norm_num; omega)]
    rw [o0 1 (12*q + 5) (6*q + 3) (by omega) (by norm_num) (by omega)]
  · refine ⟨[true], (8*q + 5), ?_, by omega⟩
    simp only [List.foldl]
    rw [e1 0 (16 * q + 10) (8*q + 5) (by omega) (by norm_num; omega)]
  · refine ⟨[true, false], (12*q + 8), ?_, by omega⟩
    simp only [List.foldl]
    rw [o1 0 (16 * q + 11) (24*q + 15) (by omega) (by norm_num; omega)]
    rw [o0 1 (24*q + 15) (12*q + 8) (by omega) (by norm_num) (by omega)]
  · refine ⟨[true], (8*q + 6), ?_, by omega⟩
    simp only [List.foldl]
    rw [e1 0 (16 * q + 12) (8*q + 6) (by omega) (by norm_num; omega)]
  · refine ⟨[true, true, true, false], (3*q + 2), ?_, by omega⟩
    simp only [List.foldl]
    rw [o1 0 (16 * q + 13) (24*q + 18) (by omega) (by norm_num; omega)]
    rw [e1 1 (24*q + 18) (12*q + 8) (by omega) (by norm_num; omega)]
    rw [e1 1 (12*q + 8) (6*q + 3) (by omega) (by norm_num; omega)]
    rw [o0 1 (6*q + 3) (3*q + 2) (by omega) (by norm_num) (by omega)]
  · refine ⟨[true], (8*q + 7), ?_, by omega⟩
    simp only [List.foldl]
    rw [e1 0 (16 * q + 14) (8*q + 7) (by omega) (by norm_num; omega)]
  · refine ⟨[false, true, false], (-6*q - 6), ?_, by omega⟩
    simp only [List.foldl]
    rw [oz (16 * q + 15) (-24*q - 24) (by omega) (by omega)]
    rw [e1 1 (-24*q - 24) (-12*q - 13) (by omega) (by norm_num; omega)]
    rw [o0 1 (-12*q - 13) (-6*q - 6) (by omega) (by norm_num) (by omega)]

/-- **Every `(0, b)` reaches the merge state `(0, 0)`.** -/
theorem reach (b : ℤ) : ∃ w : List Bool, w.foldl step (0, b) = (0, 0) := by
  induction h : b.natAbs using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    subst h
    by_cases hb : 2 ≤ b.natAbs
    · obtain ⟨w, b', hw, hlt⟩ := descent b hb
      obtain ⟨w', hw'⟩ := ih _ hlt b' rfl
      exact ⟨w ++ w', by rw [List.foldl_append, hw, hw']⟩
    · have : b = 0 ∨ b = 1 ∨ b = -1 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨[], rfl⟩
      · refine ⟨[true, true, false], ?_⟩
        simp only [List.foldl]
        rw [o1 0 1 0 (by omega) (by norm_num), e1 1 0 (-1) (by omega) (by norm_num),
          o0 1 (-1) 0 (by omega) (by norm_num) (by omega)]
      · refine ⟨[false, true, false], ?_⟩
        simp only [List.foldl]
        rw [oz (-1) 0 (by omega) (by omega), e1 1 0 (-1) (by omega) (by norm_num),
          o0 1 (-1) 0 (by omega) (by norm_num) (by omega)]

end CollatzConjecture.PairChainDescent
