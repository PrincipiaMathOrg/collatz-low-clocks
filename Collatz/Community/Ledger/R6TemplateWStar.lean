import Mathlib

/-!
# The s=7 R6 template `W* = D D D D R10 O H O H Ri7 O D`

Partial ops on `ℕ`: `D x = 2x`; `H x = x/2` (even `x`); `O x = (3x+1)/2` (odd `x`);
`R j x = 1 + 3^j x` (`3 ∤ x`); `Ri j x = (x-1)/3^j` (`x ≡ 1 mod 3^j`).
`W*` sends `y` to `729y + 1` exactly when `y` is odd and `3 ∤ y`, through the intermediates
`16y, 944784y+1, 1417176y+2, 708588y+1, 1062882y+2, 531441y+1, 243y, (729y+1)/2`.
-/

namespace CollatzConjecture.R6TemplateWStar

inductive Op where
  | D | H | O | R (j : ℕ) | Ri (j : ℕ)

/-- One op, `none` when its side condition fails. -/
def step : Op → ℕ → Option ℕ
  | .D, x => some (2 * x)
  | .H, x => if x % 2 = 0 then some (x / 2) else none
  | .O, x => if x % 2 = 1 then some ((3 * x + 1) / 2) else none
  | .R j, x => if x % 3 ≠ 0 then some (1 + 3 ^ j * x) else none
  | .Ri j, x => if x % 3 ^ j = 1 then some ((x - 1) / 3 ^ j) else none

/-- Run a word head-first. -/
def run : List Op → ℕ → Option ℕ
  | [], x => some x
  | o :: w, x => (step o x).bind (run w)

theorem run_cons {o : Op} {w : List Op} {x x' : ℕ} (h : step o x = some x') :
    run (o :: w) x = run w x' := by simp [run, h]

theorem run_cons_none {o : Op} {w : List Op} {x : ℕ} (h : step o x = none) :
    run (o :: w) x = none := by simp [run, h]

theorem run_cons_eq {o : Op} {w : List Op} {x x' x'' : ℕ} (h : step o x = some x'')
    (e : x'' = x') : run (o :: w) x = run w x' := by rw [run_cons h, e]

theorem step_H {x : ℕ} (h : x % 2 = 0) : step .H x = some (x / 2) := if_pos h
theorem step_O {x : ℕ} (h : x % 2 = 1) : step .O x = some ((3 * x + 1) / 2) := if_pos h
theorem step_O_none {x : ℕ} (h : ¬ x % 2 = 1) : step .O x = none := if_neg h
theorem step_R {j x : ℕ} (h : x % 3 ≠ 0) : step (.R j) x = some (1 + 3 ^ j * x) := if_pos h
theorem step_R_none {j x : ℕ} (h : ¬ x % 3 ≠ 0) : step (.R j) x = none := if_neg h
theorem step_Ri {j x : ℕ} (h : x % 3 ^ j = 1) : step (.Ri j) x = some ((x - 1) / 3 ^ j) :=
  if_pos h

/-- The template `W*`. -/
def Wstar : List Op := [.D, .D, .D, .D, .R 10, .O, .H, .O, .H, .Ri 7, .O, .D]

/-- `W*` is valid exactly at odd `y` with `3 ∤ y`, and then composes to `y ↦ 729y + 1`. -/
theorem run_Wstar (y : ℕ) :
    run Wstar y = if y % 2 = 1 ∧ y % 3 ≠ 0 then some (729 * y + 1) else none := by
  unfold Wstar
  rw [run_cons_eq (o := .D) (x := y) rfl (show 2 * y = 2 * y from rfl),
    run_cons_eq (o := .D) (x := 2 * y) rfl (show 2 * (2 * y) = 4 * y by ring),
    run_cons_eq (o := .D) (x := 4 * y) rfl (show 2 * (4 * y) = 8 * y by ring),
    run_cons_eq (o := .D) (x := 8 * y) rfl (show 2 * (8 * y) = 16 * y by ring)]
  by_cases h3 : y % 3 = 0
  · rw [run_cons_none (step_R_none (x := 16 * y) (by omega)), if_neg (by omega)]
  rw [run_cons_eq (step_R (x := 16 * y) (j := 10) (by omega))
      (show 1 + 3 ^ 10 * (16 * y) = 944784 * y + 1 by ring),
    run_cons_eq (step_O (x := 944784 * y + 1) (by omega))
      (show (3 * (944784 * y + 1) + 1) / 2 = 1417176 * y + 2 by omega),
    run_cons_eq (step_H (x := 1417176 * y + 2) (by omega))
      (show (1417176 * y + 2) / 2 = 708588 * y + 1 by omega),
    run_cons_eq (step_O (x := 708588 * y + 1) (by omega))
      (show (3 * (708588 * y + 1) + 1) / 2 = 1062882 * y + 2 by omega),
    run_cons_eq (step_H (x := 1062882 * y + 2) (by omega))
      (show (1062882 * y + 2) / 2 = 531441 * y + 1 by omega),
    run_cons_eq (step_Ri (x := 531441 * y + 1) (j := 7)
        (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega))
      (show (531441 * y + 1 - 1) / 3 ^ 7 = 243 * y by
        rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
  by_cases h2 : y % 2 = 1
  · rw [run_cons_eq (step_O (x := 243 * y) (by omega))
        (show (3 * (243 * y) + 1) / 2 = (729 * y + 1) / 2 by
          rw [show 3 * (243 * y) = 729 * y by ring]),
      run_cons_eq (o := .D) (x := (729 * y + 1) / 2) rfl
        (show 2 * ((729 * y + 1) / 2) = 729 * y + 1 by omega),
      if_pos ⟨h2, h3⟩]
    rfl
  · rw [run_cons_none (step_O_none (x := 243 * y) (by omega)), if_neg (by omega)]

end CollatzConjecture.R6TemplateWStar
