import Mathlib

/-!
# Direct s ≥ 6 paths A and D (n-9fb9ef4dc5, n-ce5da73ccf)

Path A `O H H H R6 H O O O H O O D D D Ri6 D Oi D D Oi Oi Oi Oi` composes `x ↦ 3x` and is
valid exactly for `x ≡ 1477 mod 2048`; path D
`O H H H R6 H O O O O H H O D D D Ri6 D D Oi D D Oi Oi Oi Oi` composes `x ↦ 3x` and is valid
exactly for `x ≡ 3269 mod 4096`. Proofs split on `x mod 2^k` along the path and track each
intermediate as `(a x + b)/c`.
-/

namespace CollatzConjecture.S6DirectPathsAD

/-- Ops of n-9fb9ef4dc5/n-ce5da73ccf on `ℕ`, `none` when the side condition fails:
`D x = 2x`; `H x = x/2` (`x` even); `O x = (3x+1)/2` (`x` odd); `Oi x = (2x-1)/3`
(`x ≡ 2 mod 3`); `R j x = 1 + 3^j x` (`3 ∤ x`); `Ri j x = (x-1)/3^j` (`x ≡ 1 mod 3^j`). -/
inductive Op where
  | D | H | O | Oi | R (j : ℕ) | Ri (j : ℕ)

def step : Op → ℕ → Option ℕ
  | .D, x => some (2 * x)
  | .H, x => if x % 2 = 0 then some (x / 2) else none
  | .O, x => if x % 2 = 1 then some ((3 * x + 1) / 2) else none
  | .Oi, x => if x % 3 = 2 then some ((2 * x - 1) / 3) else none
  | .R j, x => if x % 3 ≠ 0 then some (1 + 3 ^ j * x) else none
  | .Ri j, x => if x % 3 ^ j = 1 then some ((x - 1) / 3 ^ j) else none

/-- Run a path head-first. -/
def run : List Op → ℕ → Option ℕ
  | [], x => some x
  | o :: w, x => (step o x).bind (run w)

theorem run_cons_eq {o : Op} {w : List Op} {x x' x'' : ℕ} (h : step o x = some x'')
    (e : x'' = x') : run (o :: w) x = run w x' := by simp [run, h, e]

theorem run_cons_none {o : Op} {w : List Op} {x : ℕ} (h : step o x = none) :
    run (o :: w) x = none := by simp [run, h]

theorem step_H {x : ℕ} (h : x % 2 = 0) : step .H x = some (x / 2) := by simp [step, h]
theorem step_H_none {x : ℕ} (h : ¬ x % 2 = 0) : step .H x = none := by simp [step, h]
theorem step_O {x : ℕ} (h : x % 2 = 1) : step .O x = some ((3 * x + 1) / 2) := by
  simp [step, h]
theorem step_O_none {x : ℕ} (h : ¬ x % 2 = 1) : step .O x = none := by simp [step, h]
theorem step_Oi {x : ℕ} (h : x % 3 = 2) : step .Oi x = some ((2 * x - 1) / 3) := by
  simp [step, h]
theorem step_Oi_none {x : ℕ} (h : ¬ x % 3 = 2) : step .Oi x = none := by simp [step, h]
theorem step_R {j x : ℕ} (h : x % 3 ≠ 0) : step (.R j) x = some (1 + 3 ^ j * x) := by
  simp [step, h]
theorem step_R_none {j x : ℕ} (h : ¬ x % 3 ≠ 0) : step (.R j) x = none := by
  simp only [step]; exact if_neg h
theorem step_Ri {j x : ℕ} (h : x % 3 ^ j = 1) : step (.Ri j) x = some ((x - 1) / 3 ^ j) := by
  simp [step, h]
theorem step_Ri_none {j x : ℕ} (h : ¬ x % 3 ^ j = 1) : step (.Ri j) x = none := by
  simp [step, h]

/-- Path A. -/
def pathA : List Op := [.O, .H, .H, .H, (.R 6), .H, .O, .O, .O, .H, .O, .O, .D, .D, .D, (.Ri 6), .D, .Oi, .D, .D, .Oi, .Oi, .Oi, .Oi]

set_option maxHeartbeats 0 in
/-- `pathA` is valid exactly for `x % 2048 = 1477`, and then composes to `x ↦ 3x`. -/
theorem run_pathA (x : ℕ) :
    run pathA x = if x % 2048 = 1477 then some (3 * x) else none := by
  unfold pathA
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h1 | h1
  · rw [run_cons_none (step_O_none (x := x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_O (x := x) (by omega))
        (show (3 * (x) + 1) / 2 = (3 * x + 1) / 2 by omega)]
    rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h2 | h2
    · rw [run_cons_eq (step_H (x := (3 * x + 1) / 2) (by omega))
          (show ((3 * x + 1) / 2) / 2 = (3 * x + 1) / 4 by omega)]
      rcases (show x % 8 = 1 ∨ x % 8 = 5 by omega) with h3 | h3
      · rw [run_cons_none (step_H_none (x := (3 * x + 1) / 4) (by omega)), if_neg (by omega)]
      · rw [run_cons_eq (step_H (x := (3 * x + 1) / 4) (by omega))
            (show ((3 * x + 1) / 4) / 2 = (3 * x + 1) / 8 by omega)]
        rcases (show x % 16 = 5 ∨ x % 16 = 13 by omega) with h4 | h4
        · rw [run_cons_eq (step_H (x := (3 * x + 1) / 8) (by omega))
              (show ((3 * x + 1) / 8) / 2 = (3 * x + 1) / 16 by omega)]
          rw [run_cons_eq (step_R (j := 6) (x := (3 * x + 1) / 16) (by omega))
              (show 1 + 3 ^ 6 * ((3 * x + 1) / 16) = (2187 * x + 745) / 16 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
          rcases (show x % 32 = 5 ∨ x % 32 = 21 by omega) with h5 | h5
          · rw [run_cons_eq (step_H (x := (2187 * x + 745) / 16) (by omega))
                (show ((2187 * x + 745) / 16) / 2 = (2187 * x + 745) / 32 by omega)]
            rcases (show x % 64 = 5 ∨ x % 64 = 37 by omega) with h6 | h6
            · rw [run_cons_eq (step_O (x := (2187 * x + 745) / 32) (by omega))
                  (show (3 * ((2187 * x + 745) / 32) + 1) / 2 = (6561 * x + 2267) / 64 by omega)]
              rcases (show x % 128 = 5 ∨ x % 128 = 69 by omega) with h7 | h7
              · rw [run_cons_none (step_O_none (x := (6561 * x + 2267) / 64) (by omega)), if_neg (by omega)]
              · rw [run_cons_eq (step_O (x := (6561 * x + 2267) / 64) (by omega))
                    (show (3 * ((6561 * x + 2267) / 64) + 1) / 2 = (19683 * x + 6865) / 128 by omega)]
                rcases (show x % 256 = 69 ∨ x % 256 = 197 by omega) with h8 | h8
                · rw [run_cons_none (step_O_none (x := (19683 * x + 6865) / 128) (by omega)), if_neg (by omega)]
                · rw [run_cons_eq (step_O (x := (19683 * x + 6865) / 128) (by omega))
                      (show (3 * ((19683 * x + 6865) / 128) + 1) / 2 = (59049 * x + 20723) / 256 by omega)]
                  rcases (show x % 512 = 197 ∨ x % 512 = 453 by omega) with h9 | h9
                  · rw [run_cons_none (step_H_none (x := (59049 * x + 20723) / 256) (by omega)), if_neg (by omega)]
                  · rw [run_cons_eq (step_H (x := (59049 * x + 20723) / 256) (by omega))
                        (show ((59049 * x + 20723) / 256) / 2 = (59049 * x + 20723) / 512 by omega)]
                    rcases (show x % 1024 = 453 ∨ x % 1024 = 965 by omega) with h10 | h10
                    · rw [run_cons_eq (step_O (x := (59049 * x + 20723) / 512) (by omega))
                          (show (3 * ((59049 * x + 20723) / 512) + 1) / 2 = (177147 * x + 62681) / 1024 by omega)]
                      rcases (show x % 2048 = 453 ∨ x % 2048 = 1477 by omega) with h11 | h11
                      · rw [run_cons_none (step_O_none (x := (177147 * x + 62681) / 1024) (by omega)), if_neg (by omega)]
                      · rw [run_cons_eq (step_O (x := (177147 * x + 62681) / 1024) (by omega))
                            (show (3 * ((177147 * x + 62681) / 1024) + 1) / 2 = (531441 * x + 189067) / 2048 by omega)]
                        rw [run_cons_eq (o := .D) (x := (531441 * x + 189067) / 2048) rfl (show 2 * ((531441 * x + 189067) / 2048) = (531441 * x + 189067) / 1024 by omega)]
                        rw [run_cons_eq (o := .D) (x := (531441 * x + 189067) / 1024) rfl (show 2 * ((531441 * x + 189067) / 1024) = (531441 * x + 189067) / 512 by omega)]
                        rw [run_cons_eq (o := .D) (x := (531441 * x + 189067) / 512) rfl (show 2 * ((531441 * x + 189067) / 512) = (531441 * x + 189067) / 256 by omega)]
                        rw [run_cons_eq (step_Ri (j := 6) (x := (531441 * x + 189067) / 256) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega))
                            (show (((531441 * x + 189067) / 256) - 1) / 3 ^ 6 = (729 * x + 259) / 256 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                        rw [run_cons_eq (o := .D) (x := (729 * x + 259) / 256) rfl (show 2 * ((729 * x + 259) / 256) = (729 * x + 259) / 128 by omega)]
                        rw [run_cons_eq (step_Oi (x := (729 * x + 259) / 128) (by omega))
                            (show (2 * ((729 * x + 259) / 128) - 1) / 3 = (243 * x + 65) / 64 by omega)]
                        rw [run_cons_eq (o := .D) (x := (243 * x + 65) / 64) rfl (show 2 * ((243 * x + 65) / 64) = (243 * x + 65) / 32 by omega)]
                        rw [run_cons_eq (o := .D) (x := (243 * x + 65) / 32) rfl (show 2 * ((243 * x + 65) / 32) = (243 * x + 65) / 16 by omega)]
                        rw [run_cons_eq (step_Oi (x := (243 * x + 65) / 16) (by omega))
                            (show (2 * ((243 * x + 65) / 16) - 1) / 3 = (81 * x + 19) / 8 by omega)]
                        rw [run_cons_eq (step_Oi (x := (81 * x + 19) / 8) (by omega))
                            (show (2 * ((81 * x + 19) / 8) - 1) / 3 = (27 * x + 5) / 4 by omega)]
                        rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                            (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                        rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                            (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                        rw [if_pos (by omega)]
                        show some (3 * x) = some (3 * x)
                        rfl
                    · rw [run_cons_none (step_O_none (x := (59049 * x + 20723) / 512) (by omega)), if_neg (by omega)]
            · rw [run_cons_none (step_O_none (x := (2187 * x + 745) / 32) (by omega)), if_neg (by omega)]
          · rw [run_cons_none (step_H_none (x := (2187 * x + 745) / 16) (by omega)), if_neg (by omega)]
        · rw [run_cons_none (step_H_none (x := (3 * x + 1) / 8) (by omega)), if_neg (by omega)]
    · rw [run_cons_none (step_H_none (x := (3 * x + 1) / 2) (by omega)), if_neg (by omega)]

/-- Path D. -/
def pathD : List Op := [.O, .H, .H, .H, (.R 6), .H, .O, .O, .O, .O, .H, .H, .O, .D, .D, .D, (.Ri 6), .D, .D, .Oi, .D, .D, .Oi, .Oi, .Oi, .Oi]

set_option maxHeartbeats 0 in
/-- `pathD` is valid exactly for `x % 4096 = 3269`, and then composes to `x ↦ 3x`. -/
theorem run_pathD (x : ℕ) :
    run pathD x = if x % 4096 = 3269 then some (3 * x) else none := by
  unfold pathD
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h12 | h12
  · rw [run_cons_none (step_O_none (x := x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_O (x := x) (by omega))
        (show (3 * (x) + 1) / 2 = (3 * x + 1) / 2 by omega)]
    rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h13 | h13
    · rw [run_cons_eq (step_H (x := (3 * x + 1) / 2) (by omega))
          (show ((3 * x + 1) / 2) / 2 = (3 * x + 1) / 4 by omega)]
      rcases (show x % 8 = 1 ∨ x % 8 = 5 by omega) with h14 | h14
      · rw [run_cons_none (step_H_none (x := (3 * x + 1) / 4) (by omega)), if_neg (by omega)]
      · rw [run_cons_eq (step_H (x := (3 * x + 1) / 4) (by omega))
            (show ((3 * x + 1) / 4) / 2 = (3 * x + 1) / 8 by omega)]
        rcases (show x % 16 = 5 ∨ x % 16 = 13 by omega) with h15 | h15
        · rw [run_cons_eq (step_H (x := (3 * x + 1) / 8) (by omega))
              (show ((3 * x + 1) / 8) / 2 = (3 * x + 1) / 16 by omega)]
          rw [run_cons_eq (step_R (j := 6) (x := (3 * x + 1) / 16) (by omega))
              (show 1 + 3 ^ 6 * ((3 * x + 1) / 16) = (2187 * x + 745) / 16 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
          rcases (show x % 32 = 5 ∨ x % 32 = 21 by omega) with h16 | h16
          · rw [run_cons_eq (step_H (x := (2187 * x + 745) / 16) (by omega))
                (show ((2187 * x + 745) / 16) / 2 = (2187 * x + 745) / 32 by omega)]
            rcases (show x % 64 = 5 ∨ x % 64 = 37 by omega) with h17 | h17
            · rw [run_cons_eq (step_O (x := (2187 * x + 745) / 32) (by omega))
                  (show (3 * ((2187 * x + 745) / 32) + 1) / 2 = (6561 * x + 2267) / 64 by omega)]
              rcases (show x % 128 = 5 ∨ x % 128 = 69 by omega) with h18 | h18
              · rw [run_cons_none (step_O_none (x := (6561 * x + 2267) / 64) (by omega)), if_neg (by omega)]
              · rw [run_cons_eq (step_O (x := (6561 * x + 2267) / 64) (by omega))
                    (show (3 * ((6561 * x + 2267) / 64) + 1) / 2 = (19683 * x + 6865) / 128 by omega)]
                rcases (show x % 256 = 69 ∨ x % 256 = 197 by omega) with h19 | h19
                · rw [run_cons_none (step_O_none (x := (19683 * x + 6865) / 128) (by omega)), if_neg (by omega)]
                · rw [run_cons_eq (step_O (x := (19683 * x + 6865) / 128) (by omega))
                      (show (3 * ((19683 * x + 6865) / 128) + 1) / 2 = (59049 * x + 20723) / 256 by omega)]
                  rcases (show x % 512 = 197 ∨ x % 512 = 453 by omega) with h20 | h20
                  · rw [run_cons_eq (step_O (x := (59049 * x + 20723) / 256) (by omega))
                        (show (3 * ((59049 * x + 20723) / 256) + 1) / 2 = (177147 * x + 62425) / 512 by omega)]
                    rcases (show x % 1024 = 197 ∨ x % 1024 = 709 by omega) with h21 | h21
                    · rw [run_cons_eq (step_H (x := (177147 * x + 62425) / 512) (by omega))
                          (show ((177147 * x + 62425) / 512) / 2 = (177147 * x + 62425) / 1024 by omega)]
                      rcases (show x % 2048 = 197 ∨ x % 2048 = 1221 by omega) with h22 | h22
                      · rw [run_cons_none (step_H_none (x := (177147 * x + 62425) / 1024) (by omega)), if_neg (by omega)]
                      · rw [run_cons_eq (step_H (x := (177147 * x + 62425) / 1024) (by omega))
                            (show ((177147 * x + 62425) / 1024) / 2 = (177147 * x + 62425) / 2048 by omega)]
                        rcases (show x % 4096 = 1221 ∨ x % 4096 = 3269 by omega) with h23 | h23
                        · rw [run_cons_none (step_O_none (x := (177147 * x + 62425) / 2048) (by omega)), if_neg (by omega)]
                        · rw [run_cons_eq (step_O (x := (177147 * x + 62425) / 2048) (by omega))
                              (show (3 * ((177147 * x + 62425) / 2048) + 1) / 2 = (531441 * x + 189323) / 4096 by omega)]
                          rw [run_cons_eq (o := .D) (x := (531441 * x + 189323) / 4096) rfl (show 2 * ((531441 * x + 189323) / 4096) = (531441 * x + 189323) / 2048 by omega)]
                          rw [run_cons_eq (o := .D) (x := (531441 * x + 189323) / 2048) rfl (show 2 * ((531441 * x + 189323) / 2048) = (531441 * x + 189323) / 1024 by omega)]
                          rw [run_cons_eq (o := .D) (x := (531441 * x + 189323) / 1024) rfl (show 2 * ((531441 * x + 189323) / 1024) = (531441 * x + 189323) / 512 by omega)]
                          rw [run_cons_eq (step_Ri (j := 6) (x := (531441 * x + 189323) / 512) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega))
                              (show (((531441 * x + 189323) / 512) - 1) / 3 ^ 6 = (729 * x + 259) / 512 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                          rw [run_cons_eq (o := .D) (x := (729 * x + 259) / 512) rfl (show 2 * ((729 * x + 259) / 512) = (729 * x + 259) / 256 by omega)]
                          rw [run_cons_eq (o := .D) (x := (729 * x + 259) / 256) rfl (show 2 * ((729 * x + 259) / 256) = (729 * x + 259) / 128 by omega)]
                          rw [run_cons_eq (step_Oi (x := (729 * x + 259) / 128) (by omega))
                              (show (2 * ((729 * x + 259) / 128) - 1) / 3 = (243 * x + 65) / 64 by omega)]
                          rw [run_cons_eq (o := .D) (x := (243 * x + 65) / 64) rfl (show 2 * ((243 * x + 65) / 64) = (243 * x + 65) / 32 by omega)]
                          rw [run_cons_eq (o := .D) (x := (243 * x + 65) / 32) rfl (show 2 * ((243 * x + 65) / 32) = (243 * x + 65) / 16 by omega)]
                          rw [run_cons_eq (step_Oi (x := (243 * x + 65) / 16) (by omega))
                              (show (2 * ((243 * x + 65) / 16) - 1) / 3 = (81 * x + 19) / 8 by omega)]
                          rw [run_cons_eq (step_Oi (x := (81 * x + 19) / 8) (by omega))
                              (show (2 * ((81 * x + 19) / 8) - 1) / 3 = (27 * x + 5) / 4 by omega)]
                          rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                              (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                          rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                              (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                          rw [if_pos (by omega)]
                          show some (3 * x) = some (3 * x)
                          rfl
                    · rw [run_cons_none (step_H_none (x := (177147 * x + 62425) / 512) (by omega)), if_neg (by omega)]
                  · rw [run_cons_none (step_O_none (x := (59049 * x + 20723) / 256) (by omega)), if_neg (by omega)]
            · rw [run_cons_none (step_O_none (x := (2187 * x + 745) / 32) (by omega)), if_neg (by omega)]
          · rw [run_cons_none (step_H_none (x := (2187 * x + 745) / 16) (by omega)), if_neg (by omega)]
        · rw [run_cons_none (step_H_none (x := (3 * x + 1) / 8) (by omega)), if_neg (by omega)]
    · rw [run_cons_none (step_H_none (x := (3 * x + 1) / 2) (by omega)), if_neg (by omega)]

end CollatzConjecture.S6DirectPathsAD
