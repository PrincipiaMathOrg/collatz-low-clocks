import Collatz.Community.Ledger.S6DirectPathsAD

/-!
# The modulus-157464 direct path (n-27a6b86297)

The path `R7 H H H Oi Oi D Oi Oi Oi Oi D D Oi Oi D Ri7 R6 H H H O O O H O H H Oi` in the
op framework of `S6DirectPathsAD` (whose `run_pathA`, `run_pathD` give the dyadic paths
A, D) is valid exactly for `x % 157464 ∈ {31357, 136333}`, and then composes to `x ↦ 3x`.
All its `R j`, `Ri j` have `j ≥ 6`.
-/

namespace CollatzConjecture.S6DyadicPath157464

open S6DirectPathsAD

/-- The direct path valid on two classes mod 157464. -/
def path157464 : List Op := [(.R 7), .H, .H, .H, .Oi, .Oi, .D, .Oi, .Oi, .Oi, .Oi, .D, .D, .Oi, .Oi, .D, (.Ri 7), (.R 6), .H, .H, .H, .O, .O, .O, .H, .O, .H, .H, .Oi]

set_option maxHeartbeats 0 in
/-- `path157464` is valid exactly for `x % 157464 = 31357 ∨ x % 157464 = 136333`, and then composes to `x ↦ 3x`. -/
theorem run_path157464 (x : ℕ) :
    run path157464 x = if x % 157464 = 31357 ∨ x % 157464 = 136333 then some (3 * x) else none := by
  unfold path157464
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h1 | h1 | h1
  · rw [run_cons_none (step_R_none (j := 7) (x := x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_R (j := 7) (x := x) (by omega))
        (show 1 + 3 ^ 7 * (x) = 2187 * x + 1 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
    rcases (show x % 6 = 1 ∨ x % 6 = 4 by omega) with h2 | h2
    · clear h1
      rw [run_cons_eq (step_H (x := 2187 * x + 1) (by omega))
          (show (2187 * x + 1) / 2 = (2187 * x + 1) / 2 by omega)]
      rcases (show x % 12 = 1 ∨ x % 12 = 7 by omega) with h3 | h3
      · clear h2
        rw [run_cons_eq (step_H (x := (2187 * x + 1) / 2) (by omega))
            (show ((2187 * x + 1) / 2) / 2 = (2187 * x + 1) / 4 by omega)]
        rcases (show x % 24 = 1 ∨ x % 24 = 13 by omega) with h4 | h4
        · clear h3
          rw [run_cons_none (step_H_none (x := (2187 * x + 1) / 4) (by omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_eq (step_H (x := (2187 * x + 1) / 4) (by omega))
              (show ((2187 * x + 1) / 4) / 2 = (2187 * x + 1) / 8 by omega)]
          rw [run_cons_eq (step_Oi (x := (2187 * x + 1) / 8) (by omega))
              (show (2 * ((2187 * x + 1) / 8) - 1) / 3 = (729 * x - 1) / 4 by omega)]
          rw [run_cons_eq (step_Oi (x := (729 * x - 1) / 4) (by omega))
              (show (2 * ((729 * x - 1) / 4) - 1) / 3 = (243 * x - 1) / 2 by omega)]
          rw [run_cons_eq (o := .D) (x := (243 * x - 1) / 2) rfl (show 2 * ((243 * x - 1) / 2) = 243 * x - 1 by omega)]
          rw [run_cons_eq (step_Oi (x := 243 * x - 1) (by omega))
              (show (2 * (243 * x - 1) - 1) / 3 = 162 * x - 1 by omega)]
          rw [run_cons_eq (step_Oi (x := 162 * x - 1) (by omega))
              (show (2 * (162 * x - 1) - 1) / 3 = 108 * x - 1 by omega)]
          rw [run_cons_eq (step_Oi (x := 108 * x - 1) (by omega))
              (show (2 * (108 * x - 1) - 1) / 3 = 72 * x - 1 by omega)]
          rw [run_cons_eq (step_Oi (x := 72 * x - 1) (by omega))
              (show (2 * (72 * x - 1) - 1) / 3 = 48 * x - 1 by omega)]
          rw [run_cons_eq (o := .D) (x := 48 * x - 1) rfl (show 2 * (48 * x - 1) = 96 * x - 2 by omega)]
          rw [run_cons_eq (o := .D) (x := 96 * x - 2) rfl (show 2 * (96 * x - 2) = 192 * x - 4 by omega)]
          rw [run_cons_eq (step_Oi (x := 192 * x - 4) (by omega))
              (show (2 * (192 * x - 4) - 1) / 3 = 128 * x - 3 by omega)]
          rw [run_cons_eq (step_Oi (x := 128 * x - 3) (by omega))
              (show (2 * (128 * x - 3) - 1) / 3 = (256 * x - 7) / 3 by omega)]
          rw [run_cons_eq (o := .D) (x := (256 * x - 7) / 3) rfl (show 2 * ((256 * x - 7) / 3) = (512 * x - 14) / 3 by omega)]
          rcases (show x % 72 = 13 ∨ x % 72 = 37 ∨ x % 72 = 61 by omega) with h5 | h5 | h5
          · clear h4
            rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
          · clear h4
            rcases (show x % 216 = 37 ∨ x % 216 = 109 ∨ x % 216 = 181 by omega) with h6 | h6 | h6
            · clear h5
              rcases (show x % 648 = 37 ∨ x % 648 = 253 ∨ x % 648 = 469 by omega) with h7 | h7 | h7
              · clear h6
                rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
              · clear h6
                rcases (show x % 1944 = 253 ∨ x % 1944 = 901 ∨ x % 1944 = 1549 by omega) with h8 | h8 | h8
                · clear h7
                  rcases (show x % 5832 = 253 ∨ x % 5832 = 2197 ∨ x % 5832 = 4141 by omega) with h9 | h9 | h9
                  · clear h8
                    rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
                  · clear h8
                    rcases (show x % 17496 = 2197 ∨ x % 17496 = 8029 ∨ x % 17496 = 13861 by omega) with h10 | h10 | h10
                    · clear h9
                      rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
                    · clear h9
                      rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
                    · clear h9
                      rcases (show x % 52488 = 13861 ∨ x % 52488 = 31357 ∨ x % 52488 = 48853 by omega) with h11 | h11 | h11
                      · clear h10
                        rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
                      · clear h10
                        rw [run_cons_eq (step_Ri (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega))
                            (show (((512 * x - 14) / 3) - 1) / 3 ^ 7 = (512 * x - 17) / 6561 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
                        rcases (show x % 157464 = 31357 ∨ x % 157464 = 83845 ∨ x % 157464 = 136333 by omega) with h12 | h12 | h12
                        · clear h11
                          rw [run_cons_eq (step_R (j := 6) (x := (512 * x - 17) / 6561) (by omega))
                              (show 1 + 3 ^ 6 * ((512 * x - 17) / 6561) = (512 * x - 8) / 9 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                          rw [run_cons_eq (step_H (x := (512 * x - 8) / 9) (by omega))
                              (show ((512 * x - 8) / 9) / 2 = (256 * x - 4) / 9 by omega)]
                          rw [run_cons_eq (step_H (x := (256 * x - 4) / 9) (by omega))
                              (show ((256 * x - 4) / 9) / 2 = (128 * x - 2) / 9 by omega)]
                          rw [run_cons_eq (step_H (x := (128 * x - 2) / 9) (by omega))
                              (show ((128 * x - 2) / 9) / 2 = (64 * x - 1) / 9 by omega)]
                          rw [run_cons_eq (step_O (x := (64 * x - 1) / 9) (by omega))
                              (show (3 * ((64 * x - 1) / 9) + 1) / 2 = (32 * x + 1) / 3 by omega)]
                          rw [run_cons_eq (step_O (x := (32 * x + 1) / 3) (by omega))
                              (show (3 * ((32 * x + 1) / 3) + 1) / 2 = 16 * x + 1 by omega)]
                          rw [run_cons_eq (step_O (x := 16 * x + 1) (by omega))
                              (show (3 * (16 * x + 1) + 1) / 2 = 24 * x + 2 by omega)]
                          rw [run_cons_eq (step_H (x := 24 * x + 2) (by omega))
                              (show (24 * x + 2) / 2 = 12 * x + 1 by omega)]
                          rw [run_cons_eq (step_O (x := 12 * x + 1) (by omega))
                              (show (3 * (12 * x + 1) + 1) / 2 = 18 * x + 2 by omega)]
                          rw [run_cons_eq (step_H (x := 18 * x + 2) (by omega))
                              (show (18 * x + 2) / 2 = 9 * x + 1 by omega)]
                          rw [run_cons_eq (step_H (x := 9 * x + 1) (by omega))
                              (show (9 * x + 1) / 2 = (9 * x + 1) / 2 by omega)]
                          rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                              (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                          rw [if_pos (by omega)]
                          show some (3 * x) = some (3 * x)
                          rfl
                        · clear h11
                          rw [run_cons_none (step_R_none (j := 6) (x := (512 * x - 17) / 6561) (by omega)), if_neg (by omega)]
                        · clear h11
                          rw [run_cons_eq (step_R (j := 6) (x := (512 * x - 17) / 6561) (by omega))
                              (show 1 + 3 ^ 6 * ((512 * x - 17) / 6561) = (512 * x - 8) / 9 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                          rw [run_cons_eq (step_H (x := (512 * x - 8) / 9) (by omega))
                              (show ((512 * x - 8) / 9) / 2 = (256 * x - 4) / 9 by omega)]
                          rw [run_cons_eq (step_H (x := (256 * x - 4) / 9) (by omega))
                              (show ((256 * x - 4) / 9) / 2 = (128 * x - 2) / 9 by omega)]
                          rw [run_cons_eq (step_H (x := (128 * x - 2) / 9) (by omega))
                              (show ((128 * x - 2) / 9) / 2 = (64 * x - 1) / 9 by omega)]
                          rw [run_cons_eq (step_O (x := (64 * x - 1) / 9) (by omega))
                              (show (3 * ((64 * x - 1) / 9) + 1) / 2 = (32 * x + 1) / 3 by omega)]
                          rw [run_cons_eq (step_O (x := (32 * x + 1) / 3) (by omega))
                              (show (3 * ((32 * x + 1) / 3) + 1) / 2 = 16 * x + 1 by omega)]
                          rw [run_cons_eq (step_O (x := 16 * x + 1) (by omega))
                              (show (3 * (16 * x + 1) + 1) / 2 = 24 * x + 2 by omega)]
                          rw [run_cons_eq (step_H (x := 24 * x + 2) (by omega))
                              (show (24 * x + 2) / 2 = 12 * x + 1 by omega)]
                          rw [run_cons_eq (step_O (x := 12 * x + 1) (by omega))
                              (show (3 * (12 * x + 1) + 1) / 2 = 18 * x + 2 by omega)]
                          rw [run_cons_eq (step_H (x := 18 * x + 2) (by omega))
                              (show (18 * x + 2) / 2 = 9 * x + 1 by omega)]
                          rw [run_cons_eq (step_H (x := 9 * x + 1) (by omega))
                              (show (9 * x + 1) / 2 = (9 * x + 1) / 2 by omega)]
                          rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                              (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                          rw [if_pos (by omega)]
                          show some (3 * x) = some (3 * x)
                          rfl
                      · clear h10
                        rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
                  · clear h8
                    rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
                · clear h7
                  rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
                · clear h7
                  rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
              · clear h6
                rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
            · clear h5
              rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
            · clear h5
              rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_none (step_Ri_none (j := 7) (x := (512 * x - 14) / 3) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)), if_neg (by omega)]
      · clear h2
        rw [run_cons_none (step_H_none (x := (2187 * x + 1) / 2) (by omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_H_none (x := 2187 * x + 1) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_R (j := 7) (x := x) (by omega))
        (show 1 + 3 ^ 7 * (x) = 2187 * x + 1 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
    rcases (show x % 6 = 2 ∨ x % 6 = 5 by omega) with h13 | h13
    · clear h1
      rw [run_cons_none (step_H_none (x := 2187 * x + 1) (by omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_eq (step_H (x := 2187 * x + 1) (by omega))
          (show (2187 * x + 1) / 2 = (2187 * x + 1) / 2 by omega)]
      rcases (show x % 12 = 5 ∨ x % 12 = 11 by omega) with h14 | h14
      · clear h13
        rw [run_cons_eq (step_H (x := (2187 * x + 1) / 2) (by omega))
            (show ((2187 * x + 1) / 2) / 2 = (2187 * x + 1) / 4 by omega)]
        rcases (show x % 24 = 5 ∨ x % 24 = 17 by omega) with h15 | h15
        · clear h14
          rw [run_cons_eq (step_H (x := (2187 * x + 1) / 4) (by omega))
              (show ((2187 * x + 1) / 4) / 2 = (2187 * x + 1) / 8 by omega)]
          rw [run_cons_eq (step_Oi (x := (2187 * x + 1) / 8) (by omega))
              (show (2 * ((2187 * x + 1) / 8) - 1) / 3 = (729 * x - 1) / 4 by omega)]
          rw [run_cons_eq (step_Oi (x := (729 * x - 1) / 4) (by omega))
              (show (2 * ((729 * x - 1) / 4) - 1) / 3 = (243 * x - 1) / 2 by omega)]
          rw [run_cons_eq (o := .D) (x := (243 * x - 1) / 2) rfl (show 2 * ((243 * x - 1) / 2) = 243 * x - 1 by omega)]
          rw [run_cons_eq (step_Oi (x := 243 * x - 1) (by omega))
              (show (2 * (243 * x - 1) - 1) / 3 = 162 * x - 1 by omega)]
          rw [run_cons_eq (step_Oi (x := 162 * x - 1) (by omega))
              (show (2 * (162 * x - 1) - 1) / 3 = 108 * x - 1 by omega)]
          rw [run_cons_eq (step_Oi (x := 108 * x - 1) (by omega))
              (show (2 * (108 * x - 1) - 1) / 3 = 72 * x - 1 by omega)]
          rw [run_cons_eq (step_Oi (x := 72 * x - 1) (by omega))
              (show (2 * (72 * x - 1) - 1) / 3 = 48 * x - 1 by omega)]
          rw [run_cons_eq (o := .D) (x := 48 * x - 1) rfl (show 2 * (48 * x - 1) = 96 * x - 2 by omega)]
          rw [run_cons_eq (o := .D) (x := 96 * x - 2) rfl (show 2 * (96 * x - 2) = 192 * x - 4 by omega)]
          rw [run_cons_eq (step_Oi (x := 192 * x - 4) (by omega))
              (show (2 * (192 * x - 4) - 1) / 3 = 128 * x - 3 by omega)]
          rw [run_cons_none (step_Oi_none (x := 128 * x - 3) (by omega)), if_neg (by omega)]
        · clear h14
          rw [run_cons_none (step_H_none (x := (2187 * x + 1) / 4) (by omega)), if_neg (by omega)]
      · clear h13
        rw [run_cons_none (step_H_none (x := (2187 * x + 1) / 2) (by omega)), if_neg (by omega)]

end CollatzConjecture.S6DyadicPath157464
