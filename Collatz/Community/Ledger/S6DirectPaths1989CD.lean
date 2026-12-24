import Collatz.Community.Ledger.S6DirectPathsAD

/-!
# Direct s=6 paths C and D for the class 1989 mod 2048 (n-01c1817a8a)

Ops and `run` from `S6DirectPathsAD`. Path C
`D D D Oi Oi D D Oi D D D D D Oi Oi D Ri8 R7 H H H O O H H O H O O O O H O H H Oi` composes
`x ↦ 3x` and is valid exactly for `x mod 9565938 ∈ {614341, 3802987}`; path D
`O D D Oi D D Oi D Oi D Oi Oi Oi D Oi R6 H O H O H H O O O O O H H O D D D Ri7 O H H Oi`
composes `x ↦ 3x` and is valid exactly for `x mod 4374 ∈ {1117, 2575}`, i.e. for
`x mod 13122 ∈ {1117, 2575, 5491, 6949, 9865, 11323}` (`pathD_mod_13122`).
-/

namespace CollatzConjecture.S6DirectPaths1989CD

open S6DirectPathsAD

/-- Path C. -/
def pathC : List Op :=
  [.D, .D, .D, .Oi, .Oi, .D, .D, .Oi, .D, .D, .D, .D, .D, .Oi, .Oi, .D, (.Ri 8), (.R 7), .H,
    .H, .H, .O, .O, .H, .H, .O, .H, .O, .O, .O, .O, .H, .O, .H, .H, .Oi]

set_option maxHeartbeats 0 in
/-- `pathC` is valid exactly for `x % 9565938 = 614341 ∨ x % 9565938 = 3802987`, and then composes to `x ↦ 3x`. -/
theorem run_pathC (x : ℕ) :
    run pathC x = if x % 9565938 = 614341 ∨ x % 9565938 = 3802987 then some (3 * x) else none := by
  unfold pathC
  rw [run_cons_eq (o := .D) (x := x) rfl (show 2 * (x) = 2 * x by omega)]
  rw [run_cons_eq (o := .D) (x := 2 * x) rfl (show 2 * (2 * x) = 4 * x by omega)]
  rw [run_cons_eq (o := .D) (x := 4 * x) rfl (show 2 * (4 * x) = 8 * x by omega)]
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h21 | h21 | h21
  · rw [run_cons_none (step_Oi_none (x := 8 * x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_Oi (x := 8 * x) (by omega))
        (show (2 * (8 * x) - 1) / 3 = (16 * x - 1) / 3 by omega)]
    rcases (show x % 9 = 1 ∨ x % 9 = 4 ∨ x % 9 = 7 by omega) with h22 | h22 | h22
    · clear h21
      rw [run_cons_eq (step_Oi (x := (16 * x - 1) / 3) (by omega))
          (show (2 * ((16 * x - 1) / 3) - 1) / 3 = (32 * x - 5) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (32 * x - 5) / 9) rfl (show 2 * ((32 * x - 5) / 9) = (64 * x - 10) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (64 * x - 10) / 9) rfl (show 2 * ((64 * x - 10) / 9) = (128 * x - 20) / 9 by omega)]
      rcases (show x % 27 = 1 ∨ x % 27 = 10 ∨ x % 27 = 19 by omega) with h23 | h23 | h23
      · clear h22
        rw [run_cons_none (step_Oi_none (x := (128 * x - 20) / 9) (by omega)), if_neg (by omega)]
      · clear h22
        rw [run_cons_eq (step_Oi (x := (128 * x - 20) / 9) (by omega))
            (show (2 * ((128 * x - 20) / 9) - 1) / 3 = (256 * x - 49) / 27 by omega)]
        rw [run_cons_eq (o := .D) (x := (256 * x - 49) / 27) rfl (show 2 * ((256 * x - 49) / 27) = (512 * x - 98) / 27 by omega)]
        rw [run_cons_eq (o := .D) (x := (512 * x - 98) / 27) rfl (show 2 * ((512 * x - 98) / 27) = (1024 * x - 196) / 27 by omega)]
        rw [run_cons_eq (o := .D) (x := (1024 * x - 196) / 27) rfl (show 2 * ((1024 * x - 196) / 27) = (2048 * x - 392) / 27 by omega)]
        rw [run_cons_eq (o := .D) (x := (2048 * x - 392) / 27) rfl (show 2 * ((2048 * x - 392) / 27) = (4096 * x - 784) / 27 by omega)]
        rw [run_cons_eq (o := .D) (x := (4096 * x - 784) / 27) rfl (show 2 * ((4096 * x - 784) / 27) = (8192 * x - 1568) / 27 by omega)]
        rcases (show x % 81 = 10 ∨ x % 81 = 37 ∨ x % 81 = 64 by omega) with h24 | h24 | h24
        · clear h23
          rw [run_cons_none (step_Oi_none (x := (8192 * x - 1568) / 27) (by omega)), if_neg (by omega)]
        · clear h23
          rw [run_cons_eq (step_Oi (x := (8192 * x - 1568) / 27) (by omega))
              (show (2 * ((8192 * x - 1568) / 27) - 1) / 3 = (16384 * x - 3163) / 81 by omega)]
          rcases (show x % 243 = 37 ∨ x % 243 = 118 ∨ x % 243 = 199 by omega) with h25 | h25 | h25
          · clear h24
            rw [run_cons_eq (step_Oi (x := (16384 * x - 3163) / 81) (by omega))
                (show (2 * ((16384 * x - 3163) / 81) - 1) / 3 = (32768 * x - 6407) / 243 by omega)]
            rw [run_cons_eq (o := .D) (x := (32768 * x - 6407) / 243) rfl (show 2 * ((32768 * x - 6407) / 243) = (65536 * x - 12814) / 243 by omega)]
            rcases (show x % 729 = 37 ∨ x % 729 = 280 ∨ x % 729 = 523 by omega) with h26 | h26 | h26
            · clear h25
              rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
            · clear h25
              rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
            · clear h25
              rcases (show x % 2187 = 523 ∨ x % 2187 = 1252 ∨ x % 2187 = 1981 by omega) with h27 | h27 | h27
              · clear h26
                rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
              · clear h26
                rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
              · clear h26
                rcases (show x % 6561 = 1981 ∨ x % 6561 = 4168 ∨ x % 6561 = 6355 by omega) with h28 | h28 | h28
                · clear h27
                  rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                · clear h27
                  rcases (show x % 19683 = 4168 ∨ x % 19683 = 10729 ∨ x % 19683 = 17290 by omega) with h29 | h29 | h29
                  · clear h28
                    rcases (show x % 59049 = 4168 ∨ x % 59049 = 23851 ∨ x % 59049 = 43534 by omega) with h30 | h30 | h30
                    · clear h29
                      rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                    · clear h29
                      rcases (show x % 177147 = 23851 ∨ x % 177147 = 82900 ∨ x % 177147 = 141949 by omega) with h31 | h31 | h31
                      · clear h30
                        rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                      · clear h30
                        rcases (show x % 531441 = 82900 ∨ x % 531441 = 260047 ∨ x % 531441 = 437194 by omega) with h32 | h32 | h32
                        · clear h31
                          rcases (show x % 1594323 = 82900 ∨ x % 1594323 = 614341 ∨ x % 1594323 = 1145782 by omega) with h33 | h33 | h33
                          · clear h32
                            rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                          · clear h32
                            rw [run_cons_eq (step_Ri (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega))
                                (show (((65536 * x - 12814) / 243) - 1) / 3 ^ 8 = (65536 * x - 13057) / 1594323 by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)]
                            rcases (show x % 4782969 = 614341 ∨ x % 4782969 = 2208664 ∨ x % 4782969 = 3802987 by omega) with h34 | h34 | h34
                            · clear h33
                              rw [run_cons_eq (step_R (j := 7) (x := (65536 * x - 13057) / 1594323) (by omega))
                                  (show 1 + 3 ^ 7 * ((65536 * x - 13057) / 1594323) = (65536 * x - 12328) / 729 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
                              rw [run_cons_eq (step_H (x := (65536 * x - 12328) / 729) (by omega))
                                  (show ((65536 * x - 12328) / 729) / 2 = (32768 * x - 6164) / 729 by omega)]
                              rw [run_cons_eq (step_H (x := (32768 * x - 6164) / 729) (by omega))
                                  (show ((32768 * x - 6164) / 729) / 2 = (16384 * x - 3082) / 729 by omega)]
                              rw [run_cons_eq (step_H (x := (16384 * x - 3082) / 729) (by omega))
                                  (show ((16384 * x - 3082) / 729) / 2 = (8192 * x - 1541) / 729 by omega)]
                              rw [run_cons_eq (step_O (x := (8192 * x - 1541) / 729) (by omega))
                                  (show (3 * ((8192 * x - 1541) / 729) + 1) / 2 = (4096 * x - 649) / 243 by omega)]
                              rw [run_cons_eq (step_O (x := (4096 * x - 649) / 243) (by omega))
                                  (show (3 * ((4096 * x - 649) / 243) + 1) / 2 = (2048 * x - 284) / 81 by omega)]
                              rw [run_cons_eq (step_H (x := (2048 * x - 284) / 81) (by omega))
                                  (show ((2048 * x - 284) / 81) / 2 = (1024 * x - 142) / 81 by omega)]
                              rw [run_cons_eq (step_H (x := (1024 * x - 142) / 81) (by omega))
                                  (show ((1024 * x - 142) / 81) / 2 = (512 * x - 71) / 81 by omega)]
                              rw [run_cons_eq (step_O (x := (512 * x - 71) / 81) (by omega))
                                  (show (3 * ((512 * x - 71) / 81) + 1) / 2 = (256 * x - 22) / 27 by omega)]
                              rw [run_cons_eq (step_H (x := (256 * x - 22) / 27) (by omega))
                                  (show ((256 * x - 22) / 27) / 2 = (128 * x - 11) / 27 by omega)]
                              rw [run_cons_eq (step_O (x := (128 * x - 11) / 27) (by omega))
                                  (show (3 * ((128 * x - 11) / 27) + 1) / 2 = (64 * x - 1) / 9 by omega)]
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
                              rcases (show x % 9565938 = 614341 ∨ x % 9565938 = 5397310 by omega) with h35 | h35
                              · clear h34
                                rw [run_cons_eq (step_H (x := 9 * x + 1) (by omega))
                                    (show (9 * x + 1) / 2 = (9 * x + 1) / 2 by omega)]
                                rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                                    (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                                rw [if_pos (by omega)]
                                show some (3 * x) = some (3 * x)
                                rfl
                              · clear h34
                                rw [run_cons_none (step_H_none (x := 9 * x + 1) (by omega)), if_neg (by omega)]
                            · clear h33
                              rw [run_cons_none (step_R_none (j := 7) (x := (65536 * x - 13057) / 1594323) (by omega)), if_neg (by omega)]
                            · clear h33
                              rw [run_cons_eq (step_R (j := 7) (x := (65536 * x - 13057) / 1594323) (by omega))
                                  (show 1 + 3 ^ 7 * ((65536 * x - 13057) / 1594323) = (65536 * x - 12328) / 729 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
                              rw [run_cons_eq (step_H (x := (65536 * x - 12328) / 729) (by omega))
                                  (show ((65536 * x - 12328) / 729) / 2 = (32768 * x - 6164) / 729 by omega)]
                              rw [run_cons_eq (step_H (x := (32768 * x - 6164) / 729) (by omega))
                                  (show ((32768 * x - 6164) / 729) / 2 = (16384 * x - 3082) / 729 by omega)]
                              rw [run_cons_eq (step_H (x := (16384 * x - 3082) / 729) (by omega))
                                  (show ((16384 * x - 3082) / 729) / 2 = (8192 * x - 1541) / 729 by omega)]
                              rw [run_cons_eq (step_O (x := (8192 * x - 1541) / 729) (by omega))
                                  (show (3 * ((8192 * x - 1541) / 729) + 1) / 2 = (4096 * x - 649) / 243 by omega)]
                              rw [run_cons_eq (step_O (x := (4096 * x - 649) / 243) (by omega))
                                  (show (3 * ((4096 * x - 649) / 243) + 1) / 2 = (2048 * x - 284) / 81 by omega)]
                              rw [run_cons_eq (step_H (x := (2048 * x - 284) / 81) (by omega))
                                  (show ((2048 * x - 284) / 81) / 2 = (1024 * x - 142) / 81 by omega)]
                              rw [run_cons_eq (step_H (x := (1024 * x - 142) / 81) (by omega))
                                  (show ((1024 * x - 142) / 81) / 2 = (512 * x - 71) / 81 by omega)]
                              rw [run_cons_eq (step_O (x := (512 * x - 71) / 81) (by omega))
                                  (show (3 * ((512 * x - 71) / 81) + 1) / 2 = (256 * x - 22) / 27 by omega)]
                              rw [run_cons_eq (step_H (x := (256 * x - 22) / 27) (by omega))
                                  (show ((256 * x - 22) / 27) / 2 = (128 * x - 11) / 27 by omega)]
                              rw [run_cons_eq (step_O (x := (128 * x - 11) / 27) (by omega))
                                  (show (3 * ((128 * x - 11) / 27) + 1) / 2 = (64 * x - 1) / 9 by omega)]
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
                              rcases (show x % 9565938 = 3802987 ∨ x % 9565938 = 8585956 by omega) with h36 | h36
                              · clear h34
                                rw [run_cons_eq (step_H (x := 9 * x + 1) (by omega))
                                    (show (9 * x + 1) / 2 = (9 * x + 1) / 2 by omega)]
                                rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                                    (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                                rw [if_pos (by omega)]
                                show some (3 * x) = some (3 * x)
                                rfl
                              · clear h34
                                rw [run_cons_none (step_H_none (x := 9 * x + 1) (by omega)), if_neg (by omega)]
                          · clear h32
                            rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                        · clear h31
                          rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                        · clear h31
                          rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                      · clear h30
                        rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                    · clear h29
                      rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                  · clear h28
                    rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                  · clear h28
                    rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
                · clear h27
                  rw [run_cons_none (step_Ri_none (j := 8) (x := (65536 * x - 12814) / 243) (by rw [show (3 : ℕ) ^ 8 = 6561 by norm_num]; omega)), if_neg (by omega)]
          · clear h24
            rw [run_cons_none (step_Oi_none (x := (16384 * x - 3163) / 81) (by omega)), if_neg (by omega)]
          · clear h24
            rw [run_cons_none (step_Oi_none (x := (16384 * x - 3163) / 81) (by omega)), if_neg (by omega)]
        · clear h23
          rw [run_cons_none (step_Oi_none (x := (8192 * x - 1568) / 27) (by omega)), if_neg (by omega)]
      · clear h22
        rw [run_cons_none (step_Oi_none (x := (128 * x - 20) / 9) (by omega)), if_neg (by omega)]
    · clear h21
      rw [run_cons_none (step_Oi_none (x := (16 * x - 1) / 3) (by omega)), if_neg (by omega)]
    · clear h21
      rw [run_cons_none (step_Oi_none (x := (16 * x - 1) / 3) (by omega)), if_neg (by omega)]
  · rw [run_cons_none (step_Oi_none (x := 8 * x) (by omega)), if_neg (by omega)]

/-- Path D. -/
def pathD : List Op :=
  [.O, .D, .D, .Oi, .D, .D, .Oi, .D, .Oi, .D, .Oi, .Oi, .Oi, .D, .Oi, (.R 6), .H, .O, .H, .O,
    .H, .H, .O, .O, .O, .O, .O, .H, .H, .O, .D, .D, .D, (.Ri 7), .O, .H, .H, .Oi]

set_option maxHeartbeats 0 in
/-- `pathD` is valid exactly for `x % 4374 = 1117 ∨ x % 4374 = 2575`, and then composes to `x ↦ 3x`. -/
theorem run_pathD (x : ℕ) :
    run pathD x = if x % 4374 = 1117 ∨ x % 4374 = 2575 then some (3 * x) else none := by
  unfold pathD
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h37 | h37
  · rw [run_cons_none (step_O_none (x := x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_O (x := x) (by omega))
        (show (3 * (x) + 1) / 2 = (3 * x + 1) / 2 by omega)]
    rw [run_cons_eq (o := .D) (x := (3 * x + 1) / 2) rfl (show 2 * ((3 * x + 1) / 2) = 3 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 3 * x + 1) rfl (show 2 * (3 * x + 1) = 6 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 6 * x + 2) (by omega))
        (show (2 * (6 * x + 2) - 1) / 3 = 4 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 4 * x + 1) rfl (show 2 * (4 * x + 1) = 8 * x + 2 by omega)]
    rw [run_cons_eq (o := .D) (x := 8 * x + 2) rfl (show 2 * (8 * x + 2) = 16 * x + 4 by omega)]
    rcases (show x % 6 = 1 ∨ x % 6 = 3 ∨ x % 6 = 5 by omega) with h38 | h38 | h38
    · clear h37
      rw [run_cons_eq (step_Oi (x := 16 * x + 4) (by omega))
          (show (2 * (16 * x + 4) - 1) / 3 = (32 * x + 7) / 3 by omega)]
      rw [run_cons_eq (o := .D) (x := (32 * x + 7) / 3) rfl (show 2 * ((32 * x + 7) / 3) = (64 * x + 14) / 3 by omega)]
      rcases (show x % 18 = 1 ∨ x % 18 = 7 ∨ x % 18 = 13 by omega) with h39 | h39 | h39
      · clear h38
        rw [run_cons_eq (step_Oi (x := (64 * x + 14) / 3) (by omega))
            (show (2 * ((64 * x + 14) / 3) - 1) / 3 = (128 * x + 25) / 9 by omega)]
        rw [run_cons_eq (o := .D) (x := (128 * x + 25) / 9) rfl (show 2 * ((128 * x + 25) / 9) = (256 * x + 50) / 9 by omega)]
        rcases (show x % 54 = 1 ∨ x % 54 = 19 ∨ x % 54 = 37 by omega) with h40 | h40 | h40
        · clear h39
          rw [run_cons_none (step_Oi_none (x := (256 * x + 50) / 9) (by omega)), if_neg (by omega)]
        · clear h39
          rw [run_cons_none (step_Oi_none (x := (256 * x + 50) / 9) (by omega)), if_neg (by omega)]
        · clear h39
          rw [run_cons_eq (step_Oi (x := (256 * x + 50) / 9) (by omega))
              (show (2 * ((256 * x + 50) / 9) - 1) / 3 = (512 * x + 91) / 27 by omega)]
          rcases (show x % 162 = 37 ∨ x % 162 = 91 ∨ x % 162 = 145 by omega) with h41 | h41 | h41
          · clear h40
            rw [run_cons_none (step_Oi_none (x := (512 * x + 91) / 27) (by omega)), if_neg (by omega)]
          · clear h40
            rw [run_cons_none (step_Oi_none (x := (512 * x + 91) / 27) (by omega)), if_neg (by omega)]
          · clear h40
            rw [run_cons_eq (step_Oi (x := (512 * x + 91) / 27) (by omega))
                (show (2 * ((512 * x + 91) / 27) - 1) / 3 = (1024 * x + 155) / 81 by omega)]
            rcases (show x % 486 = 145 ∨ x % 486 = 307 ∨ x % 486 = 469 by omega) with h42 | h42 | h42
            · clear h41
              rw [run_cons_eq (step_Oi (x := (1024 * x + 155) / 81) (by omega))
                  (show (2 * ((1024 * x + 155) / 81) - 1) / 3 = (2048 * x + 229) / 243 by omega)]
              rw [run_cons_eq (o := .D) (x := (2048 * x + 229) / 243) rfl (show 2 * ((2048 * x + 229) / 243) = (4096 * x + 458) / 243 by omega)]
              rcases (show x % 1458 = 145 ∨ x % 1458 = 631 ∨ x % 1458 = 1117 by omega) with h43 | h43 | h43
              · clear h42
                rw [run_cons_none (step_Oi_none (x := (4096 * x + 458) / 243) (by omega)), if_neg (by omega)]
              · clear h42
                rw [run_cons_none (step_Oi_none (x := (4096 * x + 458) / 243) (by omega)), if_neg (by omega)]
              · clear h42
                rw [run_cons_eq (step_Oi (x := (4096 * x + 458) / 243) (by omega))
                    (show (2 * ((4096 * x + 458) / 243) - 1) / 3 = (8192 * x + 673) / 729 by omega)]
                rcases (show x % 4374 = 1117 ∨ x % 4374 = 2575 ∨ x % 4374 = 4033 by omega) with h44 | h44 | h44
                · clear h43
                  rw [run_cons_eq (step_R (j := 6) (x := (8192 * x + 673) / 729) (by omega))
                      (show 1 + 3 ^ 6 * ((8192 * x + 673) / 729) = 8192 * x + 674 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                  rw [run_cons_eq (step_H (x := 8192 * x + 674) (by omega))
                      (show (8192 * x + 674) / 2 = 4096 * x + 337 by omega)]
                  rw [run_cons_eq (step_O (x := 4096 * x + 337) (by omega))
                      (show (3 * (4096 * x + 337) + 1) / 2 = 6144 * x + 506 by omega)]
                  rw [run_cons_eq (step_H (x := 6144 * x + 506) (by omega))
                      (show (6144 * x + 506) / 2 = 3072 * x + 253 by omega)]
                  rw [run_cons_eq (step_O (x := 3072 * x + 253) (by omega))
                      (show (3 * (3072 * x + 253) + 1) / 2 = 4608 * x + 380 by omega)]
                  rw [run_cons_eq (step_H (x := 4608 * x + 380) (by omega))
                      (show (4608 * x + 380) / 2 = 2304 * x + 190 by omega)]
                  rw [run_cons_eq (step_H (x := 2304 * x + 190) (by omega))
                      (show (2304 * x + 190) / 2 = 1152 * x + 95 by omega)]
                  rw [run_cons_eq (step_O (x := 1152 * x + 95) (by omega))
                      (show (3 * (1152 * x + 95) + 1) / 2 = 1728 * x + 143 by omega)]
                  rw [run_cons_eq (step_O (x := 1728 * x + 143) (by omega))
                      (show (3 * (1728 * x + 143) + 1) / 2 = 2592 * x + 215 by omega)]
                  rw [run_cons_eq (step_O (x := 2592 * x + 215) (by omega))
                      (show (3 * (2592 * x + 215) + 1) / 2 = 3888 * x + 323 by omega)]
                  rw [run_cons_eq (step_O (x := 3888 * x + 323) (by omega))
                      (show (3 * (3888 * x + 323) + 1) / 2 = 5832 * x + 485 by omega)]
                  rw [run_cons_eq (step_O (x := 5832 * x + 485) (by omega))
                      (show (3 * (5832 * x + 485) + 1) / 2 = 8748 * x + 728 by omega)]
                  rw [run_cons_eq (step_H (x := 8748 * x + 728) (by omega))
                      (show (8748 * x + 728) / 2 = 4374 * x + 364 by omega)]
                  rw [run_cons_eq (step_H (x := 4374 * x + 364) (by omega))
                      (show (4374 * x + 364) / 2 = 2187 * x + 182 by omega)]
                  rw [run_cons_eq (step_O (x := 2187 * x + 182) (by omega))
                      (show (3 * (2187 * x + 182) + 1) / 2 = (6561 * x + 547) / 2 by omega)]
                  rw [run_cons_eq (o := .D) (x := (6561 * x + 547) / 2) rfl (show 2 * ((6561 * x + 547) / 2) = 6561 * x + 547 by omega)]
                  rw [run_cons_eq (o := .D) (x := 6561 * x + 547) rfl (show 2 * (6561 * x + 547) = 13122 * x + 1094 by omega)]
                  rw [run_cons_eq (o := .D) (x := 13122 * x + 1094) rfl (show 2 * (13122 * x + 1094) = 26244 * x + 2188 by omega)]
                  rw [run_cons_eq (step_Ri (j := 7) (x := 26244 * x + 2188) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega))
                      (show ((26244 * x + 2188) - 1) / 3 ^ 7 = 12 * x + 1 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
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
                · clear h43
                  rw [run_cons_eq (step_R (j := 6) (x := (8192 * x + 673) / 729) (by omega))
                      (show 1 + 3 ^ 6 * ((8192 * x + 673) / 729) = 8192 * x + 674 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                  rw [run_cons_eq (step_H (x := 8192 * x + 674) (by omega))
                      (show (8192 * x + 674) / 2 = 4096 * x + 337 by omega)]
                  rw [run_cons_eq (step_O (x := 4096 * x + 337) (by omega))
                      (show (3 * (4096 * x + 337) + 1) / 2 = 6144 * x + 506 by omega)]
                  rw [run_cons_eq (step_H (x := 6144 * x + 506) (by omega))
                      (show (6144 * x + 506) / 2 = 3072 * x + 253 by omega)]
                  rw [run_cons_eq (step_O (x := 3072 * x + 253) (by omega))
                      (show (3 * (3072 * x + 253) + 1) / 2 = 4608 * x + 380 by omega)]
                  rw [run_cons_eq (step_H (x := 4608 * x + 380) (by omega))
                      (show (4608 * x + 380) / 2 = 2304 * x + 190 by omega)]
                  rw [run_cons_eq (step_H (x := 2304 * x + 190) (by omega))
                      (show (2304 * x + 190) / 2 = 1152 * x + 95 by omega)]
                  rw [run_cons_eq (step_O (x := 1152 * x + 95) (by omega))
                      (show (3 * (1152 * x + 95) + 1) / 2 = 1728 * x + 143 by omega)]
                  rw [run_cons_eq (step_O (x := 1728 * x + 143) (by omega))
                      (show (3 * (1728 * x + 143) + 1) / 2 = 2592 * x + 215 by omega)]
                  rw [run_cons_eq (step_O (x := 2592 * x + 215) (by omega))
                      (show (3 * (2592 * x + 215) + 1) / 2 = 3888 * x + 323 by omega)]
                  rw [run_cons_eq (step_O (x := 3888 * x + 323) (by omega))
                      (show (3 * (3888 * x + 323) + 1) / 2 = 5832 * x + 485 by omega)]
                  rw [run_cons_eq (step_O (x := 5832 * x + 485) (by omega))
                      (show (3 * (5832 * x + 485) + 1) / 2 = 8748 * x + 728 by omega)]
                  rw [run_cons_eq (step_H (x := 8748 * x + 728) (by omega))
                      (show (8748 * x + 728) / 2 = 4374 * x + 364 by omega)]
                  rw [run_cons_eq (step_H (x := 4374 * x + 364) (by omega))
                      (show (4374 * x + 364) / 2 = 2187 * x + 182 by omega)]
                  rw [run_cons_eq (step_O (x := 2187 * x + 182) (by omega))
                      (show (3 * (2187 * x + 182) + 1) / 2 = (6561 * x + 547) / 2 by omega)]
                  rw [run_cons_eq (o := .D) (x := (6561 * x + 547) / 2) rfl (show 2 * ((6561 * x + 547) / 2) = 6561 * x + 547 by omega)]
                  rw [run_cons_eq (o := .D) (x := 6561 * x + 547) rfl (show 2 * (6561 * x + 547) = 13122 * x + 1094 by omega)]
                  rw [run_cons_eq (o := .D) (x := 13122 * x + 1094) rfl (show 2 * (13122 * x + 1094) = 26244 * x + 2188 by omega)]
                  rw [run_cons_eq (step_Ri (j := 7) (x := 26244 * x + 2188) (by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega))
                      (show ((26244 * x + 2188) - 1) / 3 ^ 7 = 12 * x + 1 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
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
                · clear h43
                  rw [run_cons_none (step_R_none (j := 6) (x := (8192 * x + 673) / 729) (by omega)), if_neg (by omega)]
            · clear h41
              rw [run_cons_none (step_Oi_none (x := (1024 * x + 155) / 81) (by omega)), if_neg (by omega)]
            · clear h41
              rw [run_cons_none (step_Oi_none (x := (1024 * x + 155) / 81) (by omega)), if_neg (by omega)]
      · clear h38
        rw [run_cons_none (step_Oi_none (x := (64 * x + 14) / 3) (by omega)), if_neg (by omega)]
      · clear h38
        rw [run_cons_none (step_Oi_none (x := (64 * x + 14) / 3) (by omega)), if_neg (by omega)]
    · clear h37
      rw [run_cons_none (step_Oi_none (x := 16 * x + 4) (by omega)), if_neg (by omega)]
    · clear h37
      rw [run_cons_none (step_Oi_none (x := 16 * x + 4) (by omega)), if_neg (by omega)]

/-- Path D's validity class mod 13122. -/
theorem pathD_mod_13122 (x : ℕ) :
    run pathD x = if x % 13122 = 1117 ∨ x % 13122 = 2575 ∨ x % 13122 = 5491 ∨
      x % 13122 = 6949 ∨ x % 13122 = 9865 ∨ x % 13122 = 11323 then some (3 * x) else none := by
  rw [run_pathD]
  by_cases h : x % 4374 = 1117 ∨ x % 4374 = 2575
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

end CollatzConjecture.S6DirectPaths1989CD
