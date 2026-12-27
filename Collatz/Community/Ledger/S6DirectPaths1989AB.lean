import Collatz.Community.Ledger.S6DirectPathsAD

/-!
# Direct s=6 paths A and B for the class 1989 mod 2048 (n-01c1817a8a)

Ops and `run` from `S6DirectPathsAD`. Path A
`O D D Oi D D D D Oi D D Oi D Oi Oi R6 H H O H H H H H H O H H H H H H Oi Oi Oi` composes
`x ↦ 3x` and is valid exactly for `x mod 1944 ∈ {901, 1549}`; path B
`O H H H O D D Oi Oi D Oi D D D Oi D Oi Oi R6 H H O H H H O H H H H Oi Oi Oi` composes
`x ↦ 3x` and is valid exactly for `x mod 7776 ∈ {1765, 4357}`.
-/

namespace CollatzConjecture.S6DirectPaths1989AB

open S6DirectPathsAD

/-- Path A. -/
def pathA : List Op :=
  [.O, .D, .D, .Oi, .D, .D, .D, .D, .Oi, .D, .D, .Oi, .D, .Oi, .Oi, (.R 6), .H, .H, .O, .H,
    .H, .H, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H, .Oi, .Oi, .Oi]

set_option maxHeartbeats 0 in
/-- `pathA` is valid exactly for `x % 1944 = 901 ∨ x % 1944 = 1549`, and then composes to `x ↦ 3x`. -/
theorem run_pathA (x : ℕ) :
    run pathA x = if x % 1944 = 901 ∨ x % 1944 = 1549 then some (3 * x) else none := by
  unfold pathA
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h1 | h1
  · rw [run_cons_none (step_O_none (x := x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_O (x := x) (by omega))
        (show (3 * (x) + 1) / 2 = (3 * x + 1) / 2 by omega)]
    rw [run_cons_eq (o := .D) (x := (3 * x + 1) / 2) rfl (show 2 * ((3 * x + 1) / 2) = 3 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 3 * x + 1) rfl (show 2 * (3 * x + 1) = 6 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 6 * x + 2) (by omega))
        (show (2 * (6 * x + 2) - 1) / 3 = 4 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 4 * x + 1) rfl (show 2 * (4 * x + 1) = 8 * x + 2 by omega)]
    rw [run_cons_eq (o := .D) (x := 8 * x + 2) rfl (show 2 * (8 * x + 2) = 16 * x + 4 by omega)]
    rw [run_cons_eq (o := .D) (x := 16 * x + 4) rfl (show 2 * (16 * x + 4) = 32 * x + 8 by omega)]
    rw [run_cons_eq (o := .D) (x := 32 * x + 8) rfl (show 2 * (32 * x + 8) = 64 * x + 16 by omega)]
    rcases (show x % 6 = 1 ∨ x % 6 = 3 ∨ x % 6 = 5 by omega) with h2 | h2 | h2
    · clear h1
      rw [run_cons_eq (step_Oi (x := 64 * x + 16) (by omega))
          (show (2 * (64 * x + 16) - 1) / 3 = (128 * x + 31) / 3 by omega)]
      rw [run_cons_eq (o := .D) (x := (128 * x + 31) / 3) rfl (show 2 * ((128 * x + 31) / 3) = (256 * x + 62) / 3 by omega)]
      rw [run_cons_eq (o := .D) (x := (256 * x + 62) / 3) rfl (show 2 * ((256 * x + 62) / 3) = (512 * x + 124) / 3 by omega)]
      rcases (show x % 18 = 1 ∨ x % 18 = 7 ∨ x % 18 = 13 by omega) with h3 | h3 | h3
      · clear h2
        rw [run_cons_eq (step_Oi (x := (512 * x + 124) / 3) (by omega))
            (show (2 * ((512 * x + 124) / 3) - 1) / 3 = (1024 * x + 245) / 9 by omega)]
        rw [run_cons_eq (o := .D) (x := (1024 * x + 245) / 9) rfl (show 2 * ((1024 * x + 245) / 9) = (2048 * x + 490) / 9 by omega)]
        rcases (show x % 54 = 1 ∨ x % 54 = 19 ∨ x % 54 = 37 by omega) with h4 | h4 | h4
        · clear h3
          rw [run_cons_none (step_Oi_none (x := (2048 * x + 490) / 9) (by omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_none (step_Oi_none (x := (2048 * x + 490) / 9) (by omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_eq (step_Oi (x := (2048 * x + 490) / 9) (by omega))
              (show (2 * ((2048 * x + 490) / 9) - 1) / 3 = (4096 * x + 971) / 27 by omega)]
          rcases (show x % 162 = 37 ∨ x % 162 = 91 ∨ x % 162 = 145 by omega) with h5 | h5 | h5
          · clear h4
            rw [run_cons_none (step_Oi_none (x := (4096 * x + 971) / 27) (by omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_eq (step_Oi (x := (4096 * x + 971) / 27) (by omega))
                (show (2 * ((4096 * x + 971) / 27) - 1) / 3 = (8192 * x + 1915) / 81 by omega)]
            rcases (show x % 486 = 91 ∨ x % 486 = 253 ∨ x % 486 = 415 by omega) with h6 | h6 | h6
            · clear h5
              rw [run_cons_eq (step_R (j := 6) (x := (8192 * x + 1915) / 81) (by omega))
                  (show 1 + 3 ^ 6 * ((8192 * x + 1915) / 81) = 73728 * x + 17236 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
              rw [run_cons_eq (step_H (x := 73728 * x + 17236) (by omega))
                  (show (73728 * x + 17236) / 2 = 36864 * x + 8618 by omega)]
              rw [run_cons_eq (step_H (x := 36864 * x + 8618) (by omega))
                  (show (36864 * x + 8618) / 2 = 18432 * x + 4309 by omega)]
              rw [run_cons_eq (step_O (x := 18432 * x + 4309) (by omega))
                  (show (3 * (18432 * x + 4309) + 1) / 2 = 27648 * x + 6464 by omega)]
              rw [run_cons_eq (step_H (x := 27648 * x + 6464) (by omega))
                  (show (27648 * x + 6464) / 2 = 13824 * x + 3232 by omega)]
              rw [run_cons_eq (step_H (x := 13824 * x + 3232) (by omega))
                  (show (13824 * x + 3232) / 2 = 6912 * x + 1616 by omega)]
              rw [run_cons_eq (step_H (x := 6912 * x + 1616) (by omega))
                  (show (6912 * x + 1616) / 2 = 3456 * x + 808 by omega)]
              rw [run_cons_eq (step_H (x := 3456 * x + 808) (by omega))
                  (show (3456 * x + 808) / 2 = 1728 * x + 404 by omega)]
              rw [run_cons_eq (step_H (x := 1728 * x + 404) (by omega))
                  (show (1728 * x + 404) / 2 = 864 * x + 202 by omega)]
              rw [run_cons_eq (step_H (x := 864 * x + 202) (by omega))
                  (show (864 * x + 202) / 2 = 432 * x + 101 by omega)]
              rw [run_cons_eq (step_O (x := 432 * x + 101) (by omega))
                  (show (3 * (432 * x + 101) + 1) / 2 = 648 * x + 152 by omega)]
              rw [run_cons_eq (step_H (x := 648 * x + 152) (by omega))
                  (show (648 * x + 152) / 2 = 324 * x + 76 by omega)]
              rw [run_cons_eq (step_H (x := 324 * x + 76) (by omega))
                  (show (324 * x + 76) / 2 = 162 * x + 38 by omega)]
              rw [run_cons_eq (step_H (x := 162 * x + 38) (by omega))
                  (show (162 * x + 38) / 2 = 81 * x + 19 by omega)]
              rw [run_cons_eq (step_H (x := 81 * x + 19) (by omega))
                  (show (81 * x + 19) / 2 = (81 * x + 19) / 2 by omega)]
              rcases (show x % 972 = 91 ∨ x % 972 = 577 by omega) with h7 | h7
              · clear h6
                rw [run_cons_none (step_H_none (x := (81 * x + 19) / 2) (by omega)), if_neg (by omega)]
              · clear h6
                rw [run_cons_eq (step_H (x := (81 * x + 19) / 2) (by omega))
                    (show ((81 * x + 19) / 2) / 2 = (81 * x + 19) / 4 by omega)]
                rcases (show x % 1944 = 577 ∨ x % 1944 = 1549 by omega) with h8 | h8
                · clear h7
                  rw [run_cons_none (step_H_none (x := (81 * x + 19) / 4) (by omega)), if_neg (by omega)]
                · clear h7
                  rw [run_cons_eq (step_H (x := (81 * x + 19) / 4) (by omega))
                      (show ((81 * x + 19) / 4) / 2 = (81 * x + 19) / 8 by omega)]
                  rw [run_cons_eq (step_Oi (x := (81 * x + 19) / 8) (by omega))
                      (show (2 * ((81 * x + 19) / 8) - 1) / 3 = (27 * x + 5) / 4 by omega)]
                  rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                      (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                  rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                      (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                  rw [if_pos (by omega)]
                  show some (3 * x) = some (3 * x)
                  rfl
            · clear h5
              rw [run_cons_none (step_R_none (j := 6) (x := (8192 * x + 1915) / 81) (by omega)), if_neg (by omega)]
            · clear h5
              rw [run_cons_eq (step_R (j := 6) (x := (8192 * x + 1915) / 81) (by omega))
                  (show 1 + 3 ^ 6 * ((8192 * x + 1915) / 81) = 73728 * x + 17236 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
              rw [run_cons_eq (step_H (x := 73728 * x + 17236) (by omega))
                  (show (73728 * x + 17236) / 2 = 36864 * x + 8618 by omega)]
              rw [run_cons_eq (step_H (x := 36864 * x + 8618) (by omega))
                  (show (36864 * x + 8618) / 2 = 18432 * x + 4309 by omega)]
              rw [run_cons_eq (step_O (x := 18432 * x + 4309) (by omega))
                  (show (3 * (18432 * x + 4309) + 1) / 2 = 27648 * x + 6464 by omega)]
              rw [run_cons_eq (step_H (x := 27648 * x + 6464) (by omega))
                  (show (27648 * x + 6464) / 2 = 13824 * x + 3232 by omega)]
              rw [run_cons_eq (step_H (x := 13824 * x + 3232) (by omega))
                  (show (13824 * x + 3232) / 2 = 6912 * x + 1616 by omega)]
              rw [run_cons_eq (step_H (x := 6912 * x + 1616) (by omega))
                  (show (6912 * x + 1616) / 2 = 3456 * x + 808 by omega)]
              rw [run_cons_eq (step_H (x := 3456 * x + 808) (by omega))
                  (show (3456 * x + 808) / 2 = 1728 * x + 404 by omega)]
              rw [run_cons_eq (step_H (x := 1728 * x + 404) (by omega))
                  (show (1728 * x + 404) / 2 = 864 * x + 202 by omega)]
              rw [run_cons_eq (step_H (x := 864 * x + 202) (by omega))
                  (show (864 * x + 202) / 2 = 432 * x + 101 by omega)]
              rw [run_cons_eq (step_O (x := 432 * x + 101) (by omega))
                  (show (3 * (432 * x + 101) + 1) / 2 = 648 * x + 152 by omega)]
              rw [run_cons_eq (step_H (x := 648 * x + 152) (by omega))
                  (show (648 * x + 152) / 2 = 324 * x + 76 by omega)]
              rw [run_cons_eq (step_H (x := 324 * x + 76) (by omega))
                  (show (324 * x + 76) / 2 = 162 * x + 38 by omega)]
              rw [run_cons_eq (step_H (x := 162 * x + 38) (by omega))
                  (show (162 * x + 38) / 2 = 81 * x + 19 by omega)]
              rw [run_cons_eq (step_H (x := 81 * x + 19) (by omega))
                  (show (81 * x + 19) / 2 = (81 * x + 19) / 2 by omega)]
              rcases (show x % 972 = 415 ∨ x % 972 = 901 by omega) with h9 | h9
              · clear h6
                rw [run_cons_none (step_H_none (x := (81 * x + 19) / 2) (by omega)), if_neg (by omega)]
              · clear h6
                rw [run_cons_eq (step_H (x := (81 * x + 19) / 2) (by omega))
                    (show ((81 * x + 19) / 2) / 2 = (81 * x + 19) / 4 by omega)]
                rcases (show x % 1944 = 901 ∨ x % 1944 = 1873 by omega) with h10 | h10
                · clear h9
                  rw [run_cons_eq (step_H (x := (81 * x + 19) / 4) (by omega))
                      (show ((81 * x + 19) / 4) / 2 = (81 * x + 19) / 8 by omega)]
                  rw [run_cons_eq (step_Oi (x := (81 * x + 19) / 8) (by omega))
                      (show (2 * ((81 * x + 19) / 8) - 1) / 3 = (27 * x + 5) / 4 by omega)]
                  rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                      (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                  rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                      (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                  rw [if_pos (by omega)]
                  show some (3 * x) = some (3 * x)
                  rfl
                · clear h9
                  rw [run_cons_none (step_H_none (x := (81 * x + 19) / 4) (by omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_none (step_Oi_none (x := (4096 * x + 971) / 27) (by omega)), if_neg (by omega)]
      · clear h2
        rw [run_cons_none (step_Oi_none (x := (512 * x + 124) / 3) (by omega)), if_neg (by omega)]
      · clear h2
        rw [run_cons_none (step_Oi_none (x := (512 * x + 124) / 3) (by omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_Oi_none (x := 64 * x + 16) (by omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_Oi_none (x := 64 * x + 16) (by omega)), if_neg (by omega)]

/-- Path B. -/
def pathB : List Op :=
  [.O, .H, .H, .H, .O, .D, .D, .Oi, .Oi, .D, .Oi, .D, .D, .D, .Oi, .D, .Oi, .Oi, (.R 6), .H,
    .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .Oi, .Oi, .Oi]

set_option maxHeartbeats 0 in
/-- `pathB` is valid exactly for `x % 7776 = 1765 ∨ x % 7776 = 4357`, and then composes to `x ↦ 3x`. -/
theorem run_pathB (x : ℕ) :
    run pathB x = if x % 7776 = 1765 ∨ x % 7776 = 4357 then some (3 * x) else none := by
  unfold pathB
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h11 | h11
  · rw [run_cons_none (step_O_none (x := x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_O (x := x) (by omega))
        (show (3 * (x) + 1) / 2 = (3 * x + 1) / 2 by omega)]
    rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h12 | h12
    · clear h11
      rw [run_cons_eq (step_H (x := (3 * x + 1) / 2) (by omega))
          (show ((3 * x + 1) / 2) / 2 = (3 * x + 1) / 4 by omega)]
      rcases (show x % 8 = 1 ∨ x % 8 = 5 by omega) with h13 | h13
      · clear h12
        rw [run_cons_none (step_H_none (x := (3 * x + 1) / 4) (by omega)), if_neg (by omega)]
      · clear h12
        rw [run_cons_eq (step_H (x := (3 * x + 1) / 4) (by omega))
            (show ((3 * x + 1) / 4) / 2 = (3 * x + 1) / 8 by omega)]
        rcases (show x % 16 = 5 ∨ x % 16 = 13 by omega) with h14 | h14
        · clear h13
          rw [run_cons_eq (step_H (x := (3 * x + 1) / 8) (by omega))
              (show ((3 * x + 1) / 8) / 2 = (3 * x + 1) / 16 by omega)]
          rcases (show x % 32 = 5 ∨ x % 32 = 21 by omega) with h15 | h15
          · clear h14
            rw [run_cons_eq (step_O (x := (3 * x + 1) / 16) (by omega))
                (show (3 * ((3 * x + 1) / 16) + 1) / 2 = (9 * x + 19) / 32 by omega)]
            rw [run_cons_eq (o := .D) (x := (9 * x + 19) / 32) rfl (show 2 * ((9 * x + 19) / 32) = (9 * x + 19) / 16 by omega)]
            rw [run_cons_eq (o := .D) (x := (9 * x + 19) / 16) rfl (show 2 * ((9 * x + 19) / 16) = (9 * x + 19) / 8 by omega)]
            rw [run_cons_eq (step_Oi (x := (9 * x + 19) / 8) (by omega))
                (show (2 * ((9 * x + 19) / 8) - 1) / 3 = (3 * x + 5) / 4 by omega)]
            rw [run_cons_eq (step_Oi (x := (3 * x + 5) / 4) (by omega))
                (show (2 * ((3 * x + 5) / 4) - 1) / 3 = (x + 1) / 2 by omega)]
            rw [run_cons_eq (o := .D) (x := (x + 1) / 2) rfl (show 2 * ((x + 1) / 2) = x + 1 by omega)]
            rcases (show x % 96 = 5 ∨ x % 96 = 37 ∨ x % 96 = 69 by omega) with h16 | h16 | h16
            · clear h15
              rw [run_cons_none (step_Oi_none (x := x + 1) (by omega)), if_neg (by omega)]
            · clear h15
              rw [run_cons_eq (step_Oi (x := x + 1) (by omega))
                  (show (2 * (x + 1) - 1) / 3 = (2 * x + 1) / 3 by omega)]
              rw [run_cons_eq (o := .D) (x := (2 * x + 1) / 3) rfl (show 2 * ((2 * x + 1) / 3) = (4 * x + 2) / 3 by omega)]
              rw [run_cons_eq (o := .D) (x := (4 * x + 2) / 3) rfl (show 2 * ((4 * x + 2) / 3) = (8 * x + 4) / 3 by omega)]
              rw [run_cons_eq (o := .D) (x := (8 * x + 4) / 3) rfl (show 2 * ((8 * x + 4) / 3) = (16 * x + 8) / 3 by omega)]
              rcases (show x % 288 = 37 ∨ x % 288 = 133 ∨ x % 288 = 229 by omega) with h17 | h17 | h17
              · clear h16
                rw [run_cons_eq (step_Oi (x := (16 * x + 8) / 3) (by omega))
                    (show (2 * ((16 * x + 8) / 3) - 1) / 3 = (32 * x + 13) / 9 by omega)]
                rw [run_cons_eq (o := .D) (x := (32 * x + 13) / 9) rfl (show 2 * ((32 * x + 13) / 9) = (64 * x + 26) / 9 by omega)]
                rcases (show x % 864 = 37 ∨ x % 864 = 325 ∨ x % 864 = 613 by omega) with h18 | h18 | h18
                · clear h17
                  rw [run_cons_eq (step_Oi (x := (64 * x + 26) / 9) (by omega))
                      (show (2 * ((64 * x + 26) / 9) - 1) / 3 = (128 * x + 43) / 27 by omega)]
                  rcases (show x % 2592 = 37 ∨ x % 2592 = 901 ∨ x % 2592 = 1765 by omega) with h19 | h19 | h19
                  · clear h18
                    rw [run_cons_none (step_Oi_none (x := (128 * x + 43) / 27) (by omega)), if_neg (by omega)]
                  · clear h18
                    rw [run_cons_none (step_Oi_none (x := (128 * x + 43) / 27) (by omega)), if_neg (by omega)]
                  · clear h18
                    rw [run_cons_eq (step_Oi (x := (128 * x + 43) / 27) (by omega))
                        (show (2 * ((128 * x + 43) / 27) - 1) / 3 = (256 * x + 59) / 81 by omega)]
                    rcases (show x % 7776 = 1765 ∨ x % 7776 = 4357 ∨ x % 7776 = 6949 by omega) with h20 | h20 | h20
                    · clear h19
                      rw [run_cons_eq (step_R (j := 6) (x := (256 * x + 59) / 81) (by omega))
                          (show 1 + 3 ^ 6 * ((256 * x + 59) / 81) = 2304 * x + 532 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                      rw [run_cons_eq (step_H (x := 2304 * x + 532) (by omega))
                          (show (2304 * x + 532) / 2 = 1152 * x + 266 by omega)]
                      rw [run_cons_eq (step_H (x := 1152 * x + 266) (by omega))
                          (show (1152 * x + 266) / 2 = 576 * x + 133 by omega)]
                      rw [run_cons_eq (step_O (x := 576 * x + 133) (by omega))
                          (show (3 * (576 * x + 133) + 1) / 2 = 864 * x + 200 by omega)]
                      rw [run_cons_eq (step_H (x := 864 * x + 200) (by omega))
                          (show (864 * x + 200) / 2 = 432 * x + 100 by omega)]
                      rw [run_cons_eq (step_H (x := 432 * x + 100) (by omega))
                          (show (432 * x + 100) / 2 = 216 * x + 50 by omega)]
                      rw [run_cons_eq (step_H (x := 216 * x + 50) (by omega))
                          (show (216 * x + 50) / 2 = 108 * x + 25 by omega)]
                      rw [run_cons_eq (step_O (x := 108 * x + 25) (by omega))
                          (show (3 * (108 * x + 25) + 1) / 2 = 162 * x + 38 by omega)]
                      rw [run_cons_eq (step_H (x := 162 * x + 38) (by omega))
                          (show (162 * x + 38) / 2 = 81 * x + 19 by omega)]
                      rw [run_cons_eq (step_H (x := 81 * x + 19) (by omega))
                          (show (81 * x + 19) / 2 = (81 * x + 19) / 2 by omega)]
                      rw [run_cons_eq (step_H (x := (81 * x + 19) / 2) (by omega))
                          (show ((81 * x + 19) / 2) / 2 = (81 * x + 19) / 4 by omega)]
                      rw [run_cons_eq (step_H (x := (81 * x + 19) / 4) (by omega))
                          (show ((81 * x + 19) / 4) / 2 = (81 * x + 19) / 8 by omega)]
                      rw [run_cons_eq (step_Oi (x := (81 * x + 19) / 8) (by omega))
                          (show (2 * ((81 * x + 19) / 8) - 1) / 3 = (27 * x + 5) / 4 by omega)]
                      rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                          (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                      rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                          (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                      rw [if_pos (by omega)]
                      show some (3 * x) = some (3 * x)
                      rfl
                    · clear h19
                      rw [run_cons_eq (step_R (j := 6) (x := (256 * x + 59) / 81) (by omega))
                          (show 1 + 3 ^ 6 * ((256 * x + 59) / 81) = 2304 * x + 532 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                      rw [run_cons_eq (step_H (x := 2304 * x + 532) (by omega))
                          (show (2304 * x + 532) / 2 = 1152 * x + 266 by omega)]
                      rw [run_cons_eq (step_H (x := 1152 * x + 266) (by omega))
                          (show (1152 * x + 266) / 2 = 576 * x + 133 by omega)]
                      rw [run_cons_eq (step_O (x := 576 * x + 133) (by omega))
                          (show (3 * (576 * x + 133) + 1) / 2 = 864 * x + 200 by omega)]
                      rw [run_cons_eq (step_H (x := 864 * x + 200) (by omega))
                          (show (864 * x + 200) / 2 = 432 * x + 100 by omega)]
                      rw [run_cons_eq (step_H (x := 432 * x + 100) (by omega))
                          (show (432 * x + 100) / 2 = 216 * x + 50 by omega)]
                      rw [run_cons_eq (step_H (x := 216 * x + 50) (by omega))
                          (show (216 * x + 50) / 2 = 108 * x + 25 by omega)]
                      rw [run_cons_eq (step_O (x := 108 * x + 25) (by omega))
                          (show (3 * (108 * x + 25) + 1) / 2 = 162 * x + 38 by omega)]
                      rw [run_cons_eq (step_H (x := 162 * x + 38) (by omega))
                          (show (162 * x + 38) / 2 = 81 * x + 19 by omega)]
                      rw [run_cons_eq (step_H (x := 81 * x + 19) (by omega))
                          (show (81 * x + 19) / 2 = (81 * x + 19) / 2 by omega)]
                      rw [run_cons_eq (step_H (x := (81 * x + 19) / 2) (by omega))
                          (show ((81 * x + 19) / 2) / 2 = (81 * x + 19) / 4 by omega)]
                      rw [run_cons_eq (step_H (x := (81 * x + 19) / 4) (by omega))
                          (show ((81 * x + 19) / 4) / 2 = (81 * x + 19) / 8 by omega)]
                      rw [run_cons_eq (step_Oi (x := (81 * x + 19) / 8) (by omega))
                          (show (2 * ((81 * x + 19) / 8) - 1) / 3 = (27 * x + 5) / 4 by omega)]
                      rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                          (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                      rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                          (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                      rw [if_pos (by omega)]
                      show some (3 * x) = some (3 * x)
                      rfl
                    · clear h19
                      rw [run_cons_none (step_R_none (j := 6) (x := (256 * x + 59) / 81) (by omega)), if_neg (by omega)]
                · clear h17
                  rw [run_cons_none (step_Oi_none (x := (64 * x + 26) / 9) (by omega)), if_neg (by omega)]
                · clear h17
                  rw [run_cons_none (step_Oi_none (x := (64 * x + 26) / 9) (by omega)), if_neg (by omega)]
              · clear h16
                rw [run_cons_none (step_Oi_none (x := (16 * x + 8) / 3) (by omega)), if_neg (by omega)]
              · clear h16
                rw [run_cons_none (step_Oi_none (x := (16 * x + 8) / 3) (by omega)), if_neg (by omega)]
            · clear h15
              rw [run_cons_none (step_Oi_none (x := x + 1) (by omega)), if_neg (by omega)]
          · clear h14
            rw [run_cons_none (step_O_none (x := (3 * x + 1) / 16) (by omega)), if_neg (by omega)]
        · clear h13
          rw [run_cons_none (step_H_none (x := (3 * x + 1) / 8) (by omega)), if_neg (by omega)]
    · clear h11
      rw [run_cons_none (step_H_none (x := (3 * x + 1) / 2) (by omega)), if_neg (by omega)]

end CollatzConjecture.S6DirectPaths1989AB
