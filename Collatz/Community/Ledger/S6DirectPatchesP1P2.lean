import Collatz.Community.Ledger.S6DirectPathsAD

/-!
# Direct s=6 patches P1 and P2 (n-195382e94e)

Ops and `run` from `S6DirectPathsAD`. P1
`D D D Oi Oi D D D D D D Oi Oi Oi R6 H H H H H H H H H H H H H O H H H O D D Oi Oi` composes
`x ↦ 3x` and is valid exactly for `x mod 11664 ∈ {3169, 7057}`. P2
`D D D Oi D D Oi D Oi D Oi R7 H H O O H H O H H H H H H O H H O D D D Ri6 O D D Oi Oi`
composes `x ↦ 3x` and is valid exactly for `x mod 15552 ∈ {433, 10801}`, i.e. on 18 residues
mod 139968 (`P2_mod_139968`).
-/

namespace CollatzConjecture.S6DirectPatchesP1P2

open S6DirectPathsAD

/-- Patch P1. -/
def P1 : List Op :=
  [.D, .D, .D, .Oi, .Oi, .D, .D, .D, .D, .D, .D, .Oi, .Oi, .Oi, (.R 6), .H, .H, .H, .H, .H,
    .H, .H, .H, .H, .H, .H, .H, .H, .O, .H, .H, .H, .O, .D, .D, .Oi, .Oi]

set_option maxHeartbeats 0 in
/-- `P1` is valid exactly for `x % 11664 = 3169 ∨ x % 11664 = 7057`, and then composes to `x ↦ 3x`. -/
theorem run_P1 (x : ℕ) :
    run P1 x = if x % 11664 = 3169 ∨ x % 11664 = 7057 then some (3 * x) else none := by
  unfold P1
  rw [run_cons_eq (o := .D) (x := x) rfl (show 2 * (x) = 2 * x by omega)]
  rw [run_cons_eq (o := .D) (x := 2 * x) rfl (show 2 * (2 * x) = 4 * x by omega)]
  rw [run_cons_eq (o := .D) (x := 4 * x) rfl (show 2 * (4 * x) = 8 * x by omega)]
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h1 | h1 | h1
  · rw [run_cons_none (step_Oi_none (x := 8 * x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_Oi (x := 8 * x) (by omega))
        (show (2 * (8 * x) - 1) / 3 = (16 * x - 1) / 3 by omega)]
    rcases (show x % 9 = 1 ∨ x % 9 = 4 ∨ x % 9 = 7 by omega) with h2 | h2 | h2
    · clear h1
      rw [run_cons_eq (step_Oi (x := (16 * x - 1) / 3) (by omega))
          (show (2 * ((16 * x - 1) / 3) - 1) / 3 = (32 * x - 5) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (32 * x - 5) / 9) rfl (show 2 * ((32 * x - 5) / 9) = (64 * x - 10) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (64 * x - 10) / 9) rfl (show 2 * ((64 * x - 10) / 9) = (128 * x - 20) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (128 * x - 20) / 9) rfl (show 2 * ((128 * x - 20) / 9) = (256 * x - 40) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (256 * x - 40) / 9) rfl (show 2 * ((256 * x - 40) / 9) = (512 * x - 80) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (512 * x - 80) / 9) rfl (show 2 * ((512 * x - 80) / 9) = (1024 * x - 160) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (1024 * x - 160) / 9) rfl (show 2 * ((1024 * x - 160) / 9) = (2048 * x - 320) / 9 by omega)]
      rcases (show x % 27 = 1 ∨ x % 27 = 10 ∨ x % 27 = 19 by omega) with h3 | h3 | h3
      · clear h2
        rw [run_cons_none (step_Oi_none (x := (2048 * x - 320) / 9) (by omega)), if_neg (by omega)]
      · clear h2
        rw [run_cons_eq (step_Oi (x := (2048 * x - 320) / 9) (by omega))
            (show (2 * ((2048 * x - 320) / 9) - 1) / 3 = (4096 * x - 649) / 27 by omega)]
        rcases (show x % 81 = 10 ∨ x % 81 = 37 ∨ x % 81 = 64 by omega) with h4 | h4 | h4
        · clear h3
          rw [run_cons_eq (step_Oi (x := (4096 * x - 649) / 27) (by omega))
              (show (2 * ((4096 * x - 649) / 27) - 1) / 3 = (8192 * x - 1325) / 81 by omega)]
          rcases (show x % 243 = 10 ∨ x % 243 = 91 ∨ x % 243 = 172 by omega) with h5 | h5 | h5
          · clear h4
            rw [run_cons_eq (step_Oi (x := (8192 * x - 1325) / 81) (by omega))
                (show (2 * ((8192 * x - 1325) / 81) - 1) / 3 = (16384 * x - 2731) / 243 by omega)]
            rcases (show x % 729 = 10 ∨ x % 729 = 253 ∨ x % 729 = 496 by omega) with h6 | h6 | h6
            · clear h5
              rw [run_cons_none (step_R_none (j := 6) (x := (16384 * x - 2731) / 243) (by omega)), if_neg (by omega)]
            · clear h5
              rw [run_cons_eq (step_R (j := 6) (x := (16384 * x - 2731) / 243) (by omega))
                  (show 1 + 3 ^ 6 * ((16384 * x - 2731) / 243) = 49152 * x - 8192 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
              rw [run_cons_eq (step_H (x := 49152 * x - 8192) (by omega))
                  (show (49152 * x - 8192) / 2 = 24576 * x - 4096 by omega)]
              rw [run_cons_eq (step_H (x := 24576 * x - 4096) (by omega))
                  (show (24576 * x - 4096) / 2 = 12288 * x - 2048 by omega)]
              rw [run_cons_eq (step_H (x := 12288 * x - 2048) (by omega))
                  (show (12288 * x - 2048) / 2 = 6144 * x - 1024 by omega)]
              rw [run_cons_eq (step_H (x := 6144 * x - 1024) (by omega))
                  (show (6144 * x - 1024) / 2 = 3072 * x - 512 by omega)]
              rw [run_cons_eq (step_H (x := 3072 * x - 512) (by omega))
                  (show (3072 * x - 512) / 2 = 1536 * x - 256 by omega)]
              rw [run_cons_eq (step_H (x := 1536 * x - 256) (by omega))
                  (show (1536 * x - 256) / 2 = 768 * x - 128 by omega)]
              rw [run_cons_eq (step_H (x := 768 * x - 128) (by omega))
                  (show (768 * x - 128) / 2 = 384 * x - 64 by omega)]
              rw [run_cons_eq (step_H (x := 384 * x - 64) (by omega))
                  (show (384 * x - 64) / 2 = 192 * x - 32 by omega)]
              rw [run_cons_eq (step_H (x := 192 * x - 32) (by omega))
                  (show (192 * x - 32) / 2 = 96 * x - 16 by omega)]
              rw [run_cons_eq (step_H (x := 96 * x - 16) (by omega))
                  (show (96 * x - 16) / 2 = 48 * x - 8 by omega)]
              rw [run_cons_eq (step_H (x := 48 * x - 8) (by omega))
                  (show (48 * x - 8) / 2 = 24 * x - 4 by omega)]
              rw [run_cons_eq (step_H (x := 24 * x - 4) (by omega))
                  (show (24 * x - 4) / 2 = 12 * x - 2 by omega)]
              rw [run_cons_eq (step_H (x := 12 * x - 2) (by omega))
                  (show (12 * x - 2) / 2 = 6 * x - 1 by omega)]
              rw [run_cons_eq (step_O (x := 6 * x - 1) (by omega))
                  (show (3 * (6 * x - 1) + 1) / 2 = 9 * x - 1 by omega)]
              rcases (show x % 1458 = 253 ∨ x % 1458 = 982 by omega) with h7 | h7
              · clear h6
                rw [run_cons_eq (step_H (x := 9 * x - 1) (by omega))
                    (show (9 * x - 1) / 2 = (9 * x - 1) / 2 by omega)]
                rcases (show x % 2916 = 253 ∨ x % 2916 = 1711 by omega) with h8 | h8
                · clear h7
                  rw [run_cons_eq (step_H (x := (9 * x - 1) / 2) (by omega))
                      (show ((9 * x - 1) / 2) / 2 = (9 * x - 1) / 4 by omega)]
                  rcases (show x % 5832 = 253 ∨ x % 5832 = 3169 by omega) with h9 | h9
                  · clear h8
                    rw [run_cons_none (step_H_none (x := (9 * x - 1) / 4) (by omega)), if_neg (by omega)]
                  · clear h8
                    rw [run_cons_eq (step_H (x := (9 * x - 1) / 4) (by omega))
                        (show ((9 * x - 1) / 4) / 2 = (9 * x - 1) / 8 by omega)]
                    rcases (show x % 11664 = 3169 ∨ x % 11664 = 9001 by omega) with h10 | h10
                    · clear h9
                      rw [run_cons_eq (step_O (x := (9 * x - 1) / 8) (by omega))
                          (show (3 * ((9 * x - 1) / 8) + 1) / 2 = (27 * x + 5) / 16 by omega)]
                      rw [run_cons_eq (o := .D) (x := (27 * x + 5) / 16) rfl (show 2 * ((27 * x + 5) / 16) = (27 * x + 5) / 8 by omega)]
                      rw [run_cons_eq (o := .D) (x := (27 * x + 5) / 8) rfl (show 2 * ((27 * x + 5) / 8) = (27 * x + 5) / 4 by omega)]
                      rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                          (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                      rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                          (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                      rw [if_pos (by omega)]
                      show some (3 * x) = some (3 * x)
                      rfl
                    · clear h9
                      rw [run_cons_none (step_O_none (x := (9 * x - 1) / 8) (by omega)), if_neg (by omega)]
                · clear h7
                  rw [run_cons_none (step_H_none (x := (9 * x - 1) / 2) (by omega)), if_neg (by omega)]
              · clear h6
                rw [run_cons_none (step_H_none (x := 9 * x - 1) (by omega)), if_neg (by omega)]
            · clear h5
              rw [run_cons_eq (step_R (j := 6) (x := (16384 * x - 2731) / 243) (by omega))
                  (show 1 + 3 ^ 6 * ((16384 * x - 2731) / 243) = 49152 * x - 8192 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
              rw [run_cons_eq (step_H (x := 49152 * x - 8192) (by omega))
                  (show (49152 * x - 8192) / 2 = 24576 * x - 4096 by omega)]
              rw [run_cons_eq (step_H (x := 24576 * x - 4096) (by omega))
                  (show (24576 * x - 4096) / 2 = 12288 * x - 2048 by omega)]
              rw [run_cons_eq (step_H (x := 12288 * x - 2048) (by omega))
                  (show (12288 * x - 2048) / 2 = 6144 * x - 1024 by omega)]
              rw [run_cons_eq (step_H (x := 6144 * x - 1024) (by omega))
                  (show (6144 * x - 1024) / 2 = 3072 * x - 512 by omega)]
              rw [run_cons_eq (step_H (x := 3072 * x - 512) (by omega))
                  (show (3072 * x - 512) / 2 = 1536 * x - 256 by omega)]
              rw [run_cons_eq (step_H (x := 1536 * x - 256) (by omega))
                  (show (1536 * x - 256) / 2 = 768 * x - 128 by omega)]
              rw [run_cons_eq (step_H (x := 768 * x - 128) (by omega))
                  (show (768 * x - 128) / 2 = 384 * x - 64 by omega)]
              rw [run_cons_eq (step_H (x := 384 * x - 64) (by omega))
                  (show (384 * x - 64) / 2 = 192 * x - 32 by omega)]
              rw [run_cons_eq (step_H (x := 192 * x - 32) (by omega))
                  (show (192 * x - 32) / 2 = 96 * x - 16 by omega)]
              rw [run_cons_eq (step_H (x := 96 * x - 16) (by omega))
                  (show (96 * x - 16) / 2 = 48 * x - 8 by omega)]
              rw [run_cons_eq (step_H (x := 48 * x - 8) (by omega))
                  (show (48 * x - 8) / 2 = 24 * x - 4 by omega)]
              rw [run_cons_eq (step_H (x := 24 * x - 4) (by omega))
                  (show (24 * x - 4) / 2 = 12 * x - 2 by omega)]
              rw [run_cons_eq (step_H (x := 12 * x - 2) (by omega))
                  (show (12 * x - 2) / 2 = 6 * x - 1 by omega)]
              rw [run_cons_eq (step_O (x := 6 * x - 1) (by omega))
                  (show (3 * (6 * x - 1) + 1) / 2 = 9 * x - 1 by omega)]
              rcases (show x % 1458 = 496 ∨ x % 1458 = 1225 by omega) with h11 | h11
              · clear h6
                rw [run_cons_none (step_H_none (x := 9 * x - 1) (by omega)), if_neg (by omega)]
              · clear h6
                rw [run_cons_eq (step_H (x := 9 * x - 1) (by omega))
                    (show (9 * x - 1) / 2 = (9 * x - 1) / 2 by omega)]
                rcases (show x % 2916 = 1225 ∨ x % 2916 = 2683 by omega) with h12 | h12
                · clear h11
                  rw [run_cons_eq (step_H (x := (9 * x - 1) / 2) (by omega))
                      (show ((9 * x - 1) / 2) / 2 = (9 * x - 1) / 4 by omega)]
                  rcases (show x % 5832 = 1225 ∨ x % 5832 = 4141 by omega) with h13 | h13
                  · clear h12
                    rw [run_cons_eq (step_H (x := (9 * x - 1) / 4) (by omega))
                        (show ((9 * x - 1) / 4) / 2 = (9 * x - 1) / 8 by omega)]
                    rcases (show x % 11664 = 1225 ∨ x % 11664 = 7057 by omega) with h14 | h14
                    · clear h13
                      rw [run_cons_none (step_O_none (x := (9 * x - 1) / 8) (by omega)), if_neg (by omega)]
                    · clear h13
                      rw [run_cons_eq (step_O (x := (9 * x - 1) / 8) (by omega))
                          (show (3 * ((9 * x - 1) / 8) + 1) / 2 = (27 * x + 5) / 16 by omega)]
                      rw [run_cons_eq (o := .D) (x := (27 * x + 5) / 16) rfl (show 2 * ((27 * x + 5) / 16) = (27 * x + 5) / 8 by omega)]
                      rw [run_cons_eq (o := .D) (x := (27 * x + 5) / 8) rfl (show 2 * ((27 * x + 5) / 8) = (27 * x + 5) / 4 by omega)]
                      rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                          (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                      rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                          (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                      rw [if_pos (by omega)]
                      show some (3 * x) = some (3 * x)
                      rfl
                  · clear h12
                    rw [run_cons_none (step_H_none (x := (9 * x - 1) / 4) (by omega)), if_neg (by omega)]
                · clear h11
                  rw [run_cons_none (step_H_none (x := (9 * x - 1) / 2) (by omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_none (step_Oi_none (x := (8192 * x - 1325) / 81) (by omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_none (step_Oi_none (x := (8192 * x - 1325) / 81) (by omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_none (step_Oi_none (x := (4096 * x - 649) / 27) (by omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_none (step_Oi_none (x := (4096 * x - 649) / 27) (by omega)), if_neg (by omega)]
      · clear h2
        rw [run_cons_none (step_Oi_none (x := (2048 * x - 320) / 9) (by omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_Oi_none (x := (16 * x - 1) / 3) (by omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_Oi_none (x := (16 * x - 1) / 3) (by omega)), if_neg (by omega)]
  · rw [run_cons_none (step_Oi_none (x := 8 * x) (by omega)), if_neg (by omega)]

/-- Patch P2. -/
def P2 : List Op :=
  [.D, .D, .D, .Oi, .D, .D, .Oi, .D, .Oi, .D, .Oi, (.R 7), .H, .H, .O, .O, .H, .H, .O, .H,
    .H, .H, .H, .H, .H, .O, .H, .H, .O, .D, .D, .D, (.Ri 6), .O, .D, .D, .Oi, .Oi]

set_option maxHeartbeats 0 in
/-- `P2` is valid exactly for `x % 15552 = 433 ∨ x % 15552 = 10801`, and then composes to `x ↦ 3x`. -/
theorem run_P2 (x : ℕ) :
    run P2 x = if x % 15552 = 433 ∨ x % 15552 = 10801 then some (3 * x) else none := by
  unfold P2
  rw [run_cons_eq (o := .D) (x := x) rfl (show 2 * (x) = 2 * x by omega)]
  rw [run_cons_eq (o := .D) (x := 2 * x) rfl (show 2 * (2 * x) = 4 * x by omega)]
  rw [run_cons_eq (o := .D) (x := 4 * x) rfl (show 2 * (4 * x) = 8 * x by omega)]
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h15 | h15 | h15
  · rw [run_cons_none (step_Oi_none (x := 8 * x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_Oi (x := 8 * x) (by omega))
        (show (2 * (8 * x) - 1) / 3 = (16 * x - 1) / 3 by omega)]
    rw [run_cons_eq (o := .D) (x := (16 * x - 1) / 3) rfl (show 2 * ((16 * x - 1) / 3) = (32 * x - 2) / 3 by omega)]
    rw [run_cons_eq (o := .D) (x := (32 * x - 2) / 3) rfl (show 2 * ((32 * x - 2) / 3) = (64 * x - 4) / 3 by omega)]
    rcases (show x % 9 = 1 ∨ x % 9 = 4 ∨ x % 9 = 7 by omega) with h16 | h16 | h16
    · clear h15
      rw [run_cons_eq (step_Oi (x := (64 * x - 4) / 3) (by omega))
          (show (2 * ((64 * x - 4) / 3) - 1) / 3 = (128 * x - 11) / 9 by omega)]
      rw [run_cons_eq (o := .D) (x := (128 * x - 11) / 9) rfl (show 2 * ((128 * x - 11) / 9) = (256 * x - 22) / 9 by omega)]
      rcases (show x % 27 = 1 ∨ x % 27 = 10 ∨ x % 27 = 19 by omega) with h17 | h17 | h17
      · clear h16
        rw [run_cons_eq (step_Oi (x := (256 * x - 22) / 9) (by omega))
            (show (2 * ((256 * x - 22) / 9) - 1) / 3 = (512 * x - 53) / 27 by omega)]
        rw [run_cons_eq (o := .D) (x := (512 * x - 53) / 27) rfl (show 2 * ((512 * x - 53) / 27) = (1024 * x - 106) / 27 by omega)]
        rcases (show x % 81 = 1 ∨ x % 81 = 28 ∨ x % 81 = 55 by omega) with h18 | h18 | h18
        · clear h17
          rw [run_cons_none (step_Oi_none (x := (1024 * x - 106) / 27) (by omega)), if_neg (by omega)]
        · clear h17
          rw [run_cons_eq (step_Oi (x := (1024 * x - 106) / 27) (by omega))
              (show (2 * ((1024 * x - 106) / 27) - 1) / 3 = (2048 * x - 239) / 81 by omega)]
          rcases (show x % 243 = 28 ∨ x % 243 = 109 ∨ x % 243 = 190 by omega) with h19 | h19 | h19
          · clear h18
            rw [run_cons_none (step_R_none (j := 7) (x := (2048 * x - 239) / 81) (by omega)), if_neg (by omega)]
          · clear h18
            rw [run_cons_eq (step_R (j := 7) (x := (2048 * x - 239) / 81) (by omega))
                (show 1 + 3 ^ 7 * ((2048 * x - 239) / 81) = 55296 * x - 6452 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
            rw [run_cons_eq (step_H (x := 55296 * x - 6452) (by omega))
                (show (55296 * x - 6452) / 2 = 27648 * x - 3226 by omega)]
            rw [run_cons_eq (step_H (x := 27648 * x - 3226) (by omega))
                (show (27648 * x - 3226) / 2 = 13824 * x - 1613 by omega)]
            rw [run_cons_eq (step_O (x := 13824 * x - 1613) (by omega))
                (show (3 * (13824 * x - 1613) + 1) / 2 = 20736 * x - 2419 by omega)]
            rw [run_cons_eq (step_O (x := 20736 * x - 2419) (by omega))
                (show (3 * (20736 * x - 2419) + 1) / 2 = 31104 * x - 3628 by omega)]
            rw [run_cons_eq (step_H (x := 31104 * x - 3628) (by omega))
                (show (31104 * x - 3628) / 2 = 15552 * x - 1814 by omega)]
            rw [run_cons_eq (step_H (x := 15552 * x - 1814) (by omega))
                (show (15552 * x - 1814) / 2 = 7776 * x - 907 by omega)]
            rw [run_cons_eq (step_O (x := 7776 * x - 907) (by omega))
                (show (3 * (7776 * x - 907) + 1) / 2 = 11664 * x - 1360 by omega)]
            rw [run_cons_eq (step_H (x := 11664 * x - 1360) (by omega))
                (show (11664 * x - 1360) / 2 = 5832 * x - 680 by omega)]
            rw [run_cons_eq (step_H (x := 5832 * x - 680) (by omega))
                (show (5832 * x - 680) / 2 = 2916 * x - 340 by omega)]
            rw [run_cons_eq (step_H (x := 2916 * x - 340) (by omega))
                (show (2916 * x - 340) / 2 = 1458 * x - 170 by omega)]
            rw [run_cons_eq (step_H (x := 1458 * x - 170) (by omega))
                (show (1458 * x - 170) / 2 = 729 * x - 85 by omega)]
            rcases (show x % 486 = 109 ∨ x % 486 = 352 by omega) with h20 | h20
            · clear h19
              rw [run_cons_eq (step_H (x := 729 * x - 85) (by omega))
                  (show (729 * x - 85) / 2 = (729 * x - 85) / 2 by omega)]
              rcases (show x % 972 = 109 ∨ x % 972 = 595 by omega) with h21 | h21
              · clear h20
                rw [run_cons_eq (step_H (x := (729 * x - 85) / 2) (by omega))
                    (show ((729 * x - 85) / 2) / 2 = (729 * x - 85) / 4 by omega)]
                rcases (show x % 1944 = 109 ∨ x % 1944 = 1081 by omega) with h22 | h22
                · clear h21
                  rw [run_cons_none (step_O_none (x := (729 * x - 85) / 4) (by omega)), if_neg (by omega)]
                · clear h21
                  rw [run_cons_eq (step_O (x := (729 * x - 85) / 4) (by omega))
                      (show (3 * ((729 * x - 85) / 4) + 1) / 2 = (2187 * x - 251) / 8 by omega)]
                  rcases (show x % 3888 = 1081 ∨ x % 3888 = 3025 by omega) with h23 | h23
                  · clear h22
                    rw [run_cons_none (step_H_none (x := (2187 * x - 251) / 8) (by omega)), if_neg (by omega)]
                  · clear h22
                    rw [run_cons_eq (step_H (x := (2187 * x - 251) / 8) (by omega))
                        (show ((2187 * x - 251) / 8) / 2 = (2187 * x - 251) / 16 by omega)]
                    rcases (show x % 7776 = 3025 ∨ x % 7776 = 6913 by omega) with h24 | h24
                    · clear h23
                      rw [run_cons_eq (step_H (x := (2187 * x - 251) / 16) (by omega))
                          (show ((2187 * x - 251) / 16) / 2 = (2187 * x - 251) / 32 by omega)]
                      rcases (show x % 15552 = 3025 ∨ x % 15552 = 10801 by omega) with h25 | h25
                      · clear h24
                        rw [run_cons_none (step_O_none (x := (2187 * x - 251) / 32) (by omega)), if_neg (by omega)]
                      · clear h24
                        rw [run_cons_eq (step_O (x := (2187 * x - 251) / 32) (by omega))
                            (show (3 * ((2187 * x - 251) / 32) + 1) / 2 = (6561 * x - 721) / 64 by omega)]
                        rw [run_cons_eq (o := .D) (x := (6561 * x - 721) / 64) rfl (show 2 * ((6561 * x - 721) / 64) = (6561 * x - 721) / 32 by omega)]
                        rw [run_cons_eq (o := .D) (x := (6561 * x - 721) / 32) rfl (show 2 * ((6561 * x - 721) / 32) = (6561 * x - 721) / 16 by omega)]
                        rw [run_cons_eq (o := .D) (x := (6561 * x - 721) / 16) rfl (show 2 * ((6561 * x - 721) / 16) = (6561 * x - 721) / 8 by omega)]
                        rw [run_cons_eq (step_Ri (j := 6) (x := (6561 * x - 721) / 8) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega))
                            (show (((6561 * x - 721) / 8) - 1) / 3 ^ 6 = (9 * x - 1) / 8 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                        rw [run_cons_eq (step_O (x := (9 * x - 1) / 8) (by omega))
                            (show (3 * ((9 * x - 1) / 8) + 1) / 2 = (27 * x + 5) / 16 by omega)]
                        rw [run_cons_eq (o := .D) (x := (27 * x + 5) / 16) rfl (show 2 * ((27 * x + 5) / 16) = (27 * x + 5) / 8 by omega)]
                        rw [run_cons_eq (o := .D) (x := (27 * x + 5) / 8) rfl (show 2 * ((27 * x + 5) / 8) = (27 * x + 5) / 4 by omega)]
                        rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                            (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                        rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                            (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                        rw [if_pos (by omega)]
                        show some (3 * x) = some (3 * x)
                        rfl
                    · clear h23
                      rw [run_cons_none (step_H_none (x := (2187 * x - 251) / 16) (by omega)), if_neg (by omega)]
              · clear h20
                rw [run_cons_none (step_H_none (x := (729 * x - 85) / 2) (by omega)), if_neg (by omega)]
            · clear h19
              rw [run_cons_none (step_H_none (x := 729 * x - 85) (by omega)), if_neg (by omega)]
          · clear h18
            rw [run_cons_eq (step_R (j := 7) (x := (2048 * x - 239) / 81) (by omega))
                (show 1 + 3 ^ 7 * ((2048 * x - 239) / 81) = 55296 * x - 6452 by rw [show (3 : ℕ) ^ 7 = 2187 by norm_num]; omega)]
            rw [run_cons_eq (step_H (x := 55296 * x - 6452) (by omega))
                (show (55296 * x - 6452) / 2 = 27648 * x - 3226 by omega)]
            rw [run_cons_eq (step_H (x := 27648 * x - 3226) (by omega))
                (show (27648 * x - 3226) / 2 = 13824 * x - 1613 by omega)]
            rw [run_cons_eq (step_O (x := 13824 * x - 1613) (by omega))
                (show (3 * (13824 * x - 1613) + 1) / 2 = 20736 * x - 2419 by omega)]
            rw [run_cons_eq (step_O (x := 20736 * x - 2419) (by omega))
                (show (3 * (20736 * x - 2419) + 1) / 2 = 31104 * x - 3628 by omega)]
            rw [run_cons_eq (step_H (x := 31104 * x - 3628) (by omega))
                (show (31104 * x - 3628) / 2 = 15552 * x - 1814 by omega)]
            rw [run_cons_eq (step_H (x := 15552 * x - 1814) (by omega))
                (show (15552 * x - 1814) / 2 = 7776 * x - 907 by omega)]
            rw [run_cons_eq (step_O (x := 7776 * x - 907) (by omega))
                (show (3 * (7776 * x - 907) + 1) / 2 = 11664 * x - 1360 by omega)]
            rw [run_cons_eq (step_H (x := 11664 * x - 1360) (by omega))
                (show (11664 * x - 1360) / 2 = 5832 * x - 680 by omega)]
            rw [run_cons_eq (step_H (x := 5832 * x - 680) (by omega))
                (show (5832 * x - 680) / 2 = 2916 * x - 340 by omega)]
            rw [run_cons_eq (step_H (x := 2916 * x - 340) (by omega))
                (show (2916 * x - 340) / 2 = 1458 * x - 170 by omega)]
            rw [run_cons_eq (step_H (x := 1458 * x - 170) (by omega))
                (show (1458 * x - 170) / 2 = 729 * x - 85 by omega)]
            rcases (show x % 486 = 190 ∨ x % 486 = 433 by omega) with h26 | h26
            · clear h19
              rw [run_cons_none (step_H_none (x := 729 * x - 85) (by omega)), if_neg (by omega)]
            · clear h19
              rw [run_cons_eq (step_H (x := 729 * x - 85) (by omega))
                  (show (729 * x - 85) / 2 = (729 * x - 85) / 2 by omega)]
              rcases (show x % 972 = 433 ∨ x % 972 = 919 by omega) with h27 | h27
              · clear h26
                rw [run_cons_eq (step_H (x := (729 * x - 85) / 2) (by omega))
                    (show ((729 * x - 85) / 2) / 2 = (729 * x - 85) / 4 by omega)]
                rcases (show x % 1944 = 433 ∨ x % 1944 = 1405 by omega) with h28 | h28
                · clear h27
                  rw [run_cons_eq (step_O (x := (729 * x - 85) / 4) (by omega))
                      (show (3 * ((729 * x - 85) / 4) + 1) / 2 = (2187 * x - 251) / 8 by omega)]
                  rcases (show x % 3888 = 433 ∨ x % 3888 = 2377 by omega) with h29 | h29
                  · clear h28
                    rw [run_cons_eq (step_H (x := (2187 * x - 251) / 8) (by omega))
                        (show ((2187 * x - 251) / 8) / 2 = (2187 * x - 251) / 16 by omega)]
                    rcases (show x % 7776 = 433 ∨ x % 7776 = 4321 by omega) with h30 | h30
                    · clear h29
                      rw [run_cons_eq (step_H (x := (2187 * x - 251) / 16) (by omega))
                          (show ((2187 * x - 251) / 16) / 2 = (2187 * x - 251) / 32 by omega)]
                      rcases (show x % 15552 = 433 ∨ x % 15552 = 8209 by omega) with h31 | h31
                      · clear h30
                        rw [run_cons_eq (step_O (x := (2187 * x - 251) / 32) (by omega))
                            (show (3 * ((2187 * x - 251) / 32) + 1) / 2 = (6561 * x - 721) / 64 by omega)]
                        rw [run_cons_eq (o := .D) (x := (6561 * x - 721) / 64) rfl (show 2 * ((6561 * x - 721) / 64) = (6561 * x - 721) / 32 by omega)]
                        rw [run_cons_eq (o := .D) (x := (6561 * x - 721) / 32) rfl (show 2 * ((6561 * x - 721) / 32) = (6561 * x - 721) / 16 by omega)]
                        rw [run_cons_eq (o := .D) (x := (6561 * x - 721) / 16) rfl (show 2 * ((6561 * x - 721) / 16) = (6561 * x - 721) / 8 by omega)]
                        rw [run_cons_eq (step_Ri (j := 6) (x := (6561 * x - 721) / 8) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega))
                            (show (((6561 * x - 721) / 8) - 1) / 3 ^ 6 = (9 * x - 1) / 8 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
                        rw [run_cons_eq (step_O (x := (9 * x - 1) / 8) (by omega))
                            (show (3 * ((9 * x - 1) / 8) + 1) / 2 = (27 * x + 5) / 16 by omega)]
                        rw [run_cons_eq (o := .D) (x := (27 * x + 5) / 16) rfl (show 2 * ((27 * x + 5) / 16) = (27 * x + 5) / 8 by omega)]
                        rw [run_cons_eq (o := .D) (x := (27 * x + 5) / 8) rfl (show 2 * ((27 * x + 5) / 8) = (27 * x + 5) / 4 by omega)]
                        rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                            (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                        rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                            (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                        rw [if_pos (by omega)]
                        show some (3 * x) = some (3 * x)
                        rfl
                      · clear h30
                        rw [run_cons_none (step_O_none (x := (2187 * x - 251) / 32) (by omega)), if_neg (by omega)]
                    · clear h29
                      rw [run_cons_none (step_H_none (x := (2187 * x - 251) / 16) (by omega)), if_neg (by omega)]
                  · clear h28
                    rw [run_cons_none (step_H_none (x := (2187 * x - 251) / 8) (by omega)), if_neg (by omega)]
                · clear h27
                  rw [run_cons_none (step_O_none (x := (729 * x - 85) / 4) (by omega)), if_neg (by omega)]
              · clear h26
                rw [run_cons_none (step_H_none (x := (729 * x - 85) / 2) (by omega)), if_neg (by omega)]
        · clear h17
          rw [run_cons_none (step_Oi_none (x := (1024 * x - 106) / 27) (by omega)), if_neg (by omega)]
      · clear h16
        rw [run_cons_none (step_Oi_none (x := (256 * x - 22) / 9) (by omega)), if_neg (by omega)]
      · clear h16
        rw [run_cons_none (step_Oi_none (x := (256 * x - 22) / 9) (by omega)), if_neg (by omega)]
    · clear h15
      rw [run_cons_none (step_Oi_none (x := (64 * x - 4) / 3) (by omega)), if_neg (by omega)]
    · clear h15
      rw [run_cons_none (step_Oi_none (x := (64 * x - 4) / 3) (by omega)), if_neg (by omega)]
  · rw [run_cons_none (step_Oi_none (x := 8 * x) (by omega)), if_neg (by omega)]

/-- P2's validity class mod 139968 (18 residues). -/
theorem P2_mod_139968 (x : ℕ) :
    run P2 x = if
    x % 139968 = 433 ∨ x % 139968 = 10801 ∨ x % 139968 = 15985 ∨ x % 139968 = 26353 ∨
      x % 139968 = 31537 ∨ x % 139968 = 41905 ∨ x % 139968 = 47089 ∨ x % 139968 = 57457 ∨
      x % 139968 = 62641 ∨ x % 139968 = 73009 ∨ x % 139968 = 78193 ∨ x % 139968 = 88561 ∨
      x % 139968 = 93745 ∨ x % 139968 = 104113 ∨ x % 139968 = 109297 ∨ x % 139968 = 119665 ∨
      x % 139968 = 124849 ∨ x % 139968 = 135217
    then some (3 * x) else none := by
  rw [run_P2]
  by_cases h : x % 15552 = 433 ∨ x % 15552 = 10801
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

end CollatzConjecture.S6DirectPatchesP1P2
