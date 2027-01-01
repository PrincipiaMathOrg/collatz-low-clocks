import Collatz.Community.Ledger.S6DirectPathsAD

/-!
# Direct s=6 patch path (n-98fc424b20)

The path `D R6 D Oi D Oi D Oi D Oi D D D Oi Oi D D Ri6 O O H H H O H H O O O O O H H H H Oi`
(ops and `run` from `S6DirectPathsAD`) composes `x ↦ 3x` and is valid exactly for
`x ≡ 739 mod 1458`, i.e. for `x mod 4374 ∈ {739, 2197, 3655}` (`patch_mod_4374`).
-/

namespace CollatzConjecture.S6PatchPath4374

open S6DirectPathsAD

/-- The patch path. -/
def patch : List Op :=
  [.D, (.R 6), .D, .Oi, .D, .Oi, .D, .Oi, .D, .Oi, .D, .D, .D, .Oi, .Oi, .D, .D, (.Ri 6), .O,
    .O, .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .O, .H, .H, .H, .H, .Oi]

set_option maxHeartbeats 0 in
/-- `patch` is valid exactly for `x % 1458 = 739`, and then composes to `x ↦ 3x`. -/
theorem run_patch (x : ℕ) :
    run patch x = if x % 1458 = 739 then some (3 * x) else none := by
  unfold patch
  rw [run_cons_eq (o := .D) (x := x) rfl (show 2 * (x) = 2 * x by omega)]
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h1 | h1 | h1
  · rw [run_cons_none (step_R_none (j := 6) (x := 2 * x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_R (j := 6) (x := 2 * x) (by omega))
        (show 1 + 3 ^ 6 * (2 * x) = 1458 * x + 1 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
    rw [run_cons_eq (o := .D) (x := 1458 * x + 1) rfl (show 2 * (1458 * x + 1) = 2916 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 2916 * x + 2) (by omega))
        (show (2 * (2916 * x + 2) - 1) / 3 = 1944 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 1944 * x + 1) rfl (show 2 * (1944 * x + 1) = 3888 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 3888 * x + 2) (by omega))
        (show (2 * (3888 * x + 2) - 1) / 3 = 2592 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 2592 * x + 1) rfl (show 2 * (2592 * x + 1) = 5184 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 5184 * x + 2) (by omega))
        (show (2 * (5184 * x + 2) - 1) / 3 = 3456 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 3456 * x + 1) rfl (show 2 * (3456 * x + 1) = 6912 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 6912 * x + 2) (by omega))
        (show (2 * (6912 * x + 2) - 1) / 3 = 4608 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 4608 * x + 1) rfl (show 2 * (4608 * x + 1) = 9216 * x + 2 by omega)]
    rw [run_cons_eq (o := .D) (x := 9216 * x + 2) rfl (show 2 * (9216 * x + 2) = 18432 * x + 4 by omega)]
    rw [run_cons_eq (o := .D) (x := 18432 * x + 4) rfl (show 2 * (18432 * x + 4) = 36864 * x + 8 by omega)]
    rw [run_cons_eq (step_Oi (x := 36864 * x + 8) (by omega))
        (show (2 * (36864 * x + 8) - 1) / 3 = 24576 * x + 5 by omega)]
    rw [run_cons_eq (step_Oi (x := 24576 * x + 5) (by omega))
        (show (2 * (24576 * x + 5) - 1) / 3 = 16384 * x + 3 by omega)]
    rw [run_cons_eq (o := .D) (x := 16384 * x + 3) rfl (show 2 * (16384 * x + 3) = 32768 * x + 6 by omega)]
    rw [run_cons_eq (o := .D) (x := 32768 * x + 6) rfl (show 2 * (32768 * x + 6) = 65536 * x + 12 by omega)]
    rcases (show x % 9 = 1 ∨ x % 9 = 4 ∨ x % 9 = 7 by omega) with h2 | h2 | h2
    · clear h1
      rcases (show x % 27 = 1 ∨ x % 27 = 10 ∨ x % 27 = 19 by omega) with h3 | h3 | h3
      · clear h2
        rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
      · clear h2
        rcases (show x % 81 = 10 ∨ x % 81 = 37 ∨ x % 81 = 64 by omega) with h4 | h4 | h4
        · clear h3
          rcases (show x % 243 = 10 ∨ x % 243 = 91 ∨ x % 243 = 172 by omega) with h5 | h5 | h5
          · clear h4
            rcases (show x % 729 = 10 ∨ x % 729 = 253 ∨ x % 729 = 496 by omega) with h6 | h6 | h6
            · clear h5
              rw [run_cons_eq (step_Ri (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega))
                  (show ((65536 * x + 12) - 1) / 3 ^ 6 = (65536 * x + 11) / 729 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
              rw [run_cons_eq (step_O (x := (65536 * x + 11) / 729) (by omega))
                  (show (3 * ((65536 * x + 11) / 729) + 1) / 2 = (32768 * x + 127) / 243 by omega)]
              rw [run_cons_eq (step_O (x := (32768 * x + 127) / 243) (by omega))
                  (show (3 * ((32768 * x + 127) / 243) + 1) / 2 = (16384 * x + 104) / 81 by omega)]
              rw [run_cons_eq (step_H (x := (16384 * x + 104) / 81) (by omega))
                  (show ((16384 * x + 104) / 81) / 2 = (8192 * x + 52) / 81 by omega)]
              rw [run_cons_eq (step_H (x := (8192 * x + 52) / 81) (by omega))
                  (show ((8192 * x + 52) / 81) / 2 = (4096 * x + 26) / 81 by omega)]
              rw [run_cons_eq (step_H (x := (4096 * x + 26) / 81) (by omega))
                  (show ((4096 * x + 26) / 81) / 2 = (2048 * x + 13) / 81 by omega)]
              rw [run_cons_eq (step_O (x := (2048 * x + 13) / 81) (by omega))
                  (show (3 * ((2048 * x + 13) / 81) + 1) / 2 = (1024 * x + 20) / 27 by omega)]
              rw [run_cons_eq (step_H (x := (1024 * x + 20) / 27) (by omega))
                  (show ((1024 * x + 20) / 27) / 2 = (512 * x + 10) / 27 by omega)]
              rw [run_cons_eq (step_H (x := (512 * x + 10) / 27) (by omega))
                  (show ((512 * x + 10) / 27) / 2 = (256 * x + 5) / 27 by omega)]
              rw [run_cons_eq (step_O (x := (256 * x + 5) / 27) (by omega))
                  (show (3 * ((256 * x + 5) / 27) + 1) / 2 = (128 * x + 7) / 9 by omega)]
              rw [run_cons_eq (step_O (x := (128 * x + 7) / 9) (by omega))
                  (show (3 * ((128 * x + 7) / 9) + 1) / 2 = (64 * x + 5) / 3 by omega)]
              rw [run_cons_eq (step_O (x := (64 * x + 5) / 3) (by omega))
                  (show (3 * ((64 * x + 5) / 3) + 1) / 2 = 32 * x + 3 by omega)]
              rw [run_cons_eq (step_O (x := 32 * x + 3) (by omega))
                  (show (3 * (32 * x + 3) + 1) / 2 = 48 * x + 5 by omega)]
              rw [run_cons_eq (step_O (x := 48 * x + 5) (by omega))
                  (show (3 * (48 * x + 5) + 1) / 2 = 72 * x + 8 by omega)]
              rw [run_cons_eq (step_H (x := 72 * x + 8) (by omega))
                  (show (72 * x + 8) / 2 = 36 * x + 4 by omega)]
              rw [run_cons_eq (step_H (x := 36 * x + 4) (by omega))
                  (show (36 * x + 4) / 2 = 18 * x + 2 by omega)]
              rw [run_cons_eq (step_H (x := 18 * x + 2) (by omega))
                  (show (18 * x + 2) / 2 = 9 * x + 1 by omega)]
              rcases (show x % 1458 = 10 ∨ x % 1458 = 739 by omega) with h7 | h7
              · clear h6
                rw [run_cons_none (step_H_none (x := 9 * x + 1) (by omega)), if_neg (by omega)]
              · clear h6
                rw [run_cons_eq (step_H (x := 9 * x + 1) (by omega))
                    (show (9 * x + 1) / 2 = (9 * x + 1) / 2 by omega)]
                rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                    (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                rw [if_pos (by omega)]
                show some (3 * x) = some (3 * x)
                rfl
            · clear h5
              rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
            · clear h5
              rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
      · clear h2
        rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_R (j := 6) (x := 2 * x) (by omega))
        (show 1 + 3 ^ 6 * (2 * x) = 1458 * x + 1 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
    rw [run_cons_eq (o := .D) (x := 1458 * x + 1) rfl (show 2 * (1458 * x + 1) = 2916 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 2916 * x + 2) (by omega))
        (show (2 * (2916 * x + 2) - 1) / 3 = 1944 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 1944 * x + 1) rfl (show 2 * (1944 * x + 1) = 3888 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 3888 * x + 2) (by omega))
        (show (2 * (3888 * x + 2) - 1) / 3 = 2592 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 2592 * x + 1) rfl (show 2 * (2592 * x + 1) = 5184 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 5184 * x + 2) (by omega))
        (show (2 * (5184 * x + 2) - 1) / 3 = 3456 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 3456 * x + 1) rfl (show 2 * (3456 * x + 1) = 6912 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 6912 * x + 2) (by omega))
        (show (2 * (6912 * x + 2) - 1) / 3 = 4608 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 4608 * x + 1) rfl (show 2 * (4608 * x + 1) = 9216 * x + 2 by omega)]
    rw [run_cons_eq (o := .D) (x := 9216 * x + 2) rfl (show 2 * (9216 * x + 2) = 18432 * x + 4 by omega)]
    rw [run_cons_eq (o := .D) (x := 18432 * x + 4) rfl (show 2 * (18432 * x + 4) = 36864 * x + 8 by omega)]
    rw [run_cons_eq (step_Oi (x := 36864 * x + 8) (by omega))
        (show (2 * (36864 * x + 8) - 1) / 3 = 24576 * x + 5 by omega)]
    rw [run_cons_eq (step_Oi (x := 24576 * x + 5) (by omega))
        (show (2 * (24576 * x + 5) - 1) / 3 = 16384 * x + 3 by omega)]
    rw [run_cons_eq (o := .D) (x := 16384 * x + 3) rfl (show 2 * (16384 * x + 3) = 32768 * x + 6 by omega)]
    rw [run_cons_eq (o := .D) (x := 32768 * x + 6) rfl (show 2 * (32768 * x + 6) = 65536 * x + 12 by omega)]
    rw [run_cons_none (step_Ri_none (j := 6) (x := 65536 * x + 12) (by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)), if_neg (by omega)]

/-- The validity class mod 4374: `x ≡ 739 mod 1458` iff `x mod 4374 ∈ {739, 2197, 3655}`. -/
theorem patch_mod_4374 (x : ℕ) :
    run patch x = if x % 4374 = 739 ∨ x % 4374 = 2197 ∨ x % 4374 = 3655 then some (3 * x)
      else none := by
  rw [run_patch]
  by_cases h : x % 1458 = 739
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

end CollatzConjecture.S6PatchPath4374
