import Mathlib
import Collatz.Community.Ledger.DyadicLiftTowerCore

/-! # Residues of an orbit minimum mod 1024

Extends `OrbitMinimumResidue.mod_32`: if `m > 1` and `T^i m ≥ m` for `i ≤ 10` (`T = shortcutStep`),
then `m mod 1024` lies in an explicit list of 64 residues.  Each excluded class `r mod 2^j`
comes with its own descent lemma `drop_r_mod_2^j` (`T^s m < m`, exact affine steps); the main
theorem walks the binary residue tree.  Generated from the exact affine trajectories. -/

namespace CollatzConjecture.OrbitMinimumResidue1024


open CollatzConjecture DyadicLiftTowerCore

/-- The residues mod 1024 not excluded within 10 steps. -/
def survivors : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

theorem drop_0_mod_2 (m : ℕ) (h : m % 2 = 0) (hm : 1 < m) :
    shortcutStep^[1] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 0 := ⟨m / 2, by omega⟩
  have a0 : shortcutStep (2 * k + 0) = 1 * k + 0 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0]; omega

theorem drop_1_mod_4 (m : ℕ) (h : m % 4 = 1) (hm : 1 < m) :
    shortcutStep^[2] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
  have a0 : shortcutStep (4 * k + 1) = 6 * k + 2 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6 * k + 2) = 3 * k + 1 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1]; omega

theorem drop_3_mod_16 (m : ℕ) (h : m % 16 = 3) (hm : 1 < m) :
    shortcutStep^[4] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 16 * k + 3 := ⟨m / 16, by omega⟩
  have a0 : shortcutStep (16 * k + 3) = 24 * k + 5 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (24 * k + 5) = 36 * k + 8 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (36 * k + 8) = 18 * k + 4 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (18 * k + 4) = 9 * k + 2 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3]; omega

theorem drop_11_mod_32 (m : ℕ) (h : m % 32 = 11) (hm : 1 < m) :
    shortcutStep^[5] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 32 * k + 11 := ⟨m / 32, by omega⟩
  have a0 : shortcutStep (32 * k + 11) = 48 * k + 17 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (48 * k + 17) = 72 * k + 26 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (72 * k + 26) = 36 * k + 13 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (36 * k + 13) = 54 * k + 20 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (54 * k + 20) = 27 * k + 10 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4]; omega

theorem drop_923_mod_1024 (m : ℕ) (h : m % 1024 = 923) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 923 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 923) = 1536 * k + 1385 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 1385) = 2304 * k + 2078 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 2078) = 1152 * k + 1039 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (1152 * k + 1039) = 1728 * k + 1559 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (1728 * k + 1559) = 2592 * k + 2339 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 2339) = 3888 * k + 3509 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (3888 * k + 3509) = 5832 * k + 5264 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (5832 * k + 5264) = 2916 * k + 2632 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 2632) = 1458 * k + 1316 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 1316) = 729 * k + 658 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_347_mod_1024 (m : ℕ) (h : m % 1024 = 347) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 347 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 347) = 1536 * k + 521 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 521) = 2304 * k + 782 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 782) = 1152 * k + 391 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (1152 * k + 391) = 1728 * k + 587 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (1728 * k + 587) = 2592 * k + 881 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 881) = 3888 * k + 1322 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (3888 * k + 1322) = 1944 * k + 661 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (1944 * k + 661) = 2916 * k + 992 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 992) = 1458 * k + 496 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 496) = 729 * k + 248 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_219_mod_256 (m : ℕ) (h : m % 256 = 219) (hm : 1 < m) :
    shortcutStep^[8] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 256 * k + 219 := ⟨m / 256, by omega⟩
  have a0 : shortcutStep (256 * k + 219) = 384 * k + 329 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (384 * k + 329) = 576 * k + 494 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (576 * k + 494) = 288 * k + 247 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (288 * k + 247) = 432 * k + 371 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (432 * k + 371) = 648 * k + 557 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (648 * k + 557) = 972 * k + 836 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (972 * k + 836) = 486 * k + 418 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (486 * k + 418) = 243 * k + 209 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7]; omega

theorem drop_59_mod_128 (m : ℕ) (h : m % 128 = 59) (hm : 1 < m) :
    shortcutStep^[7] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 128 * k + 59 := ⟨m / 128, by omega⟩
  have a0 : shortcutStep (128 * k + 59) = 192 * k + 89 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (192 * k + 89) = 288 * k + 134 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (288 * k + 134) = 144 * k + 67 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (144 * k + 67) = 216 * k + 101 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (216 * k + 101) = 324 * k + 152 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (324 * k + 152) = 162 * k + 76 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (162 * k + 76) = 81 * k + 38 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6]; omega

theorem drop_123_mod_256 (m : ℕ) (h : m % 256 = 123) (hm : 1 < m) :
    shortcutStep^[8] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 256 * k + 123 := ⟨m / 256, by omega⟩
  have a0 : shortcutStep (256 * k + 123) = 384 * k + 185 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (384 * k + 185) = 576 * k + 278 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (576 * k + 278) = 288 * k + 139 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (288 * k + 139) = 432 * k + 209 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (432 * k + 209) = 648 * k + 314 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (648 * k + 314) = 324 * k + 157 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (324 * k + 157) = 486 * k + 236 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (486 * k + 236) = 243 * k + 118 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7]; omega

theorem drop_507_mod_1024 (m : ℕ) (h : m % 1024 = 507) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 507 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 507) = 1536 * k + 761 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 761) = 2304 * k + 1142 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 1142) = 1152 * k + 571 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (1152 * k + 571) = 1728 * k + 857 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (1728 * k + 857) = 2592 * k + 1286 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 1286) = 1296 * k + 643 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (1296 * k + 643) = 1944 * k + 965 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (1944 * k + 965) = 2916 * k + 1448 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 1448) = 1458 * k + 724 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 724) = 729 * k + 362 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_7_mod_128 (m : ℕ) (h : m % 128 = 7) (hm : 1 < m) :
    shortcutStep^[7] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 128 * k + 7 := ⟨m / 128, by omega⟩
  have a0 : shortcutStep (128 * k + 7) = 192 * k + 11 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (192 * k + 11) = 288 * k + 17 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (288 * k + 17) = 432 * k + 26 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (432 * k + 26) = 216 * k + 13 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (216 * k + 13) = 324 * k + 20 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (324 * k + 20) = 162 * k + 10 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (162 * k + 10) = 81 * k + 5 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6]; omega

theorem drop_583_mod_1024 (m : ℕ) (h : m % 1024 = 583) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 583 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 583) = 1536 * k + 875 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 875) = 2304 * k + 1313 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 1313) = 3456 * k + 1970 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 1970) = 1728 * k + 985 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (1728 * k + 985) = 2592 * k + 1478 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 1478) = 1296 * k + 739 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (1296 * k + 739) = 1944 * k + 1109 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (1944 * k + 1109) = 2916 * k + 1664 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 1664) = 1458 * k + 832 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 832) = 729 * k + 416 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_199_mod_256 (m : ℕ) (h : m % 256 = 199) (hm : 1 < m) :
    shortcutStep^[8] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 256 * k + 199 := ⟨m / 256, by omega⟩
  have a0 : shortcutStep (256 * k + 199) = 384 * k + 299 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (384 * k + 299) = 576 * k + 449 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (576 * k + 449) = 864 * k + 674 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (864 * k + 674) = 432 * k + 337 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (432 * k + 337) = 648 * k + 506 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (648 * k + 506) = 324 * k + 253 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (324 * k + 253) = 486 * k + 380 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (486 * k + 380) = 243 * k + 190 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7]; omega

theorem drop_39_mod_256 (m : ℕ) (h : m % 256 = 39) (hm : 1 < m) :
    shortcutStep^[8] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 256 * k + 39 := ⟨m / 256, by omega⟩
  have a0 : shortcutStep (256 * k + 39) = 384 * k + 59 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (384 * k + 59) = 576 * k + 89 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (576 * k + 89) = 864 * k + 134 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (864 * k + 134) = 432 * k + 67 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (432 * k + 67) = 648 * k + 101 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (648 * k + 101) = 972 * k + 152 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (972 * k + 152) = 486 * k + 76 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (486 * k + 76) = 243 * k + 38 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7]; omega

theorem drop_423_mod_1024 (m : ℕ) (h : m % 1024 = 423) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 423 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 423) = 1536 * k + 635 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 635) = 2304 * k + 953 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 953) = 3456 * k + 1430 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 1430) = 1728 * k + 715 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (1728 * k + 715) = 2592 * k + 1073 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 1073) = 3888 * k + 1610 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (3888 * k + 1610) = 1944 * k + 805 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (1944 * k + 805) = 2916 * k + 1208 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 1208) = 1458 * k + 604 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 604) = 729 * k + 302 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_999_mod_1024 (m : ℕ) (h : m % 1024 = 999) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 999 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 999) = 1536 * k + 1499 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 1499) = 2304 * k + 2249 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 2249) = 3456 * k + 3374 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 3374) = 1728 * k + 1687 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (1728 * k + 1687) = 2592 * k + 2531 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 2531) = 3888 * k + 3797 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (3888 * k + 3797) = 5832 * k + 5696 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (5832 * k + 5696) = 2916 * k + 2848 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 2848) = 1458 * k + 1424 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 1424) = 729 * k + 712 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_23_mod_32 (m : ℕ) (h : m % 32 = 23) (hm : 1 < m) :
    shortcutStep^[5] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 32 * k + 23 := ⟨m / 32, by omega⟩
  have a0 : shortcutStep (32 * k + 23) = 48 * k + 35 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (48 * k + 35) = 72 * k + 53 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (72 * k + 53) = 108 * k + 80 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (108 * k + 80) = 54 * k + 40 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (54 * k + 40) = 27 * k + 20 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4]; omega

theorem drop_15_mod_128 (m : ℕ) (h : m % 128 = 15) (hm : 1 < m) :
    shortcutStep^[7] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 128 * k + 15 := ⟨m / 128, by omega⟩
  have a0 : shortcutStep (128 * k + 15) = 192 * k + 23 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (192 * k + 23) = 288 * k + 35 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (288 * k + 35) = 432 * k + 53 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (432 * k + 53) = 648 * k + 80 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (648 * k + 80) = 324 * k + 40 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (324 * k + 40) = 162 * k + 20 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (162 * k + 20) = 81 * k + 10 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6]; omega

theorem drop_79_mod_256 (m : ℕ) (h : m % 256 = 79) (hm : 1 < m) :
    shortcutStep^[8] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 256 * k + 79 := ⟨m / 256, by omega⟩
  have a0 : shortcutStep (256 * k + 79) = 384 * k + 119 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (384 * k + 119) = 576 * k + 179 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (576 * k + 179) = 864 * k + 269 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (864 * k + 269) = 1296 * k + 404 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (1296 * k + 404) = 648 * k + 202 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (648 * k + 202) = 324 * k + 101 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (324 * k + 101) = 486 * k + 152 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (486 * k + 152) = 243 * k + 76 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7]; omega

theorem drop_975_mod_1024 (m : ℕ) (h : m % 1024 = 975) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 975 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 975) = 1536 * k + 1463 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 1463) = 2304 * k + 2195 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 2195) = 3456 * k + 3293 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 3293) = 5184 * k + 4940 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (5184 * k + 4940) = 2592 * k + 2470 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 2470) = 1296 * k + 1235 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (1296 * k + 1235) = 1944 * k + 1853 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (1944 * k + 1853) = 2916 * k + 2780 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 2780) = 1458 * k + 1390 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 1390) = 729 * k + 695 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_815_mod_1024 (m : ℕ) (h : m % 1024 = 815) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 815 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 815) = 1536 * k + 1223 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 1223) = 2304 * k + 1835 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 1835) = 3456 * k + 2753 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 2753) = 5184 * k + 4130 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (5184 * k + 4130) = 2592 * k + 2065 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 2065) = 3888 * k + 3098 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (3888 * k + 3098) = 1944 * k + 1549 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (1944 * k + 1549) = 2916 * k + 2324 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 2324) = 1458 * k + 1162 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 1162) = 729 * k + 581 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_175_mod_256 (m : ℕ) (h : m % 256 = 175) (hm : 1 < m) :
    shortcutStep^[8] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 256 * k + 175 := ⟨m / 256, by omega⟩
  have a0 : shortcutStep (256 * k + 175) = 384 * k + 263 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (384 * k + 263) = 576 * k + 395 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (576 * k + 395) = 864 * k + 593 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (864 * k + 593) = 1296 * k + 890 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (1296 * k + 890) = 648 * k + 445 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (648 * k + 445) = 972 * k + 668 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (972 * k + 668) = 486 * k + 334 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (486 * k + 334) = 243 * k + 167 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7]; omega

theorem drop_367_mod_1024 (m : ℕ) (h : m % 1024 = 367) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 367 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 367) = 1536 * k + 551 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 551) = 2304 * k + 827 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 827) = 3456 * k + 1241 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 1241) = 5184 * k + 1862 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (5184 * k + 1862) = 2592 * k + 931 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (2592 * k + 931) = 3888 * k + 1397 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (3888 * k + 1397) = 5832 * k + 2096 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (5832 * k + 2096) = 2916 * k + 1048 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 1048) = 1458 * k + 524 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 524) = 729 * k + 262 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_287_mod_1024 (m : ℕ) (h : m % 1024 = 287) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 287 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 287) = 1536 * k + 431 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 431) = 2304 * k + 647 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 647) = 3456 * k + 971 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 971) = 5184 * k + 1457 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (5184 * k + 1457) = 7776 * k + 2186 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (7776 * k + 2186) = 3888 * k + 1093 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (3888 * k + 1093) = 5832 * k + 1640 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (5832 * k + 1640) = 2916 * k + 820 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 820) = 1458 * k + 410 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 410) = 729 * k + 205 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_95_mod_256 (m : ℕ) (h : m % 256 = 95) (hm : 1 < m) :
    shortcutStep^[8] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 256 * k + 95 := ⟨m / 256, by omega⟩
  have a0 : shortcutStep (256 * k + 95) = 384 * k + 143 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (384 * k + 143) = 576 * k + 215 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (576 * k + 215) = 864 * k + 323 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (864 * k + 323) = 1296 * k + 485 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (1296 * k + 485) = 1944 * k + 728 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (1944 * k + 728) = 972 * k + 364 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (972 * k + 364) = 486 * k + 182 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (486 * k + 182) = 243 * k + 91 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7]; omega

theorem drop_735_mod_1024 (m : ℕ) (h : m % 1024 = 735) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 735 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 735) = 1536 * k + 1103 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 1103) = 2304 * k + 1655 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 1655) = 3456 * k + 2483 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 2483) = 5184 * k + 3725 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (5184 * k + 3725) = 7776 * k + 5588 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (7776 * k + 5588) = 3888 * k + 2794 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (3888 * k + 2794) = 1944 * k + 1397 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (1944 * k + 1397) = 2916 * k + 2096 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 2096) = 1458 * k + 1048 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 1048) = 729 * k + 524 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem drop_575_mod_1024 (m : ℕ) (h : m % 1024 = 575) (hm : 1 < m) :
    shortcutStep^[10] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1024 * k + 575 := ⟨m / 1024, by omega⟩
  have a0 : shortcutStep (1024 * k + 575) = 1536 * k + 863 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (1536 * k + 863) = 2304 * k + 1295 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (2304 * k + 1295) = 3456 * k + 1943 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (3456 * k + 1943) = 5184 * k + 2915 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (5184 * k + 2915) = 7776 * k + 4373 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (7776 * k + 4373) = 11664 * k + 6560 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (11664 * k + 6560) = 5832 * k + 3280 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (5832 * k + 3280) = 2916 * k + 1640 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (2916 * k + 1640) = 1458 * k + 820 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (1458 * k + 820) = 729 * k + 410 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem sub_27_mod_32 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 10, m ≤ shortcutStep^[i] m)
    (h : m % 32 = 27) : m % 1024 ∈ survivors := by
  rcases (show m % 64 = 27 ∨ m % 64 = 59 by omega) with h | h
  · rcases (show m % 128 = 27 ∨ m % 128 = 91 by omega) with h | h
    · rcases (show m % 256 = 27 ∨ m % 256 = 155 by omega) with h | h
      · rcases (show m % 512 = 27 ∨ m % 512 = 283 by omega) with h | h
        · rcases (show m % 1024 = 27 ∨ m % 1024 = 539 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 283 ∨ m % 1024 = 795 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
      · rcases (show m % 512 = 155 ∨ m % 512 = 411 by omega) with h | h
        · rcases (show m % 1024 = 155 ∨ m % 1024 = 667 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 411 ∨ m % 1024 = 923 by omega) with h | h
          · rw [h]; simp [survivors]
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_923_mod_1024 m h hm))
    · rcases (show m % 256 = 91 ∨ m % 256 = 219 by omega) with h | h
      · rcases (show m % 512 = 91 ∨ m % 512 = 347 by omega) with h | h
        · rcases (show m % 1024 = 91 ∨ m % 1024 = 603 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 347 ∨ m % 1024 = 859 by omega) with h | h
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_347_mod_1024 m h hm))
          · rw [h]; simp [survivors]
      · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (drop_219_mod_256 m h hm))
  · rcases (show m % 128 = 59 ∨ m % 128 = 123 by omega) with h | h
    · exact absurd (hmin 7 (by norm_num)) (not_le.mpr (drop_59_mod_128 m h hm))
    · rcases (show m % 256 = 123 ∨ m % 256 = 251 by omega) with h | h
      · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (drop_123_mod_256 m h hm))
      · rcases (show m % 512 = 251 ∨ m % 512 = 507 by omega) with h | h
        · rcases (show m % 1024 = 251 ∨ m % 1024 = 763 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 507 ∨ m % 1024 = 1019 by omega) with h | h
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_507_mod_1024 m h hm))
          · rw [h]; simp [survivors]

theorem sub_7_mod_32 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 10, m ≤ shortcutStep^[i] m)
    (h : m % 32 = 7) : m % 1024 ∈ survivors := by
  rcases (show m % 64 = 7 ∨ m % 64 = 39 by omega) with h | h
  · rcases (show m % 128 = 7 ∨ m % 128 = 71 by omega) with h | h
    · exact absurd (hmin 7 (by norm_num)) (not_le.mpr (drop_7_mod_128 m h hm))
    · rcases (show m % 256 = 71 ∨ m % 256 = 199 by omega) with h | h
      · rcases (show m % 512 = 71 ∨ m % 512 = 327 by omega) with h | h
        · rcases (show m % 1024 = 71 ∨ m % 1024 = 583 by omega) with h | h
          · rw [h]; simp [survivors]
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_583_mod_1024 m h hm))
        · rcases (show m % 1024 = 327 ∨ m % 1024 = 839 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
      · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (drop_199_mod_256 m h hm))
  · rcases (show m % 128 = 39 ∨ m % 128 = 103 by omega) with h | h
    · rcases (show m % 256 = 39 ∨ m % 256 = 167 by omega) with h | h
      · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (drop_39_mod_256 m h hm))
      · rcases (show m % 512 = 167 ∨ m % 512 = 423 by omega) with h | h
        · rcases (show m % 1024 = 167 ∨ m % 1024 = 679 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 423 ∨ m % 1024 = 935 by omega) with h | h
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_423_mod_1024 m h hm))
          · rw [h]; simp [survivors]
    · rcases (show m % 256 = 103 ∨ m % 256 = 231 by omega) with h | h
      · rcases (show m % 512 = 103 ∨ m % 512 = 359 by omega) with h | h
        · rcases (show m % 1024 = 103 ∨ m % 1024 = 615 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 359 ∨ m % 1024 = 871 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
      · rcases (show m % 512 = 231 ∨ m % 512 = 487 by omega) with h | h
        · rcases (show m % 1024 = 231 ∨ m % 1024 = 743 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 487 ∨ m % 1024 = 999 by omega) with h | h
          · rw [h]; simp [survivors]
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_999_mod_1024 m h hm))

theorem sub_15_mod_32 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 10, m ≤ shortcutStep^[i] m)
    (h : m % 32 = 15) : m % 1024 ∈ survivors := by
  rcases (show m % 64 = 15 ∨ m % 64 = 47 by omega) with h | h
  · rcases (show m % 128 = 15 ∨ m % 128 = 79 by omega) with h | h
    · exact absurd (hmin 7 (by norm_num)) (not_le.mpr (drop_15_mod_128 m h hm))
    · rcases (show m % 256 = 79 ∨ m % 256 = 207 by omega) with h | h
      · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (drop_79_mod_256 m h hm))
      · rcases (show m % 512 = 207 ∨ m % 512 = 463 by omega) with h | h
        · rcases (show m % 1024 = 207 ∨ m % 1024 = 719 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 463 ∨ m % 1024 = 975 by omega) with h | h
          · rw [h]; simp [survivors]
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_975_mod_1024 m h hm))
  · rcases (show m % 128 = 47 ∨ m % 128 = 111 by omega) with h | h
    · rcases (show m % 256 = 47 ∨ m % 256 = 175 by omega) with h | h
      · rcases (show m % 512 = 47 ∨ m % 512 = 303 by omega) with h | h
        · rcases (show m % 1024 = 47 ∨ m % 1024 = 559 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 303 ∨ m % 1024 = 815 by omega) with h | h
          · rw [h]; simp [survivors]
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_815_mod_1024 m h hm))
      · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (drop_175_mod_256 m h hm))
    · rcases (show m % 256 = 111 ∨ m % 256 = 239 by omega) with h | h
      · rcases (show m % 512 = 111 ∨ m % 512 = 367 by omega) with h | h
        · rcases (show m % 1024 = 111 ∨ m % 1024 = 623 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 367 ∨ m % 1024 = 879 by omega) with h | h
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_367_mod_1024 m h hm))
          · rw [h]; simp [survivors]
      · rcases (show m % 512 = 239 ∨ m % 512 = 495 by omega) with h | h
        · rcases (show m % 1024 = 239 ∨ m % 1024 = 751 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 495 ∨ m % 1024 = 1007 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]

theorem sub_31_mod_32 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 10, m ≤ shortcutStep^[i] m)
    (h : m % 32 = 31) : m % 1024 ∈ survivors := by
  rcases (show m % 64 = 31 ∨ m % 64 = 63 by omega) with h | h
  · rcases (show m % 128 = 31 ∨ m % 128 = 95 by omega) with h | h
    · rcases (show m % 256 = 31 ∨ m % 256 = 159 by omega) with h | h
      · rcases (show m % 512 = 31 ∨ m % 512 = 287 by omega) with h | h
        · rcases (show m % 1024 = 31 ∨ m % 1024 = 543 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 287 ∨ m % 1024 = 799 by omega) with h | h
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_287_mod_1024 m h hm))
          · rw [h]; simp [survivors]
      · rcases (show m % 512 = 159 ∨ m % 512 = 415 by omega) with h | h
        · rcases (show m % 1024 = 159 ∨ m % 1024 = 671 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 415 ∨ m % 1024 = 927 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
    · rcases (show m % 256 = 95 ∨ m % 256 = 223 by omega) with h | h
      · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (drop_95_mod_256 m h hm))
      · rcases (show m % 512 = 223 ∨ m % 512 = 479 by omega) with h | h
        · rcases (show m % 1024 = 223 ∨ m % 1024 = 735 by omega) with h | h
          · rw [h]; simp [survivors]
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_735_mod_1024 m h hm))
        · rcases (show m % 1024 = 479 ∨ m % 1024 = 991 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
  · rcases (show m % 128 = 63 ∨ m % 128 = 127 by omega) with h | h
    · rcases (show m % 256 = 63 ∨ m % 256 = 191 by omega) with h | h
      · rcases (show m % 512 = 63 ∨ m % 512 = 319 by omega) with h | h
        · rcases (show m % 1024 = 63 ∨ m % 1024 = 575 by omega) with h | h
          · rw [h]; simp [survivors]
          · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (drop_575_mod_1024 m h hm))
        · rcases (show m % 1024 = 319 ∨ m % 1024 = 831 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
      · rcases (show m % 512 = 191 ∨ m % 512 = 447 by omega) with h | h
        · rcases (show m % 1024 = 191 ∨ m % 1024 = 703 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 447 ∨ m % 1024 = 959 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
    · rcases (show m % 256 = 127 ∨ m % 256 = 255 by omega) with h | h
      · rcases (show m % 512 = 127 ∨ m % 512 = 383 by omega) with h | h
        · rcases (show m % 1024 = 127 ∨ m % 1024 = 639 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 383 ∨ m % 1024 = 895 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
      · rcases (show m % 512 = 255 ∨ m % 512 = 511 by omega) with h | h
        · rcases (show m % 1024 = 255 ∨ m % 1024 = 767 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]
        · rcases (show m % 1024 = 511 ∨ m % 1024 = 1023 by omega) with h | h
          · rw [h]; simp [survivors]
          · rw [h]; simp [survivors]

/-- **Minimum residues mod 1024.** If `m > 1` and `T^i m ≥ m` for every `i ≤ 10`, then `m mod 1024`
is one of the 64 listed residues. -/
theorem mod_1024 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 10, m ≤ shortcutStep^[i] m) :
    m % 1024 ∈ survivors := by
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h
  · exact absurd (hmin 1 (by norm_num)) (not_le.mpr (drop_0_mod_2 m h hm))
  · rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h | h
    · exact absurd (hmin 2 (by norm_num)) (not_le.mpr (drop_1_mod_4 m h hm))
    · rcases (show m % 8 = 3 ∨ m % 8 = 7 by omega) with h | h
      · rcases (show m % 16 = 3 ∨ m % 16 = 11 by omega) with h | h
        · exact absurd (hmin 4 (by norm_num)) (not_le.mpr (drop_3_mod_16 m h hm))
        · rcases (show m % 32 = 11 ∨ m % 32 = 27 by omega) with h | h
          · exact absurd (hmin 5 (by norm_num)) (not_le.mpr (drop_11_mod_32 m h hm))
          · exact sub_27_mod_32 m hm hmin h
      · rcases (show m % 16 = 7 ∨ m % 16 = 15 by omega) with h | h
        · rcases (show m % 32 = 7 ∨ m % 32 = 23 by omega) with h | h
          · exact sub_7_mod_32 m hm hmin h
          · exact absurd (hmin 5 (by norm_num)) (not_le.mpr (drop_23_mod_32 m h hm))
        · rcases (show m % 32 = 15 ∨ m % 32 = 31 by omega) with h | h
          · exact sub_15_mod_32 m hm hmin h
          · exact sub_31_mod_32 m hm hmin h

end CollatzConjecture.OrbitMinimumResidue1024
