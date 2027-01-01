import Mathlib
import Collatz.Community.Ledger.DyadicLiftTowerCore
import Collatz.Community.Ledger.OrbitMinimumResidue1024

/-! # Residues of an orbit minimum mod 4096

Extends `OrbitMinimumResidue1024.mod_1024`: if `m > 1` and `T^i m ≥ m` for `i ≤ 12` (`T = shortcutStep`),
then `m mod 4096` lies in an explicit list of 226 residues.  Each excluded class `r mod 2^j`
comes with a descent lemma `drop_r_mod_2^j` (`T^s m < m`, exact affine steps); the main
theorem walks the binary residue tree.  Generated from the exact affine trajectories. -/

namespace CollatzConjecture.OrbitMinimumResidue4096


open CollatzConjecture DyadicLiftTowerCore

/-- The residues mod 4096 not excluded within 12 steps. -/
def survivors : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 239, 251, 255, 283, 303, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 539, 543, 559, 603, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1071, 1095, 1115, 1127, 1135, 1151, 1179, 1183, 1191, 1215, 1247, 1255, 1263, 1275, 1279, 1307, 1327, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1563, 1567, 1583, 1627, 1639, 1663, 1691, 1695, 1727, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 1983, 2015, 2043, 2047, 2075, 2079, 2095, 2111, 2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2271, 2279, 2287, 2299, 2303, 2331, 2367, 2375, 2407, 2431, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2607, 2651, 2663, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3039, 3055, 3067, 3071, 3099, 3103, 3135, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3455, 3483, 3487, 3519, 3535, 3551, 3567, 3583, 3611, 3615, 3631, 3687, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3835, 3839, 3867, 3871, 3903, 3931, 3943, 3951, 3967, 3999, 4007, 4031, 4079, 4091, 4095]

theorem drop_2587_mod_4096 (m : ℕ) (h : m % 4096 = 2587) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 2587 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 2587) = 6144 * k + 3881 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 3881) = 9216 * k + 5822 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 5822) = 4608 * k + 2911 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (4608 * k + 2911) = 6912 * k + 4367 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 4367) = 10368 * k + 6551 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 6551) = 15552 * k + 9827 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 9827) = 23328 * k + 14741 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 14741) = 34992 * k + 22112 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (34992 * k + 22112) = 17496 * k + 11056 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 11056) = 8748 * k + 5528 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 5528) = 4374 * k + 2764 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 2764) = 2187 * k + 1382 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_2203_mod_4096 (m : ℕ) (h : m % 4096 = 2203) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 2203 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 2203) = 6144 * k + 3305 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 3305) = 9216 * k + 4958 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 4958) = 4608 * k + 2479 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (4608 * k + 2479) = 6912 * k + 3719 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 3719) = 10368 * k + 5579 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 5579) = 15552 * k + 8369 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 8369) = 23328 * k + 12554 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 12554) = 11664 * k + 6277 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 6277) = 17496 * k + 9416 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 9416) = 8748 * k + 4708 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 4708) = 4374 * k + 2354 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 2354) = 2187 * k + 1177 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1435_mod_4096 (m : ℕ) (h : m % 4096 = 1435) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1435 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1435) = 6144 * k + 2153 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 2153) = 9216 * k + 3230 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 3230) = 4608 * k + 1615 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (4608 * k + 1615) = 6912 * k + 2423 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 2423) = 10368 * k + 3635 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 3635) = 15552 * k + 5453 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 5453) = 23328 * k + 8180 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 8180) = 11664 * k + 4090 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 4090) = 5832 * k + 2045 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 2045) = 8748 * k + 3068 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 3068) = 4374 * k + 1534 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1534) = 2187 * k + 767 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_3675_mod_4096 (m : ℕ) (h : m % 4096 = 3675) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 3675 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 3675) = 6144 * k + 5513 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 5513) = 9216 * k + 8270 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 8270) = 4608 * k + 4135 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (4608 * k + 4135) = 6912 * k + 6203 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 6203) = 10368 * k + 9305 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 9305) = 15552 * k + 13958 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 13958) = 7776 * k + 6979 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 6979) = 11664 * k + 10469 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 10469) = 17496 * k + 15704 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 15704) = 8748 * k + 7852 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 7852) = 4374 * k + 3926 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 3926) = 2187 * k + 1963 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_2907_mod_4096 (m : ℕ) (h : m % 4096 = 2907) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 2907 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 2907) = 6144 * k + 4361 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 4361) = 9216 * k + 6542 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 6542) = 4608 * k + 3271 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (4608 * k + 3271) = 6912 * k + 4907 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 4907) = 10368 * k + 7361 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 7361) = 15552 * k + 11042 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 11042) = 7776 * k + 5521 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 5521) = 11664 * k + 8282 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 8282) = 5832 * k + 4141 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 4141) = 8748 * k + 6212 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 6212) = 4374 * k + 3106 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 3106) = 2187 * k + 1553 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1787_mod_4096 (m : ℕ) (h : m % 4096 = 1787) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1787 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1787) = 6144 * k + 2681 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 2681) = 9216 * k + 4022 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 4022) = 4608 * k + 2011 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (4608 * k + 2011) = 6912 * k + 3017 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 3017) = 10368 * k + 4526 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 4526) = 5184 * k + 2263 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (5184 * k + 2263) = 7776 * k + 3395 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 3395) = 11664 * k + 5093 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 5093) = 17496 * k + 7640 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 7640) = 8748 * k + 3820 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 3820) = 4374 * k + 1910 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1910) = 2187 * k + 955 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1019_mod_4096 (m : ℕ) (h : m % 4096 = 1019) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1019 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1019) = 6144 * k + 1529 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 1529) = 9216 * k + 2294 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 2294) = 4608 * k + 1147 := by
    rw [step_even (by omega)]; omega
  have a3 : shortcutStep (4608 * k + 1147) = 6912 * k + 1721 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 1721) = 10368 * k + 2582 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 2582) = 5184 * k + 1291 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (5184 * k + 1291) = 7776 * k + 1937 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 1937) = 11664 * k + 2906 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 2906) = 5832 * k + 1453 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 1453) = 8748 * k + 2180 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 2180) = 4374 * k + 1090 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1090) = 2187 * k + 545 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_3143_mod_4096 (m : ℕ) (h : m % 4096 = 3143) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 3143 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 3143) = 6144 * k + 4715 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 4715) = 9216 * k + 7073 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 7073) = 13824 * k + 10610 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 10610) = 6912 * k + 5305 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 5305) = 10368 * k + 7958 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 7958) = 5184 * k + 3979 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (5184 * k + 3979) = 7776 * k + 5969 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 5969) = 11664 * k + 8954 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 8954) = 5832 * k + 4477 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 4477) = 8748 * k + 6716 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 6716) = 4374 * k + 3358 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 3358) = 2187 * k + 1679 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_3911_mod_4096 (m : ℕ) (h : m % 4096 = 3911) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 3911 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 3911) = 6144 * k + 5867 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 5867) = 9216 * k + 8801 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 8801) = 13824 * k + 13202 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 13202) = 6912 * k + 6601 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 6601) = 10368 * k + 9902 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 9902) = 5184 * k + 4951 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (5184 * k + 4951) = 7776 * k + 7427 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 7427) = 11664 * k + 11141 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 11141) = 17496 * k + 16712 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 16712) = 8748 * k + 8356 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 8356) = 4374 * k + 4178 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 4178) = 2187 * k + 2089 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1703_mod_4096 (m : ℕ) (h : m % 4096 = 1703) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1703 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1703) = 6144 * k + 2555 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 2555) = 9216 * k + 3833 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 3833) = 13824 * k + 5750 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 5750) = 6912 * k + 2875 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 2875) = 10368 * k + 4313 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 4313) = 15552 * k + 6470 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 6470) = 7776 * k + 3235 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 3235) = 11664 * k + 4853 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 4853) = 17496 * k + 7280 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 7280) = 8748 * k + 3640 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 3640) = 4374 * k + 1820 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1820) = 2187 * k + 910 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_935_mod_4096 (m : ℕ) (h : m % 4096 = 935) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 935 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 935) = 6144 * k + 1403 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 1403) = 9216 * k + 2105 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 2105) = 13824 * k + 3158 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 3158) = 6912 * k + 1579 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 1579) = 10368 * k + 2369 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 2369) = 15552 * k + 3554 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 3554) = 7776 * k + 1777 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 1777) = 11664 * k + 2666 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 2666) = 5832 * k + 1333 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 1333) = 8748 * k + 2000 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 2000) = 4374 * k + 1000 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1000) = 2187 * k + 500 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_615_mod_4096 (m : ℕ) (h : m % 4096 = 615) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 615 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 615) = 6144 * k + 923 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 923) = 9216 * k + 1385 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 1385) = 13824 * k + 2078 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 2078) = 6912 * k + 1039 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 1039) = 10368 * k + 1559 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 1559) = 15552 * k + 2339 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 2339) = 23328 * k + 3509 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 3509) = 34992 * k + 5264 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (34992 * k + 5264) = 17496 * k + 2632 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 2632) = 8748 * k + 1316 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 1316) = 4374 * k + 658 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 658) = 2187 * k + 329 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_231_mod_4096 (m : ℕ) (h : m % 4096 = 231) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 231 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 231) = 6144 * k + 347 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 347) = 9216 * k + 521 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 521) = 13824 * k + 782 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 782) = 6912 * k + 391 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 391) = 10368 * k + 587 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 587) = 15552 * k + 881 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 881) = 23328 * k + 1322 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 1322) = 11664 * k + 661 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 661) = 17496 * k + 992 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 992) = 8748 * k + 496 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 496) = 4374 * k + 248 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 248) = 2187 * k + 124 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_3559_mod_4096 (m : ℕ) (h : m % 4096 = 3559) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 3559 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 3559) = 6144 * k + 5339 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 5339) = 9216 * k + 8009 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 8009) = 13824 * k + 12014 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 12014) = 6912 * k + 6007 := by
    rw [step_even (by omega)]; omega
  have a4 : shortcutStep (6912 * k + 6007) = 10368 * k + 9011 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 9011) = 15552 * k + 13517 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 13517) = 23328 * k + 20276 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 20276) = 11664 * k + 10138 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 10138) = 5832 * k + 5069 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 5069) = 8748 * k + 7604 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 7604) = 4374 * k + 3802 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 3802) = 2187 * k + 1901 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1231_mod_4096 (m : ℕ) (h : m % 4096 = 1231) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1231 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1231) = 6144 * k + 1847 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 1847) = 9216 * k + 2771 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 2771) = 13824 * k + 4157 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 4157) = 20736 * k + 6236 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 6236) = 10368 * k + 3118 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 3118) = 5184 * k + 1559 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (5184 * k + 1559) = 7776 * k + 2339 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 2339) = 11664 * k + 3509 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 3509) = 17496 * k + 5264 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 5264) = 8748 * k + 2632 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 2632) = 4374 * k + 1316 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1316) = 2187 * k + 658 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_463_mod_4096 (m : ℕ) (h : m % 4096 = 463) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 463 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 463) = 6144 * k + 695 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 695) = 9216 * k + 1043 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 1043) = 13824 * k + 1565 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 1565) = 20736 * k + 2348 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 2348) = 10368 * k + 1174 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 1174) = 5184 * k + 587 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (5184 * k + 587) = 7776 * k + 881 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 881) = 11664 * k + 1322 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 1322) = 5832 * k + 661 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 661) = 8748 * k + 992 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 992) = 4374 * k + 496 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 496) = 2187 * k + 248 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_3119_mod_4096 (m : ℕ) (h : m % 4096 = 3119) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 3119 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 3119) = 6144 * k + 4679 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 4679) = 9216 * k + 7019 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 7019) = 13824 * k + 10529 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 10529) = 20736 * k + 15794 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 15794) = 10368 * k + 7897 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 7897) = 15552 * k + 11846 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 11846) = 7776 * k + 5923 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 5923) = 11664 * k + 8885 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 8885) = 17496 * k + 13328 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 13328) = 8748 * k + 6664 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 6664) = 4374 * k + 3332 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 3332) = 2187 * k + 1666 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_2351_mod_4096 (m : ℕ) (h : m % 4096 = 2351) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 2351 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 2351) = 6144 * k + 3527 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 3527) = 9216 * k + 5291 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 5291) = 13824 * k + 7937 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 7937) = 20736 * k + 11906 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 11906) = 10368 * k + 5953 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 5953) = 15552 * k + 8930 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 8930) = 7776 * k + 4465 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 4465) = 11664 * k + 6698 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 6698) = 5832 * k + 3349 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 3349) = 8748 * k + 5024 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 5024) = 4374 * k + 2512 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 2512) = 2187 * k + 1256 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1647_mod_4096 (m : ℕ) (h : m % 4096 = 1647) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1647 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1647) = 6144 * k + 2471 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 2471) = 9216 * k + 3707 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 3707) = 13824 * k + 5561 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 5561) = 20736 * k + 8342 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 8342) = 10368 * k + 4171 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 4171) = 15552 * k + 6257 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 6257) = 23328 * k + 9386 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 9386) = 11664 * k + 4693 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 4693) = 17496 * k + 7040 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 7040) = 8748 * k + 3520 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 3520) = 4374 * k + 1760 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1760) = 2187 * k + 880 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_879_mod_4096 (m : ℕ) (h : m % 4096 = 879) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 879 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 879) = 6144 * k + 1319 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 1319) = 9216 * k + 1979 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 1979) = 13824 * k + 2969 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 2969) = 20736 * k + 4454 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 4454) = 10368 * k + 2227 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 2227) = 15552 * k + 3341 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 3341) = 23328 * k + 5012 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 5012) = 11664 * k + 2506 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 2506) = 5832 * k + 1253 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 1253) = 8748 * k + 1880 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 1880) = 4374 * k + 940 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 940) = 2187 * k + 470 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_2031_mod_4096 (m : ℕ) (h : m % 4096 = 2031) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 2031 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 2031) = 6144 * k + 3047 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 3047) = 9216 * k + 4571 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 4571) = 13824 * k + 6857 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 6857) = 20736 * k + 10286 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 10286) = 10368 * k + 5143 := by
    rw [step_even (by omega)]; omega
  have a5 : shortcutStep (10368 * k + 5143) = 15552 * k + 7715 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 7715) = 23328 * k + 11573 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 11573) = 34992 * k + 17360 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (34992 * k + 17360) = 17496 * k + 8680 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 8680) = 8748 * k + 4340 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 4340) = 4374 * k + 2170 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 2170) = 2187 * k + 1085 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_2591_mod_4096 (m : ℕ) (h : m % 4096 = 2591) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 2591 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 2591) = 6144 * k + 3887 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 3887) = 9216 * k + 5831 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 5831) = 13824 * k + 8747 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 8747) = 20736 * k + 13121 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 13121) = 31104 * k + 19682 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 19682) = 15552 * k + 9841 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 9841) = 23328 * k + 14762 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 14762) = 11664 * k + 7381 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 7381) = 17496 * k + 11072 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 11072) = 8748 * k + 5536 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 5536) = 4374 * k + 2768 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 2768) = 2187 * k + 1384 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1823_mod_4096 (m : ℕ) (h : m % 4096 = 1823) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1823 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1823) = 6144 * k + 2735 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 2735) = 9216 * k + 4103 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 4103) = 13824 * k + 6155 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 6155) = 20736 * k + 9233 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 9233) = 31104 * k + 13850 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 13850) = 15552 * k + 6925 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 6925) = 23328 * k + 10388 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 10388) = 11664 * k + 5194 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 5194) = 5832 * k + 2597 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 2597) = 8748 * k + 3896 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 3896) = 4374 * k + 1948 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1948) = 2187 * k + 974 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_2975_mod_4096 (m : ℕ) (h : m % 4096 = 2975) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 2975 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 2975) = 6144 * k + 4463 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 4463) = 9216 * k + 6695 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 6695) = 13824 * k + 10043 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 10043) = 20736 * k + 15065 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 15065) = 31104 * k + 22598 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 22598) = 15552 * k + 11299 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 11299) = 23328 * k + 16949 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 16949) = 34992 * k + 25424 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (34992 * k + 25424) = 17496 * k + 12712 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 12712) = 8748 * k + 6356 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 6356) = 4374 * k + 3178 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 3178) = 2187 * k + 1589 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_3295_mod_4096 (m : ℕ) (h : m % 4096 = 3295) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 3295 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 3295) = 6144 * k + 4943 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 4943) = 9216 * k + 7415 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 7415) = 13824 * k + 11123 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 11123) = 20736 * k + 16685 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 16685) = 31104 * k + 25028 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 25028) = 15552 * k + 12514 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 12514) = 7776 * k + 6257 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 6257) = 11664 * k + 9386 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 9386) = 5832 * k + 4693 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 4693) = 8748 * k + 7040 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 7040) = 4374 * k + 3520 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 3520) = 2187 * k + 1760 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_4063_mod_4096 (m : ℕ) (h : m % 4096 = 4063) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 4063 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 4063) = 6144 * k + 6095 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 6095) = 9216 * k + 9143 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 9143) = 13824 * k + 13715 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 13715) = 20736 * k + 20573 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 20573) = 31104 * k + 30860 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 30860) = 15552 * k + 15430 := by
    rw [step_even (by omega)]; omega
  have a6 : shortcutStep (15552 * k + 15430) = 7776 * k + 7715 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (7776 * k + 7715) = 11664 * k + 11573 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 11573) = 17496 * k + 17360 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 17360) = 8748 * k + 8680 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 8680) = 4374 * k + 4340 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 4340) = 2187 * k + 2170 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1087_mod_4096 (m : ℕ) (h : m % 4096 = 1087) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1087 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1087) = 6144 * k + 1631 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 1631) = 9216 * k + 2447 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 2447) = 13824 * k + 3671 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 3671) = 20736 * k + 5507 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 5507) = 31104 * k + 8261 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 8261) = 46656 * k + 12392 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (46656 * k + 12392) = 23328 * k + 6196 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 6196) = 11664 * k + 3098 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 3098) = 5832 * k + 1549 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (5832 * k + 1549) = 8748 * k + 2324 := by
    rw [step_odd (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 2324) = 4374 * k + 1162 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1162) = 2187 * k + 581 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_1855_mod_4096 (m : ℕ) (h : m % 4096 = 1855) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 1855 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 1855) = 6144 * k + 2783 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 2783) = 9216 * k + 4175 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 4175) = 13824 * k + 6263 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 6263) = 20736 * k + 9395 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 9395) = 31104 * k + 14093 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 14093) = 46656 * k + 21140 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (46656 * k + 21140) = 23328 * k + 10570 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 10570) = 11664 * k + 5285 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (11664 * k + 5285) = 17496 * k + 7928 := by
    rw [step_odd (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 7928) = 8748 * k + 3964 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 3964) = 4374 * k + 1982 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 1982) = 2187 * k + 991 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_2239_mod_4096 (m : ℕ) (h : m % 4096 = 2239) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 2239 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 2239) = 6144 * k + 3359 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 3359) = 9216 * k + 5039 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 5039) = 13824 * k + 7559 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 7559) = 20736 * k + 11339 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 11339) = 31104 * k + 17009 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 17009) = 46656 * k + 25514 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (46656 * k + 25514) = 23328 * k + 12757 := by
    rw [step_even (by omega)]; omega
  have a7 : shortcutStep (23328 * k + 12757) = 34992 * k + 19136 := by
    rw [step_odd (by omega)]; omega
  have a8 : shortcutStep (34992 * k + 19136) = 17496 * k + 9568 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 9568) = 8748 * k + 4784 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 4784) = 4374 * k + 2392 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 2392) = 2187 * k + 1196 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem drop_383_mod_4096 (m : ℕ) (h : m % 4096 = 383) (hm : 1 < m) :
    shortcutStep^[12] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4096 * k + 383 := ⟨m / 4096, by omega⟩
  have a0 : shortcutStep (4096 * k + 383) = 6144 * k + 575 := by
    rw [step_odd (by omega)]; omega
  have a1 : shortcutStep (6144 * k + 575) = 9216 * k + 863 := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (9216 * k + 863) = 13824 * k + 1295 := by
    rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (13824 * k + 1295) = 20736 * k + 1943 := by
    rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (20736 * k + 1943) = 31104 * k + 2915 := by
    rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (31104 * k + 2915) = 46656 * k + 4373 := by
    rw [step_odd (by omega)]; omega
  have a6 : shortcutStep (46656 * k + 4373) = 69984 * k + 6560 := by
    rw [step_odd (by omega)]; omega
  have a7 : shortcutStep (69984 * k + 6560) = 34992 * k + 3280 := by
    rw [step_even (by omega)]; omega
  have a8 : shortcutStep (34992 * k + 3280) = 17496 * k + 1640 := by
    rw [step_even (by omega)]; omega
  have a9 : shortcutStep (17496 * k + 1640) = 8748 * k + 820 := by
    rw [step_even (by omega)]; omega
  have a10 : shortcutStep (8748 * k + 820) = 4374 * k + 410 := by
    rw [step_even (by omega)]; omega
  have a11 : shortcutStep (4374 * k + 410) = 2187 * k + 205 := by
    rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega

theorem sub_27_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 27) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 27 ∨ m % 256 = 155 by omega) with h | h
  · rcases (show m % 512 = 27 ∨ m % 512 = 283 by omega) with h | h
    · rcases (show m % 1024 = 27 ∨ m % 1024 = 539 by omega) with h | h
      · rcases (show m % 2048 = 27 ∨ m % 2048 = 1051 by omega) with h | h
        · rcases (show m % 4096 = 27 ∨ m % 4096 = 2075 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1051 ∨ m % 4096 = 3099 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 539 ∨ m % 2048 = 1563 by omega) with h | h
        · rcases (show m % 4096 = 539 ∨ m % 4096 = 2587 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_2587_mod_4096 m h hm))
        · rcases (show m % 4096 = 1563 ∨ m % 4096 = 3611 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 283 ∨ m % 1024 = 795 by omega) with h | h
      · rcases (show m % 2048 = 283 ∨ m % 2048 = 1307 by omega) with h | h
        · rcases (show m % 4096 = 283 ∨ m % 4096 = 2331 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1307 ∨ m % 4096 = 3355 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 795 ∨ m % 2048 = 1819 by omega) with h | h
        · rcases (show m % 4096 = 795 ∨ m % 4096 = 2843 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1819 ∨ m % 4096 = 3867 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
  · rcases (show m % 512 = 155 ∨ m % 512 = 411 by omega) with h | h
    · rcases (show m % 1024 = 155 ∨ m % 1024 = 667 by omega) with h | h
      · rcases (show m % 2048 = 155 ∨ m % 2048 = 1179 by omega) with h | h
        · rcases (show m % 4096 = 155 ∨ m % 4096 = 2203 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_2203_mod_4096 m h hm))
        · rcases (show m % 4096 = 1179 ∨ m % 4096 = 3227 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 667 ∨ m % 2048 = 1691 by omega) with h | h
        · rcases (show m % 4096 = 667 ∨ m % 4096 = 2715 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1691 ∨ m % 4096 = 3739 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 411 ∨ m % 1024 = 923 by omega) with h | h
      · rcases (show m % 2048 = 411 ∨ m % 2048 = 1435 by omega) with h | h
        · rcases (show m % 4096 = 411 ∨ m % 4096 = 2459 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1435 ∨ m % 4096 = 3483 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1435_mod_4096 m h hm))
          · rw [h]; decide
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_923_mod_1024 m h hm))

theorem sub_91_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 91) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 91 ∨ m % 256 = 219 by omega) with h | h
  · rcases (show m % 512 = 91 ∨ m % 512 = 347 by omega) with h | h
    · rcases (show m % 1024 = 91 ∨ m % 1024 = 603 by omega) with h | h
      · rcases (show m % 2048 = 91 ∨ m % 2048 = 1115 by omega) with h | h
        · rcases (show m % 4096 = 91 ∨ m % 4096 = 2139 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1115 ∨ m % 4096 = 3163 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 603 ∨ m % 2048 = 1627 by omega) with h | h
        · rcases (show m % 4096 = 603 ∨ m % 4096 = 2651 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1627 ∨ m % 4096 = 3675 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_3675_mod_4096 m h hm))
    · rcases (show m % 1024 = 347 ∨ m % 1024 = 859 by omega) with h | h
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_347_mod_1024 m h hm))
      · rcases (show m % 2048 = 859 ∨ m % 2048 = 1883 by omega) with h | h
        · rcases (show m % 4096 = 859 ∨ m % 4096 = 2907 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_2907_mod_4096 m h hm))
        · rcases (show m % 4096 = 1883 ∨ m % 4096 = 3931 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
  · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_219_mod_256 m h hm))

theorem sub_123_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 123) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 123 ∨ m % 256 = 251 by omega) with h | h
  · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_123_mod_256 m h hm))
  · rcases (show m % 512 = 251 ∨ m % 512 = 507 by omega) with h | h
    · rcases (show m % 1024 = 251 ∨ m % 1024 = 763 by omega) with h | h
      · rcases (show m % 2048 = 251 ∨ m % 2048 = 1275 by omega) with h | h
        · rcases (show m % 4096 = 251 ∨ m % 4096 = 2299 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1275 ∨ m % 4096 = 3323 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 763 ∨ m % 2048 = 1787 by omega) with h | h
        · rcases (show m % 4096 = 763 ∨ m % 4096 = 2811 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1787 ∨ m % 4096 = 3835 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1787_mod_4096 m h hm))
          · rw [h]; decide
    · rcases (show m % 1024 = 507 ∨ m % 1024 = 1019 by omega) with h | h
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_507_mod_1024 m h hm))
      · rcases (show m % 2048 = 1019 ∨ m % 2048 = 2043 by omega) with h | h
        · rcases (show m % 4096 = 1019 ∨ m % 4096 = 3067 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1019_mod_4096 m h hm))
          · rw [h]; decide
        · rcases (show m % 4096 = 2043 ∨ m % 4096 = 4091 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide

theorem sub_71_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 71) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 71 ∨ m % 256 = 199 by omega) with h | h
  · rcases (show m % 512 = 71 ∨ m % 512 = 327 by omega) with h | h
    · rcases (show m % 1024 = 71 ∨ m % 1024 = 583 by omega) with h | h
      · rcases (show m % 2048 = 71 ∨ m % 2048 = 1095 by omega) with h | h
        · rcases (show m % 4096 = 71 ∨ m % 4096 = 2119 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1095 ∨ m % 4096 = 3143 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_3143_mod_4096 m h hm))
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_583_mod_1024 m h hm))
    · rcases (show m % 1024 = 327 ∨ m % 1024 = 839 by omega) with h | h
      · rcases (show m % 2048 = 327 ∨ m % 2048 = 1351 by omega) with h | h
        · rcases (show m % 4096 = 327 ∨ m % 4096 = 2375 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1351 ∨ m % 4096 = 3399 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 839 ∨ m % 2048 = 1863 by omega) with h | h
        · rcases (show m % 4096 = 839 ∨ m % 4096 = 2887 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1863 ∨ m % 4096 = 3911 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_3911_mod_4096 m h hm))
  · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_199_mod_256 m h hm))

theorem sub_39_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 39) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 39 ∨ m % 256 = 167 by omega) with h | h
  · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_39_mod_256 m h hm))
  · rcases (show m % 512 = 167 ∨ m % 512 = 423 by omega) with h | h
    · rcases (show m % 1024 = 167 ∨ m % 1024 = 679 by omega) with h | h
      · rcases (show m % 2048 = 167 ∨ m % 2048 = 1191 by omega) with h | h
        · rcases (show m % 4096 = 167 ∨ m % 4096 = 2215 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1191 ∨ m % 4096 = 3239 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 679 ∨ m % 2048 = 1703 by omega) with h | h
        · rcases (show m % 4096 = 679 ∨ m % 4096 = 2727 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1703 ∨ m % 4096 = 3751 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1703_mod_4096 m h hm))
          · rw [h]; decide
    · rcases (show m % 1024 = 423 ∨ m % 1024 = 935 by omega) with h | h
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_423_mod_1024 m h hm))
      · rcases (show m % 2048 = 935 ∨ m % 2048 = 1959 by omega) with h | h
        · rcases (show m % 4096 = 935 ∨ m % 4096 = 2983 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_935_mod_4096 m h hm))
          · rw [h]; decide
        · rcases (show m % 4096 = 1959 ∨ m % 4096 = 4007 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide

theorem sub_103_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 103) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 103 ∨ m % 256 = 231 by omega) with h | h
  · rcases (show m % 512 = 103 ∨ m % 512 = 359 by omega) with h | h
    · rcases (show m % 1024 = 103 ∨ m % 1024 = 615 by omega) with h | h
      · rcases (show m % 2048 = 103 ∨ m % 2048 = 1127 by omega) with h | h
        · rcases (show m % 4096 = 103 ∨ m % 4096 = 2151 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1127 ∨ m % 4096 = 3175 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 615 ∨ m % 2048 = 1639 by omega) with h | h
        · rcases (show m % 4096 = 615 ∨ m % 4096 = 2663 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_615_mod_4096 m h hm))
          · rw [h]; decide
        · rcases (show m % 4096 = 1639 ∨ m % 4096 = 3687 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 359 ∨ m % 1024 = 871 by omega) with h | h
      · rcases (show m % 2048 = 359 ∨ m % 2048 = 1383 by omega) with h | h
        · rcases (show m % 4096 = 359 ∨ m % 4096 = 2407 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1383 ∨ m % 4096 = 3431 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 871 ∨ m % 2048 = 1895 by omega) with h | h
        · rcases (show m % 4096 = 871 ∨ m % 4096 = 2919 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1895 ∨ m % 4096 = 3943 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
  · rcases (show m % 512 = 231 ∨ m % 512 = 487 by omega) with h | h
    · rcases (show m % 1024 = 231 ∨ m % 1024 = 743 by omega) with h | h
      · rcases (show m % 2048 = 231 ∨ m % 2048 = 1255 by omega) with h | h
        · rcases (show m % 4096 = 231 ∨ m % 4096 = 2279 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_231_mod_4096 m h hm))
          · rw [h]; decide
        · rcases (show m % 4096 = 1255 ∨ m % 4096 = 3303 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 743 ∨ m % 2048 = 1767 by omega) with h | h
        · rcases (show m % 4096 = 743 ∨ m % 4096 = 2791 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1767 ∨ m % 4096 = 3815 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 487 ∨ m % 1024 = 999 by omega) with h | h
      · rcases (show m % 2048 = 487 ∨ m % 2048 = 1511 by omega) with h | h
        · rcases (show m % 4096 = 487 ∨ m % 4096 = 2535 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1511 ∨ m % 4096 = 3559 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_3559_mod_4096 m h hm))
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_999_mod_1024 m h hm))

theorem sub_79_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 79) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 79 ∨ m % 256 = 207 by omega) with h | h
  · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_79_mod_256 m h hm))
  · rcases (show m % 512 = 207 ∨ m % 512 = 463 by omega) with h | h
    · rcases (show m % 1024 = 207 ∨ m % 1024 = 719 by omega) with h | h
      · rcases (show m % 2048 = 207 ∨ m % 2048 = 1231 by omega) with h | h
        · rcases (show m % 4096 = 207 ∨ m % 4096 = 2255 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1231 ∨ m % 4096 = 3279 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1231_mod_4096 m h hm))
          · rw [h]; decide
      · rcases (show m % 2048 = 719 ∨ m % 2048 = 1743 by omega) with h | h
        · rcases (show m % 4096 = 719 ∨ m % 4096 = 2767 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1743 ∨ m % 4096 = 3791 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 463 ∨ m % 1024 = 975 by omega) with h | h
      · rcases (show m % 2048 = 463 ∨ m % 2048 = 1487 by omega) with h | h
        · rcases (show m % 4096 = 463 ∨ m % 4096 = 2511 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_463_mod_4096 m h hm))
          · rw [h]; decide
        · rcases (show m % 4096 = 1487 ∨ m % 4096 = 3535 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_975_mod_1024 m h hm))

theorem sub_47_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 47) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 47 ∨ m % 256 = 175 by omega) with h | h
  · rcases (show m % 512 = 47 ∨ m % 512 = 303 by omega) with h | h
    · rcases (show m % 1024 = 47 ∨ m % 1024 = 559 by omega) with h | h
      · rcases (show m % 2048 = 47 ∨ m % 2048 = 1071 by omega) with h | h
        · rcases (show m % 4096 = 47 ∨ m % 4096 = 2095 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1071 ∨ m % 4096 = 3119 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_3119_mod_4096 m h hm))
      · rcases (show m % 2048 = 559 ∨ m % 2048 = 1583 by omega) with h | h
        · rcases (show m % 4096 = 559 ∨ m % 4096 = 2607 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1583 ∨ m % 4096 = 3631 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 303 ∨ m % 1024 = 815 by omega) with h | h
      · rcases (show m % 2048 = 303 ∨ m % 2048 = 1327 by omega) with h | h
        · rcases (show m % 4096 = 303 ∨ m % 4096 = 2351 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_2351_mod_4096 m h hm))
        · rcases (show m % 4096 = 1327 ∨ m % 4096 = 3375 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_815_mod_1024 m h hm))
  · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_175_mod_256 m h hm))

theorem sub_111_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 111) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 111 ∨ m % 256 = 239 by omega) with h | h
  · rcases (show m % 512 = 111 ∨ m % 512 = 367 by omega) with h | h
    · rcases (show m % 1024 = 111 ∨ m % 1024 = 623 by omega) with h | h
      · rcases (show m % 2048 = 111 ∨ m % 2048 = 1135 by omega) with h | h
        · rcases (show m % 4096 = 111 ∨ m % 4096 = 2159 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1135 ∨ m % 4096 = 3183 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 623 ∨ m % 2048 = 1647 by omega) with h | h
        · rcases (show m % 4096 = 623 ∨ m % 4096 = 2671 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1647 ∨ m % 4096 = 3695 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1647_mod_4096 m h hm))
          · rw [h]; decide
    · rcases (show m % 1024 = 367 ∨ m % 1024 = 879 by omega) with h | h
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_367_mod_1024 m h hm))
      · rcases (show m % 2048 = 879 ∨ m % 2048 = 1903 by omega) with h | h
        · rcases (show m % 4096 = 879 ∨ m % 4096 = 2927 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_879_mod_4096 m h hm))
          · rw [h]; decide
        · rcases (show m % 4096 = 1903 ∨ m % 4096 = 3951 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
  · rcases (show m % 512 = 239 ∨ m % 512 = 495 by omega) with h | h
    · rcases (show m % 1024 = 239 ∨ m % 1024 = 751 by omega) with h | h
      · rcases (show m % 2048 = 239 ∨ m % 2048 = 1263 by omega) with h | h
        · rcases (show m % 4096 = 239 ∨ m % 4096 = 2287 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1263 ∨ m % 4096 = 3311 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 751 ∨ m % 2048 = 1775 by omega) with h | h
        · rcases (show m % 4096 = 751 ∨ m % 4096 = 2799 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1775 ∨ m % 4096 = 3823 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 495 ∨ m % 1024 = 1007 by omega) with h | h
      · rcases (show m % 2048 = 495 ∨ m % 2048 = 1519 by omega) with h | h
        · rcases (show m % 4096 = 495 ∨ m % 4096 = 2543 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1519 ∨ m % 4096 = 3567 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 1007 ∨ m % 2048 = 2031 by omega) with h | h
        · rcases (show m % 4096 = 1007 ∨ m % 4096 = 3055 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 2031 ∨ m % 4096 = 4079 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_2031_mod_4096 m h hm))
          · rw [h]; decide

theorem sub_31_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 31) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 31 ∨ m % 256 = 159 by omega) with h | h
  · rcases (show m % 512 = 31 ∨ m % 512 = 287 by omega) with h | h
    · rcases (show m % 1024 = 31 ∨ m % 1024 = 543 by omega) with h | h
      · rcases (show m % 2048 = 31 ∨ m % 2048 = 1055 by omega) with h | h
        · rcases (show m % 4096 = 31 ∨ m % 4096 = 2079 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1055 ∨ m % 4096 = 3103 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 543 ∨ m % 2048 = 1567 by omega) with h | h
        · rcases (show m % 4096 = 543 ∨ m % 4096 = 2591 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_2591_mod_4096 m h hm))
        · rcases (show m % 4096 = 1567 ∨ m % 4096 = 3615 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 287 ∨ m % 1024 = 799 by omega) with h | h
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_287_mod_1024 m h hm))
      · rcases (show m % 2048 = 799 ∨ m % 2048 = 1823 by omega) with h | h
        · rcases (show m % 4096 = 799 ∨ m % 4096 = 2847 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1823 ∨ m % 4096 = 3871 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1823_mod_4096 m h hm))
          · rw [h]; decide
  · rcases (show m % 512 = 159 ∨ m % 512 = 415 by omega) with h | h
    · rcases (show m % 1024 = 159 ∨ m % 1024 = 671 by omega) with h | h
      · rcases (show m % 2048 = 159 ∨ m % 2048 = 1183 by omega) with h | h
        · rcases (show m % 4096 = 159 ∨ m % 4096 = 2207 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1183 ∨ m % 4096 = 3231 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 671 ∨ m % 2048 = 1695 by omega) with h | h
        · rcases (show m % 4096 = 671 ∨ m % 4096 = 2719 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1695 ∨ m % 4096 = 3743 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 415 ∨ m % 1024 = 927 by omega) with h | h
      · rcases (show m % 2048 = 415 ∨ m % 2048 = 1439 by omega) with h | h
        · rcases (show m % 4096 = 415 ∨ m % 4096 = 2463 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1439 ∨ m % 4096 = 3487 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 927 ∨ m % 2048 = 1951 by omega) with h | h
        · rcases (show m % 4096 = 927 ∨ m % 4096 = 2975 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_2975_mod_4096 m h hm))
        · rcases (show m % 4096 = 1951 ∨ m % 4096 = 3999 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide

theorem sub_95_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 95) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 95 ∨ m % 256 = 223 by omega) with h | h
  · exact absurd (hmin 8 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_95_mod_256 m h hm))
  · rcases (show m % 512 = 223 ∨ m % 512 = 479 by omega) with h | h
    · rcases (show m % 1024 = 223 ∨ m % 1024 = 735 by omega) with h | h
      · rcases (show m % 2048 = 223 ∨ m % 2048 = 1247 by omega) with h | h
        · rcases (show m % 4096 = 223 ∨ m % 4096 = 2271 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1247 ∨ m % 4096 = 3295 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_3295_mod_4096 m h hm))
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_735_mod_1024 m h hm))
    · rcases (show m % 1024 = 479 ∨ m % 1024 = 991 by omega) with h | h
      · rcases (show m % 2048 = 479 ∨ m % 2048 = 1503 by omega) with h | h
        · rcases (show m % 4096 = 479 ∨ m % 4096 = 2527 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1503 ∨ m % 4096 = 3551 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 991 ∨ m % 2048 = 2015 by omega) with h | h
        · rcases (show m % 4096 = 991 ∨ m % 4096 = 3039 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 2015 ∨ m % 4096 = 4063 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_4063_mod_4096 m h hm))

theorem sub_63_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 63) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 63 ∨ m % 256 = 191 by omega) with h | h
  · rcases (show m % 512 = 63 ∨ m % 512 = 319 by omega) with h | h
    · rcases (show m % 1024 = 63 ∨ m % 1024 = 575 by omega) with h | h
      · rcases (show m % 2048 = 63 ∨ m % 2048 = 1087 by omega) with h | h
        · rcases (show m % 4096 = 63 ∨ m % 4096 = 2111 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1087 ∨ m % 4096 = 3135 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1087_mod_4096 m h hm))
          · rw [h]; decide
      · exact absurd (hmin 10 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_575_mod_1024 m h hm))
    · rcases (show m % 1024 = 319 ∨ m % 1024 = 831 by omega) with h | h
      · rcases (show m % 2048 = 319 ∨ m % 2048 = 1343 by omega) with h | h
        · rcases (show m % 4096 = 319 ∨ m % 4096 = 2367 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1343 ∨ m % 4096 = 3391 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 831 ∨ m % 2048 = 1855 by omega) with h | h
        · rcases (show m % 4096 = 831 ∨ m % 4096 = 2879 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1855 ∨ m % 4096 = 3903 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_1855_mod_4096 m h hm))
          · rw [h]; decide
  · rcases (show m % 512 = 191 ∨ m % 512 = 447 by omega) with h | h
    · rcases (show m % 1024 = 191 ∨ m % 1024 = 703 by omega) with h | h
      · rcases (show m % 2048 = 191 ∨ m % 2048 = 1215 by omega) with h | h
        · rcases (show m % 4096 = 191 ∨ m % 4096 = 2239 by omega) with h | h
          · rw [h]; decide
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_2239_mod_4096 m h hm))
        · rcases (show m % 4096 = 1215 ∨ m % 4096 = 3263 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 703 ∨ m % 2048 = 1727 by omega) with h | h
        · rcases (show m % 4096 = 703 ∨ m % 4096 = 2751 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1727 ∨ m % 4096 = 3775 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 447 ∨ m % 1024 = 959 by omega) with h | h
      · rcases (show m % 2048 = 447 ∨ m % 2048 = 1471 by omega) with h | h
        · rcases (show m % 4096 = 447 ∨ m % 4096 = 2495 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1471 ∨ m % 4096 = 3519 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 959 ∨ m % 2048 = 1983 by omega) with h | h
        · rcases (show m % 4096 = 959 ∨ m % 4096 = 3007 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1983 ∨ m % 4096 = 4031 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide

theorem sub_127_mod_128 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m)
    (h : m % 128 = 127) : m % 4096 ∈ survivors := by
  rcases (show m % 256 = 127 ∨ m % 256 = 255 by omega) with h | h
  · rcases (show m % 512 = 127 ∨ m % 512 = 383 by omega) with h | h
    · rcases (show m % 1024 = 127 ∨ m % 1024 = 639 by omega) with h | h
      · rcases (show m % 2048 = 127 ∨ m % 2048 = 1151 by omega) with h | h
        · rcases (show m % 4096 = 127 ∨ m % 4096 = 2175 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1151 ∨ m % 4096 = 3199 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 639 ∨ m % 2048 = 1663 by omega) with h | h
        · rcases (show m % 4096 = 639 ∨ m % 4096 = 2687 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1663 ∨ m % 4096 = 3711 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 383 ∨ m % 1024 = 895 by omega) with h | h
      · rcases (show m % 2048 = 383 ∨ m % 2048 = 1407 by omega) with h | h
        · rcases (show m % 4096 = 383 ∨ m % 4096 = 2431 by omega) with h | h
          · exact absurd (hmin 12 (by norm_num)) (not_le.mpr (drop_383_mod_4096 m h hm))
          · rw [h]; decide
        · rcases (show m % 4096 = 1407 ∨ m % 4096 = 3455 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 895 ∨ m % 2048 = 1919 by omega) with h | h
        · rcases (show m % 4096 = 895 ∨ m % 4096 = 2943 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1919 ∨ m % 4096 = 3967 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
  · rcases (show m % 512 = 255 ∨ m % 512 = 511 by omega) with h | h
    · rcases (show m % 1024 = 255 ∨ m % 1024 = 767 by omega) with h | h
      · rcases (show m % 2048 = 255 ∨ m % 2048 = 1279 by omega) with h | h
        · rcases (show m % 4096 = 255 ∨ m % 4096 = 2303 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1279 ∨ m % 4096 = 3327 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 767 ∨ m % 2048 = 1791 by omega) with h | h
        · rcases (show m % 4096 = 767 ∨ m % 4096 = 2815 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1791 ∨ m % 4096 = 3839 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
    · rcases (show m % 1024 = 511 ∨ m % 1024 = 1023 by omega) with h | h
      · rcases (show m % 2048 = 511 ∨ m % 2048 = 1535 by omega) with h | h
        · rcases (show m % 4096 = 511 ∨ m % 4096 = 2559 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 1535 ∨ m % 4096 = 3583 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
      · rcases (show m % 2048 = 1023 ∨ m % 2048 = 2047 by omega) with h | h
        · rcases (show m % 4096 = 1023 ∨ m % 4096 = 3071 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide
        · rcases (show m % 4096 = 2047 ∨ m % 4096 = 4095 by omega) with h | h
          · rw [h]; decide
          · rw [h]; decide

/-- **Minimum residues mod 4096.** If `m > 1` and `T^i m ≥ m` for every `i ≤ 12`, then `m mod 4096`
is one of the 226 listed residues. -/
theorem mod_4096 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 12, m ≤ shortcutStep^[i] m) :
    m % 4096 ∈ survivors := by
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h
  · exact absurd (hmin 1 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_0_mod_2 m h hm))
  · rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h | h
    · exact absurd (hmin 2 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_1_mod_4 m h hm))
    · rcases (show m % 8 = 3 ∨ m % 8 = 7 by omega) with h | h
      · rcases (show m % 16 = 3 ∨ m % 16 = 11 by omega) with h | h
        · exact absurd (hmin 4 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_3_mod_16 m h hm))
        · rcases (show m % 32 = 11 ∨ m % 32 = 27 by omega) with h | h
          · exact absurd (hmin 5 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_11_mod_32 m h hm))
          · rcases (show m % 64 = 27 ∨ m % 64 = 59 by omega) with h | h
            · rcases (show m % 128 = 27 ∨ m % 128 = 91 by omega) with h | h
              · exact sub_27_mod_128 m hm hmin h
              · exact sub_91_mod_128 m hm hmin h
            · rcases (show m % 128 = 59 ∨ m % 128 = 123 by omega) with h | h
              · exact absurd (hmin 7 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_59_mod_128 m h hm))
              · exact sub_123_mod_128 m hm hmin h
      · rcases (show m % 16 = 7 ∨ m % 16 = 15 by omega) with h | h
        · rcases (show m % 32 = 7 ∨ m % 32 = 23 by omega) with h | h
          · rcases (show m % 64 = 7 ∨ m % 64 = 39 by omega) with h | h
            · rcases (show m % 128 = 7 ∨ m % 128 = 71 by omega) with h | h
              · exact absurd (hmin 7 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_7_mod_128 m h hm))
              · exact sub_71_mod_128 m hm hmin h
            · rcases (show m % 128 = 39 ∨ m % 128 = 103 by omega) with h | h
              · exact sub_39_mod_128 m hm hmin h
              · exact sub_103_mod_128 m hm hmin h
          · exact absurd (hmin 5 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_23_mod_32 m h hm))
        · rcases (show m % 32 = 15 ∨ m % 32 = 31 by omega) with h | h
          · rcases (show m % 64 = 15 ∨ m % 64 = 47 by omega) with h | h
            · rcases (show m % 128 = 15 ∨ m % 128 = 79 by omega) with h | h
              · exact absurd (hmin 7 (by norm_num)) (not_le.mpr (OrbitMinimumResidue1024.drop_15_mod_128 m h hm))
              · exact sub_79_mod_128 m hm hmin h
            · rcases (show m % 128 = 47 ∨ m % 128 = 111 by omega) with h | h
              · exact sub_47_mod_128 m hm hmin h
              · exact sub_111_mod_128 m hm hmin h
          · rcases (show m % 64 = 31 ∨ m % 64 = 63 by omega) with h | h
            · rcases (show m % 128 = 31 ∨ m % 128 = 95 by omega) with h | h
              · exact sub_31_mod_128 m hm hmin h
              · exact sub_95_mod_128 m hm hmin h
            · rcases (show m % 128 = 63 ∨ m % 128 = 127 by omega) with h | h
              · exact sub_63_mod_128 m hm hmin h
              · exact sub_127_mod_128 m hm hmin h

end CollatzConjecture.OrbitMinimumResidue4096
