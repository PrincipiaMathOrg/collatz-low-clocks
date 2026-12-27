
import Mathlib

/-!
# K2 witness refinement algebra + failing subclass (n-283813c163,
delegate lean-7dbe6a4d9498)

Shortcut map `T x = (3x+1)/2` if `x` odd, else `x/2` (same as
`K2Witness.lean`). Pair class `B = 730 + 147456 * k`,
`na B = 4B - 1`, `nh B = (27B - 6) / 8`,
`V B = 1594323 * ((B - 730) / 147456) + 7894`.

(1) `T^[16] (na B) = T^[11] (nh B) = V B`, forced words have 11 resp.
8 ones and coefficient-survive at every prefix
(`2^j < 3^(oddCount _ j)`).
(2) For every `r`, the extended arms merge at `T^[r] (V B)`, extended
one-counts differ by exactly 3, and both extended words
coefficient-survive iff `2^(16+t) < 3^(11 + oddCount (V B) t)` for all
`1 ≤ t ≤ r` (integer form of `min R_t > 2^16/3^11`).
(3) Subclass `B = 295642 + 589824 * m`: `4 ∣ V B`, extended a-word has
11 ones in 18 steps, `3^11 ≤ 2^18`, `T^[18] (na B) = V B / 4 < na B`,
so coefficient survival fails there.

The Rhin slack input of n-283813c163 §3 is NOT used or assumed.
-/

namespace CollatzConjecture.K2WitnessRefinement

open Finset

/-- Shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Odd steps among the first `j` steps from `n`. -/
def oddCount (n j : ℕ) : ℕ :=
  ∑ i ∈ range j, if (T^[i] n) % 2 = 1 then 1 else 0

/-- Coefficient survival of the length-`L` word from `n`. -/
def Survive (n L : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ L → 2 ^ j < 3 ^ oddCount n j

def na (B : ℕ) : ℕ := 4 * B - 1
def nh (B : ℕ) : ℕ := (27 * B - 6) / 8
def V (B : ℕ) : ℕ := 1594323 * ((B - 730) / 147456) + 7894

theorem T_two_mul (m : ℕ) : T (2 * m) = m := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

theorem T_two_mul_add_one (m : ℕ) : T (2 * m + 1) = 3 * m + 2 := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

theorem oddCount_succ (n j : ℕ) :
    oddCount n (j + 1) = oddCount n j + if (T^[j] n) % 2 = 1 then 1 else 0 := by
  unfold oddCount
  rw [Finset.sum_range_succ]

theorem oddCount_add (n m r : ℕ) :
    oddCount n (m + r) = oddCount n m + oddCount (T^[m] n) r := by
  unfold oddCount
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm m i, Function.iterate_add_apply]

theorem a_iter_0 (k : ℕ) : T^[0] (2919 + 589824 * k) = 2919 + 589824 * k := by
  simp
theorem a_iter_1 (k : ℕ) : T^[1] (2919 + 589824 * k) = 4379 + 884736 * k := by
  rw [Function.iterate_succ_apply', a_iter_0]
  rw [show 2919 + 589824 * k = 2 * (1459 + 294912 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_2 (k : ℕ) : T^[2] (2919 + 589824 * k) = 6569 + 1327104 * k := by
  rw [Function.iterate_succ_apply', a_iter_1]
  rw [show 4379 + 884736 * k = 2 * (2189 + 442368 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_3 (k : ℕ) : T^[3] (2919 + 589824 * k) = 9854 + 1990656 * k := by
  rw [Function.iterate_succ_apply', a_iter_2]
  rw [show 6569 + 1327104 * k = 2 * (3284 + 663552 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_4 (k : ℕ) : T^[4] (2919 + 589824 * k) = 4927 + 995328 * k := by
  rw [Function.iterate_succ_apply', a_iter_3]
  rw [show 9854 + 1990656 * k = 2 * (4927 + 995328 * k) by ring, T_two_mul]
  try ring
theorem a_iter_5 (k : ℕ) : T^[5] (2919 + 589824 * k) = 7391 + 1492992 * k := by
  rw [Function.iterate_succ_apply', a_iter_4]
  rw [show 4927 + 995328 * k = 2 * (2463 + 497664 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_6 (k : ℕ) : T^[6] (2919 + 589824 * k) = 11087 + 2239488 * k := by
  rw [Function.iterate_succ_apply', a_iter_5]
  rw [show 7391 + 1492992 * k = 2 * (3695 + 746496 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_7 (k : ℕ) : T^[7] (2919 + 589824 * k) = 16631 + 3359232 * k := by
  rw [Function.iterate_succ_apply', a_iter_6]
  rw [show 11087 + 2239488 * k = 2 * (5543 + 1119744 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_8 (k : ℕ) : T^[8] (2919 + 589824 * k) = 24947 + 5038848 * k := by
  rw [Function.iterate_succ_apply', a_iter_7]
  rw [show 16631 + 3359232 * k = 2 * (8315 + 1679616 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_9 (k : ℕ) : T^[9] (2919 + 589824 * k) = 37421 + 7558272 * k := by
  rw [Function.iterate_succ_apply', a_iter_8]
  rw [show 24947 + 5038848 * k = 2 * (12473 + 2519424 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_10 (k : ℕ) : T^[10] (2919 + 589824 * k) = 56132 + 11337408 * k := by
  rw [Function.iterate_succ_apply', a_iter_9]
  rw [show 37421 + 7558272 * k = 2 * (18710 + 3779136 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_11 (k : ℕ) : T^[11] (2919 + 589824 * k) = 28066 + 5668704 * k := by
  rw [Function.iterate_succ_apply', a_iter_10]
  rw [show 56132 + 11337408 * k = 2 * (28066 + 5668704 * k) by ring, T_two_mul]
  try ring
theorem a_iter_12 (k : ℕ) : T^[12] (2919 + 589824 * k) = 14033 + 2834352 * k := by
  rw [Function.iterate_succ_apply', a_iter_11]
  rw [show 28066 + 5668704 * k = 2 * (14033 + 2834352 * k) by ring, T_two_mul]
  try ring
theorem a_iter_13 (k : ℕ) : T^[13] (2919 + 589824 * k) = 21050 + 4251528 * k := by
  rw [Function.iterate_succ_apply', a_iter_12]
  rw [show 14033 + 2834352 * k = 2 * (7016 + 1417176 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_14 (k : ℕ) : T^[14] (2919 + 589824 * k) = 10525 + 2125764 * k := by
  rw [Function.iterate_succ_apply', a_iter_13]
  rw [show 21050 + 4251528 * k = 2 * (10525 + 2125764 * k) by ring, T_two_mul]
  try ring
theorem a_iter_15 (k : ℕ) : T^[15] (2919 + 589824 * k) = 15788 + 3188646 * k := by
  rw [Function.iterate_succ_apply', a_iter_14]
  rw [show 10525 + 2125764 * k = 2 * (5262 + 1062882 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem a_iter_16 (k : ℕ) : T^[16] (2919 + 589824 * k) = 7894 + 1594323 * k := by
  rw [Function.iterate_succ_apply', a_iter_15]
  rw [show 15788 + 3188646 * k = 2 * (7894 + 1594323 * k) by ring, T_two_mul]
  try ring

theorem h_iter_0 (k : ℕ) : T^[0] (2463 + 497664 * k) = 2463 + 497664 * k := by
  simp
theorem h_iter_1 (k : ℕ) : T^[1] (2463 + 497664 * k) = 3695 + 746496 * k := by
  rw [Function.iterate_succ_apply', h_iter_0]
  rw [show 2463 + 497664 * k = 2 * (1231 + 248832 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem h_iter_2 (k : ℕ) : T^[2] (2463 + 497664 * k) = 5543 + 1119744 * k := by
  rw [Function.iterate_succ_apply', h_iter_1]
  rw [show 3695 + 746496 * k = 2 * (1847 + 373248 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem h_iter_3 (k : ℕ) : T^[3] (2463 + 497664 * k) = 8315 + 1679616 * k := by
  rw [Function.iterate_succ_apply', h_iter_2]
  rw [show 5543 + 1119744 * k = 2 * (2771 + 559872 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem h_iter_4 (k : ℕ) : T^[4] (2463 + 497664 * k) = 12473 + 2519424 * k := by
  rw [Function.iterate_succ_apply', h_iter_3]
  rw [show 8315 + 1679616 * k = 2 * (4157 + 839808 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem h_iter_5 (k : ℕ) : T^[5] (2463 + 497664 * k) = 18710 + 3779136 * k := by
  rw [Function.iterate_succ_apply', h_iter_4]
  rw [show 12473 + 2519424 * k = 2 * (6236 + 1259712 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem h_iter_6 (k : ℕ) : T^[6] (2463 + 497664 * k) = 9355 + 1889568 * k := by
  rw [Function.iterate_succ_apply', h_iter_5]
  rw [show 18710 + 3779136 * k = 2 * (9355 + 1889568 * k) by ring, T_two_mul]
  try ring
theorem h_iter_7 (k : ℕ) : T^[7] (2463 + 497664 * k) = 14033 + 2834352 * k := by
  rw [Function.iterate_succ_apply', h_iter_6]
  rw [show 9355 + 1889568 * k = 2 * (4677 + 944784 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem h_iter_8 (k : ℕ) : T^[8] (2463 + 497664 * k) = 21050 + 4251528 * k := by
  rw [Function.iterate_succ_apply', h_iter_7]
  rw [show 14033 + 2834352 * k = 2 * (7016 + 1417176 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem h_iter_9 (k : ℕ) : T^[9] (2463 + 497664 * k) = 10525 + 2125764 * k := by
  rw [Function.iterate_succ_apply', h_iter_8]
  rw [show 21050 + 4251528 * k = 2 * (10525 + 2125764 * k) by ring, T_two_mul]
  try ring
theorem h_iter_10 (k : ℕ) : T^[10] (2463 + 497664 * k) = 15788 + 3188646 * k := by
  rw [Function.iterate_succ_apply', h_iter_9]
  rw [show 10525 + 2125764 * k = 2 * (5262 + 1062882 * k) + 1 by ring, T_two_mul_add_one]
  try ring
theorem h_iter_11 (k : ℕ) : T^[11] (2463 + 497664 * k) = 7894 + 1594323 * k := by
  rw [Function.iterate_succ_apply', h_iter_10]
  rw [show 15788 + 3188646 * k = 2 * (7894 + 1594323 * k) by ring, T_two_mul]
  try ring

theorem a_count_0 (k : ℕ) : oddCount (2919 + 589824 * k) 0 = 0 := by
  simp [oddCount]
theorem a_count_1 (k : ℕ) : oddCount (2919 + 589824 * k) 1 = 1 := by
  rw [oddCount_succ, a_count_0, a_iter_0]
  have hpar : (2919 + 589824 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_2 (k : ℕ) : oddCount (2919 + 589824 * k) 2 = 2 := by
  rw [oddCount_succ, a_count_1, a_iter_1]
  have hpar : (4379 + 884736 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_3 (k : ℕ) : oddCount (2919 + 589824 * k) 3 = 3 := by
  rw [oddCount_succ, a_count_2, a_iter_2]
  have hpar : (6569 + 1327104 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_4 (k : ℕ) : oddCount (2919 + 589824 * k) 4 = 3 := by
  rw [oddCount_succ, a_count_3, a_iter_3]
  have hpar : (9854 + 1990656 * k) % 2 = 0 := by omega
  rw [hpar]; norm_num
theorem a_count_5 (k : ℕ) : oddCount (2919 + 589824 * k) 5 = 4 := by
  rw [oddCount_succ, a_count_4, a_iter_4]
  have hpar : (4927 + 995328 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_6 (k : ℕ) : oddCount (2919 + 589824 * k) 6 = 5 := by
  rw [oddCount_succ, a_count_5, a_iter_5]
  have hpar : (7391 + 1492992 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_7 (k : ℕ) : oddCount (2919 + 589824 * k) 7 = 6 := by
  rw [oddCount_succ, a_count_6, a_iter_6]
  have hpar : (11087 + 2239488 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_8 (k : ℕ) : oddCount (2919 + 589824 * k) 8 = 7 := by
  rw [oddCount_succ, a_count_7, a_iter_7]
  have hpar : (16631 + 3359232 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_9 (k : ℕ) : oddCount (2919 + 589824 * k) 9 = 8 := by
  rw [oddCount_succ, a_count_8, a_iter_8]
  have hpar : (24947 + 5038848 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_10 (k : ℕ) : oddCount (2919 + 589824 * k) 10 = 9 := by
  rw [oddCount_succ, a_count_9, a_iter_9]
  have hpar : (37421 + 7558272 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_11 (k : ℕ) : oddCount (2919 + 589824 * k) 11 = 9 := by
  rw [oddCount_succ, a_count_10, a_iter_10]
  have hpar : (56132 + 11337408 * k) % 2 = 0 := by omega
  rw [hpar]; norm_num
theorem a_count_12 (k : ℕ) : oddCount (2919 + 589824 * k) 12 = 9 := by
  rw [oddCount_succ, a_count_11, a_iter_11]
  have hpar : (28066 + 5668704 * k) % 2 = 0 := by omega
  rw [hpar]; norm_num
theorem a_count_13 (k : ℕ) : oddCount (2919 + 589824 * k) 13 = 10 := by
  rw [oddCount_succ, a_count_12, a_iter_12]
  have hpar : (14033 + 2834352 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_14 (k : ℕ) : oddCount (2919 + 589824 * k) 14 = 10 := by
  rw [oddCount_succ, a_count_13, a_iter_13]
  have hpar : (21050 + 4251528 * k) % 2 = 0 := by omega
  rw [hpar]; norm_num
theorem a_count_15 (k : ℕ) : oddCount (2919 + 589824 * k) 15 = 11 := by
  rw [oddCount_succ, a_count_14, a_iter_14]
  have hpar : (10525 + 2125764 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem a_count_16 (k : ℕ) : oddCount (2919 + 589824 * k) 16 = 11 := by
  rw [oddCount_succ, a_count_15, a_iter_15]
  have hpar : (15788 + 3188646 * k) % 2 = 0 := by omega
  rw [hpar]; norm_num

theorem h_count_0 (k : ℕ) : oddCount (2463 + 497664 * k) 0 = 0 := by
  simp [oddCount]
theorem h_count_1 (k : ℕ) : oddCount (2463 + 497664 * k) 1 = 1 := by
  rw [oddCount_succ, h_count_0, h_iter_0]
  have hpar : (2463 + 497664 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem h_count_2 (k : ℕ) : oddCount (2463 + 497664 * k) 2 = 2 := by
  rw [oddCount_succ, h_count_1, h_iter_1]
  have hpar : (3695 + 746496 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem h_count_3 (k : ℕ) : oddCount (2463 + 497664 * k) 3 = 3 := by
  rw [oddCount_succ, h_count_2, h_iter_2]
  have hpar : (5543 + 1119744 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem h_count_4 (k : ℕ) : oddCount (2463 + 497664 * k) 4 = 4 := by
  rw [oddCount_succ, h_count_3, h_iter_3]
  have hpar : (8315 + 1679616 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem h_count_5 (k : ℕ) : oddCount (2463 + 497664 * k) 5 = 5 := by
  rw [oddCount_succ, h_count_4, h_iter_4]
  have hpar : (12473 + 2519424 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem h_count_6 (k : ℕ) : oddCount (2463 + 497664 * k) 6 = 5 := by
  rw [oddCount_succ, h_count_5, h_iter_5]
  have hpar : (18710 + 3779136 * k) % 2 = 0 := by omega
  rw [hpar]; norm_num
theorem h_count_7 (k : ℕ) : oddCount (2463 + 497664 * k) 7 = 6 := by
  rw [oddCount_succ, h_count_6, h_iter_6]
  have hpar : (9355 + 1889568 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem h_count_8 (k : ℕ) : oddCount (2463 + 497664 * k) 8 = 7 := by
  rw [oddCount_succ, h_count_7, h_iter_7]
  have hpar : (14033 + 2834352 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem h_count_9 (k : ℕ) : oddCount (2463 + 497664 * k) 9 = 7 := by
  rw [oddCount_succ, h_count_8, h_iter_8]
  have hpar : (21050 + 4251528 * k) % 2 = 0 := by omega
  rw [hpar]; norm_num
theorem h_count_10 (k : ℕ) : oddCount (2463 + 497664 * k) 10 = 8 := by
  rw [oddCount_succ, h_count_9, h_iter_9]
  have hpar : (10525 + 2125764 * k) % 2 = 1 := by omega
  rw [hpar]; norm_num
theorem h_count_11 (k : ℕ) : oddCount (2463 + 497664 * k) 11 = 8 := by
  rw [oddCount_succ, h_count_10, h_iter_10]
  have hpar : (15788 + 3188646 * k) % 2 = 0 := by omega
  rw [hpar]; norm_num

theorem a_survive (k : ℕ) : Survive (2919 + 589824 * k) 16 := by
  intro j hj1 hj2
  interval_cases j <;> norm_num [a_count_1, a_count_2, a_count_3, a_count_4, a_count_5, a_count_6, a_count_7, a_count_8, a_count_9, a_count_10, a_count_11, a_count_12, a_count_13, a_count_14, a_count_15, a_count_16]

theorem h_survive (k : ℕ) : Survive (2463 + 497664 * k) 11 := by
  intro j hj1 hj2
  interval_cases j <;> norm_num [h_count_1, h_count_2, h_count_3, h_count_4, h_count_5, h_count_6, h_count_7, h_count_8, h_count_9, h_count_10, h_count_11]

theorem na_eq {B k : ℕ} (hB : B = 730 + 147456 * k) :
    na B = 2919 + 589824 * k := by
  unfold na; rw [hB]; omega

theorem nh_eq {B k : ℕ} (hB : B = 730 + 147456 * k) :
    nh B = 2463 + 497664 * k := by
  unfold nh; rw [hB]; omega

theorem V_eq {B k : ℕ} (hB : B = 730 + 147456 * k) :
    V B = 7894 + 1594323 * k := by
  unfold V; rw [hB]
  have hdiv : (730 + 147456 * k - 730) / 147456 = k := by omega
  rw [hdiv]; ring

/-- (1) Merge identity, one-counts, and prefix coefficient survival
on the whole pair class. -/
theorem pair_class {B k : ℕ} (hB : B = 730 + 147456 * k) :
    T^[16] (na B) = V B ∧ T^[11] (nh B) = V B ∧
    oddCount (na B) 16 = 11 ∧ oddCount (nh B) 11 = 8 ∧
    Survive (na B) 16 ∧ Survive (nh B) 11 := by
  rw [na_eq hB, nh_eq hB, V_eq hB]
  exact ⟨a_iter_16 k, h_iter_11 k, a_count_16 k, h_count_11 k,
    a_survive k, h_survive k⟩

/-- (2) Refinement by `r` further steps: merge, count difference,
and the survival iff in integer form. -/
theorem refinement {B k : ℕ} (hB : B = 730 + 147456 * k) (r : ℕ) :
    T^[16 + r] (na B) = T^[r] (V B) ∧
    T^[11 + r] (nh B) = T^[r] (V B) ∧
    oddCount (na B) (16 + r) = oddCount (nh B) (11 + r) + 3 ∧
    ((Survive (na B) (16 + r) ∧ Survive (nh B) (11 + r)) ↔
      ∀ t, 1 ≤ t → t ≤ r → 2 ^ (16 + t) < 3 ^ (11 + oddCount (V B) t)) := by
  obtain ⟨hma, hmh, hca, hch, hsa, hsh⟩ := pair_class hB
  have hend_a : T^[16 + r] (na B) = T^[r] (V B) := by
    rw [add_comm 16 r, Function.iterate_add_apply, hma]
  have hend_h : T^[11 + r] (nh B) = T^[r] (V B) := by
    rw [add_comm 11 r, Function.iterate_add_apply, hmh]
  have hcount_a : ∀ t, oddCount (na B) (16 + t) = 11 + oddCount (V B) t := by
    intro t; rw [oddCount_add, hca, hma]
  have hcount_h : ∀ t, oddCount (nh B) (11 + t) = 8 + oddCount (V B) t := by
    intro t; rw [oddCount_add, hch, hmh]
  refine ⟨hend_a, hend_h, by rw [hcount_a r, hcount_h r]; omega, ?_⟩
  constructor
  · rintro ⟨hA, -⟩ t ht1 htr
    have := hA (16 + t) (by omega) (by omega)
    rwa [hcount_a t] at this
  · intro hcond
    constructor
    · intro j hj1 hj2
      by_cases hj : j ≤ 16
      · exact hsa j hj1 hj
      · obtain ⟨t, rfl⟩ : ∃ t, j = 16 + t := ⟨j - 16, by omega⟩
        rw [hcount_a t]
        exact hcond t (by omega) (by omega)
    · intro j hj1 hj2
      by_cases hj : j ≤ 11
      · exact hsh j hj1 hj
      · obtain ⟨t, rfl⟩ : ∃ t, j = 11 + t := ⟨j - 11, by omega⟩
        rw [hcount_h t]
        have hc := hcond t (by omega) (by omega)
        rw [pow_add, pow_add] at hc
        rw [pow_add, pow_add]
        norm_num at hc ⊢
        omega

/-- (3) Failing subclass `B = 295642 mod 589824` (`r = 2`). -/
theorem failing_subclass {B m : ℕ} (hB : B = 295642 + 589824 * m) :
    4 ∣ V B ∧ oddCount (na B) 18 = 11 ∧ 3 ^ 11 ≤ 2 ^ 18 ∧
    T^[18] (na B) = V B / 4 ∧ T^[18] (na B) < na B ∧
    ¬ Survive (na B) 18 := by
  have hB' : B = 730 + 147456 * (2 + 4 * m) := by rw [hB]; ring
  have hV : V B = 4 * (799135 + 1594323 * m) := by
    rw [V_eq hB']; ring
  obtain ⟨hend, -, -, -⟩ := refinement hB' 2
  have hT2 : T^[2] (V B) = 799135 + 1594323 * m := by
    rw [hV]
    show T (T (4 * (799135 + 1594323 * m))) = _
    rw [show 4 * (799135 + 1594323 * m) = 2 * (2 * (799135 + 1594323 * m)) by ring,
      T_two_mul, T_two_mul]
  have h18 : T^[18] (na B) = 799135 + 1594323 * m := by
    have : (18 : ℕ) = 16 + 2 := rfl
    rw [this, hend, hT2]
  have hcount : oddCount (na B) 18 = 11 := by
    have h1 : oddCount (na B) (16 + 2) = 11 + oddCount (V B) 2 := by
      rw [oddCount_add, (pair_class hB').2.2.1, (pair_class hB').1]
    have h2 : oddCount (V B) 2 = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, oddCount_succ,
        show (1 : ℕ) = 0 + 1 from rfl, oddCount_succ]
      simp only [oddCount, Finset.range_zero, Finset.sum_empty, zero_add]
      have e0 : (T^[0] (V B)) % 2 = 0 := by
        simp only [Function.iterate_zero, id_eq]; rw [hV]; omega
      have e1 : (T^[1] (V B)) % 2 = 0 := by
        rw [Function.iterate_one, hV,
          show 4 * (799135 + 1594323 * m) = 2 * (2 * (799135 + 1594323 * m)) by ring,
          T_two_mul]; omega
      rw [e0, e1]; norm_num
    have : (18 : ℕ) = 16 + 2 := rfl
    rw [this, h1, h2, Nat.add_zero]
  refine ⟨⟨799135 + 1594323 * m, hV⟩, hcount, by norm_num, ?_, ?_, ?_⟩
  · rw [h18, hV]; omega
  · rw [h18, na_eq hB']; omega
  · intro hsurv
    have := hsurv 18 (by norm_num) (le_refl 18)
    rw [hcount] at this
    norm_num at this

#print axioms pair_class
#print axioms refinement
#print axioms failing_subclass

end CollatzConjecture.K2WitnessRefinement
