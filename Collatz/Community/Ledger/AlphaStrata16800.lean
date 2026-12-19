import Mathlib
import Collatz.Community.Ledger.AlphaStrataThresholds
import Collatz.Community.Ledger.AlphaStrata15600

/-! Alpha strata D<=16800 (lean-c; companion to AlphaStrata15600,
AlphaStrataThresholds). Exact integer arithmetic only.
Word/Below/DP identification NOT claimed; alpha_f NOT established.
Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrata16800

/-- Certificate candidate: 306D/179, corrected by +1 at the 1939 D in
[1, 16800] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  if D ≤ 15600 then AlphaStrata15600.cand D
  else 306 * D / 179 +
    (if [15601, 15604, 15608, 15611, 15615, 15618, 15625, 15632, 15635, 15639, 15642, 15646, 15649, 15656, 15663, 15666, 15670, 15673, 15677, 15680, 15687, 15694, 15697, 15701, 15704, 15708, 15711, 15718, 15725, 15728, 15732, 15735, 15742, 15749, 15756, 15759, 15763, 15766, 15773, 15780, 15783, 15787, 15790, 15794, 15797, 15804, 15811, 15814, 15818, 15821, 15825, 15828, 15835, 15842, 15845, 15849, 15852, 15856, 15859, 15866, 15873, 15876, 15880, 15883, 15887, 15890, 15897, 15904, 15907, 15911, 15914, 15918, 15921, 15928, 15935, 15938, 15942, 15945, 15952, 15959, 15962, 15966, 15969, 15973, 15976, 15983, 15990, 15993, 15997, 16000, 16004, 16007, 16014, 16021, 16024, 16028, 16031, 16035, 16038, 16045, 16052, 16055, 16059, 16062, 16066, 16069, 16076, 16083, 16086, 16090, 16093, 16097, 16100, 16107, 16114, 16117, 16121, 16124, 16131, 16138, 16141, 16145, 16148, 16152, 16155, 16162, 16169, 16172, 16176, 16179, 16183, 16186, 16193, 16200, 16203, 16207, 16210, 16214, 16217, 16224, 16231, 16234, 16238, 16241, 16245, 16248, 16255, 16262, 16265, 16269, 16272, 16276, 16279, 16286, 16293, 16296, 16300, 16303, 16307, 16310, 16317, 16320, 16324, 16327, 16331, 16334, 16341, 16348, 16351, 16355, 16358, 16362, 16365, 16372, 16379, 16382, 16386, 16389, 16393, 16396, 16403, 16410, 16413, 16417, 16420, 16424, 16427, 16434, 16441, 16444, 16448, 16451, 16455, 16458, 16465, 16472, 16475, 16479, 16482, 16486, 16489, 16496, 16499, 16503, 16506, 16510, 16513, 16520, 16527, 16530, 16534, 16537, 16541, 16544, 16551, 16558, 16561, 16565, 16568, 16572, 16575, 16582, 16589, 16592, 16596, 16599, 16603, 16606, 16613, 16620, 16623, 16627, 16630, 16634, 16637, 16644, 16651, 16654, 16658, 16661, 16665, 16668, 16675, 16678, 16682, 16685, 16689, 16692, 16696, 16699, 16706, 16709, 16713, 16716, 16720, 16723, 16730, 16737, 16740, 16744, 16747, 16751, 16754, 16761, 16768, 16771, 16775, 16778, 16782, 16785, 16792, 16799].contains D then 1 else 0)








































set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert39 : ∀ D ∈ Finset.Icc 15601 16000,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert40 : ∀ D ∈ Finset.Icc 16001 16400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert41 : ∀ D ∈ Finset.Icc 16401 16800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert16800 : ∀ D ∈ Finset.Icc 1 16800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  intro D hD
  rw [Finset.mem_Icc] at hD
  by_cases hle : D ≤ 15600
  · obtain ⟨h1, h2, hpass⟩ := AlphaStrata15600.cert15600 D
      (Finset.mem_Icc.mpr ⟨hD.1, hle⟩)
    have hcand : cand D = AlphaStrata15600.cand D := by
      simp [cand, hle]
    rw [hcand]
    refine ⟨h1, h2, ?_⟩
    rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [hfail, or_true]
  · have hnew : 3 ^ cand D < 2 ^ (D + cand D) ∧
        2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
        (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨
          69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
      by_cases h0 : D ≤ 16000
      · exact cert39 D (Finset.mem_Icc.mpr ⟨by omega, h0⟩)
      · by_cases h1 : D ≤ 16400
        · exact cert40 D (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
        · exact cert41 D (Finset.mem_Icc.mpr ⟨by omega, hD.2⟩)
    exact hnew

set_option maxRecDepth 100000 in
theorem cand179 : cand 179 = 306 := by decide

set_option maxRecDepth 100000 in
theorem cand568 : cand 568 = 971 := by decide

set_option maxRecDepth 100000 in
theorem cand957 : cand 957 = 1636 := by decide

set_option maxRecDepth 100000 in
theorem cand1346 : cand 1346 = 2301 := by decide

set_option maxRecDepth 100000 in
theorem cand1735 : cand 1735 = 2966 := by decide

set_option maxRecDepth 100000 in
theorem cand2124 : cand 2124 = 3631 := by decide

set_option maxRecDepth 100000 in
theorem cand2513 : cand 2513 = 4296 := by decide

set_option maxRecDepth 100000 in
theorem cand2902 : cand 2902 = 4961 := by decide

set_option maxRecDepth 100000 in
theorem cand3291 : cand 3291 = 5626 := by decide

set_option maxRecDepth 100000 in
theorem cand3680 : cand 3680 = 6291 := by decide

set_option maxRecDepth 100000 in
theorem cand4069 : cand 4069 = 6956 := by decide

set_option maxRecDepth 100000 in
theorem cand4458 : cand 4458 = 7621 := by decide

set_option maxRecDepth 100000 in
theorem cand4847 : cand 4847 = 8286 := by decide

set_option maxRecDepth 100000 in
theorem cand5236 : cand 5236 = 8951 := by decide

set_option maxRecDepth 100000 in
theorem cand5415 : cand 5415 = 9257 := by decide

set_option maxRecDepth 100000 in
theorem cand5625 : cand 5625 = 9616 := by decide

set_option maxRecDepth 100000 in
theorem cand5804 : cand 5804 = 9922 := by decide

set_option maxRecDepth 100000 in
theorem cand6014 : cand 6014 = 10281 := by decide

set_option maxRecDepth 100000 in
theorem cand6193 : cand 6193 = 10587 := by decide

set_option maxRecDepth 100000 in
theorem cand6403 : cand 6403 = 10946 := by decide

set_option maxRecDepth 100000 in
theorem cand6582 : cand 6582 = 11252 := by decide

set_option maxRecDepth 100000 in
theorem cand6792 : cand 6792 = 11611 := by decide

set_option maxRecDepth 100000 in
theorem cand6971 : cand 6971 = 11917 := by decide

set_option maxRecDepth 100000 in
theorem cand7181 : cand 7181 = 12276 := by decide

set_option maxRecDepth 100000 in
theorem cand7360 : cand 7360 = 12582 := by decide

set_option maxRecDepth 100000 in
theorem cand7570 : cand 7570 = 12941 := by decide

set_option maxRecDepth 100000 in
theorem cand7749 : cand 7749 = 13247 := by decide

set_option maxRecDepth 100000 in
theorem cand7959 : cand 7959 = 13606 := by decide

set_option maxRecDepth 100000 in
theorem cand8138 : cand 8138 = 13912 := by decide

set_option maxRecDepth 100000 in
theorem cand8348 : cand 8348 = 14271 := by decide

set_option maxRecDepth 100000 in
theorem cand8527 : cand 8527 = 14577 := by decide

set_option maxRecDepth 100000 in
theorem cand8737 : cand 8737 = 14936 := by decide

set_option maxRecDepth 100000 in
theorem cand8916 : cand 8916 = 15242 := by decide

set_option maxRecDepth 100000 in
theorem cand9126 : cand 9126 = 15601 := by decide

set_option maxRecDepth 100000 in
theorem cand9305 : cand 9305 = 15907 := by decide

set_option maxRecDepth 100000 in
theorem cand9694 : cand 9694 = 16572 := by decide

set_option maxRecDepth 100000 in
theorem cand10083 : cand 10083 = 17237 := by decide

set_option maxRecDepth 100000 in
theorem cand10472 : cand 10472 = 17902 := by decide

set_option maxRecDepth 100000 in
theorem cand10861 : cand 10861 = 18567 := by decide

set_option maxRecDepth 100000 in
theorem cand11250 : cand 11250 = 19232 := by decide

set_option maxRecDepth 100000 in
theorem cand11639 : cand 11639 = 19897 := by decide

set_option maxRecDepth 100000 in
theorem cand12028 : cand 12028 = 20562 := by decide

set_option maxRecDepth 100000 in
theorem cand12417 : cand 12417 = 21227 := by decide

set_option maxRecDepth 100000 in
theorem cand12806 : cand 12806 = 21892 := by decide

set_option maxRecDepth 100000 in
theorem cand13195 : cand 13195 = 22557 := by decide

set_option maxRecDepth 100000 in
theorem cand13584 : cand 13584 = 23222 := by decide

set_option maxRecDepth 100000 in
theorem cand13973 : cand 13973 = 23887 := by decide

set_option maxRecDepth 100000 in
theorem cand14362 : cand 14362 = 24552 := by decide

set_option maxRecDepth 100000 in
theorem cand14541 : cand 14541 = 24858 := by decide

set_option maxRecDepth 100000 in
theorem cand14751 : cand 14751 = 25217 := by decide

set_option maxRecDepth 100000 in
theorem cand14930 : cand 14930 = 25523 := by decide

set_option maxRecDepth 100000 in
theorem cand15140 : cand 15140 = 25882 := by decide

set_option maxRecDepth 100000 in
theorem cand15319 : cand 15319 = 26188 := by decide

set_option maxRecDepth 100000 in
theorem cand15529 : cand 15529 = 26547 := by decide

set_option maxRecDepth 100000 in
theorem cand15708 : cand 15708 = 26853 := by decide

set_option maxRecDepth 100000 in
theorem cand15918 : cand 15918 = 27212 := by decide

set_option maxRecDepth 100000 in
theorem cand16097 : cand 16097 = 27518 := by decide

set_option maxRecDepth 100000 in
theorem cand16307 : cand 16307 = 27877 := by decide

set_option maxRecDepth 100000 in
theorem cand16486 : cand 16486 = 28183 := by decide

set_option maxRecDepth 100000 in
theorem cand16696 : cand 16696 = 28542 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 30, D <= 16800: 60 strata survive. -/
theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 179 ∧ Q = 306) ∨
    (D = 568 ∧ Q = 971) ∨
    (D = 957 ∧ Q = 1636) ∨
    (D = 1346 ∧ Q = 2301) ∨
    (D = 1735 ∧ Q = 2966) ∨
    (D = 2124 ∧ Q = 3631) ∨
    (D = 2513 ∧ Q = 4296) ∨
    (D = 2902 ∧ Q = 4961) ∨
    (D = 3291 ∧ Q = 5626) ∨
    (D = 3680 ∧ Q = 6291) ∨
    (D = 4069 ∧ Q = 6956) ∨
    (D = 4458 ∧ Q = 7621) ∨
    (D = 4847 ∧ Q = 8286) ∨
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5415 ∧ Q = 9257) ∨
    (D = 5625 ∧ Q = 9616) ∨
    (D = 5804 ∧ Q = 9922) ∨
    (D = 6014 ∧ Q = 10281) ∨
    (D = 6193 ∧ Q = 10587) ∨
    (D = 6403 ∧ Q = 10946) ∨
    (D = 6582 ∧ Q = 11252) ∨
    (D = 6792 ∧ Q = 11611) ∨
    (D = 6971 ∧ Q = 11917) ∨
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7360 ∧ Q = 12582) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7749 ∧ Q = 13247) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8138 ∧ Q = 13912) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8527 ∧ Q = 14577) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 8916 ∧ Q = 15242) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 9305 ∧ Q = 15907) ∨
    (D = 9694 ∧ Q = 16572) ∨
    (D = 10083 ∧ Q = 17237) ∨
    (D = 10472 ∧ Q = 17902) ∨
    (D = 10861 ∧ Q = 18567) ∨
    (D = 11250 ∧ Q = 19232) ∨
    (D = 11639 ∧ Q = 19897) ∨
    (D = 12028 ∧ Q = 20562) ∨
    (D = 12417 ∧ Q = 21227) ∨
    (D = 12806 ∧ Q = 21892) ∨
    (D = 13195 ∧ Q = 22557) ∨
    (D = 13584 ∧ Q = 23222) ∨
    (D = 13973 ∧ Q = 23887) ∨
    (D = 14362 ∧ Q = 24552) ∨
    (D = 14541 ∧ Q = 24858) ∨
    (D = 14751 ∧ Q = 25217) ∨
    (D = 14930 ∧ Q = 25523) ∨
    (D = 15140 ∧ Q = 25882) ∨
    (D = 15319 ∧ Q = 26188) ∨
    (D = 15529 ∧ Q = 26547) ∨
    (D = 15708 ∧ Q = 26853) ∨
    (D = 15918 ∧ Q = 27212) ∨
    (D = 16097 ∧ Q = 27518) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16486 ∧ Q = 28183) ∨
    (D = 16696 ∧ Q = 28542) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert16800 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D :=
    AlphaStrataThresholds.q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · rw [← hQ] at hfail
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 39, D <= 16800: 46 strata survive. -/
theorem classify39 {k D Q : ℕ} (hk1 : 39 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 179 ∧ Q = 306) ∨
    (D = 568 ∧ Q = 971) ∨
    (D = 957 ∧ Q = 1636) ∨
    (D = 1346 ∧ Q = 2301) ∨
    (D = 1735 ∧ Q = 2966) ∨
    (D = 2124 ∧ Q = 3631) ∨
    (D = 2513 ∧ Q = 4296) ∨
    (D = 2902 ∧ Q = 4961) ∨
    (D = 3291 ∧ Q = 5626) ∨
    (D = 3680 ∧ Q = 6291) ∨
    (D = 4069 ∧ Q = 6956) ∨
    (D = 4458 ∧ Q = 7621) ∨
    (D = 4847 ∧ Q = 8286) ∨
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5625 ∧ Q = 9616) ∨
    (D = 6014 ∧ Q = 10281) ∨
    (D = 6403 ∧ Q = 10946) ∨
    (D = 6792 ∧ Q = 11611) ∨
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8527 ∧ Q = 14577) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 8916 ∧ Q = 15242) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 9305 ∧ Q = 15907) ∨
    (D = 9694 ∧ Q = 16572) ∨
    (D = 10083 ∧ Q = 17237) ∨
    (D = 10472 ∧ Q = 17902) ∨
    (D = 10861 ∧ Q = 18567) ∨
    (D = 11250 ∧ Q = 19232) ∨
    (D = 11639 ∧ Q = 19897) ∨
    (D = 12028 ∧ Q = 20562) ∨
    (D = 12417 ∧ Q = 21227) ∨
    (D = 12806 ∧ Q = 21892) ∨
    (D = 13195 ∧ Q = 22557) ∨
    (D = 13584 ∧ Q = 23222) ∨
    (D = 13973 ∧ Q = 23887) ∨
    (D = 14362 ∧ Q = 24552) ∨
    (D = 14751 ∧ Q = 25217) ∨
    (D = 15140 ∧ Q = 25882) ∨
    (D = 15529 ∧ Q = 26547) ∨
    (D = 15918 ∧ Q = 27212) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 9257 ≤ 2 ^ (5415 + 9257) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5415 + 9257)) (B := 3 ^ 9257)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 9257) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 9922 ≤ 2 ^ (5804 + 9922) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5804 + 9922)) (B := 3 ^ 9922)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 9922) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 10587 ≤ 2 ^ (6193 + 10587) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6193 + 10587)) (B := 3 ^ 10587)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 10587) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 11252 ≤ 2 ^ (6582 + 11252) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6582 + 11252)) (B := 3 ^ 11252)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 11252) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 11917 ≤ 2 ^ (6971 + 11917) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6971 + 11917)) (B := 3 ^ 11917)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 11917) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 12582 ≤ 2 ^ (7360 + 12582) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7360 + 12582)) (B := 3 ^ 12582)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 12582) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 13247 ≤ 2 ^ (7749 + 13247) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7749 + 13247)) (B := 3 ^ 13247)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 13247) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 13912 ≤ 2 ^ (8138 + 13912) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8138 + 13912)) (B := 3 ^ 13912)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 13912) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 24858 ≤ 2 ^ (14541 + 24858) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (14541 + 24858)) (B := 3 ^ 24858)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 24858) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 25523 ≤ 2 ^ (14930 + 25523) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (14930 + 25523)) (B := 3 ^ 25523)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 25523) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 26188 ≤ 2 ^ (15319 + 26188) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15319 + 26188)) (B := 3 ^ 26188)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 26188) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 26853 ≤ 2 ^ (15708 + 26853) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15708 + 26853)) (B := 3 ^ 26853)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 26853) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 27518 ≤ 2 ^ (16097 + 27518) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16097 + 27518)) (B := 3 ^ 27518)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 27518) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 28183 ≤ 2 ^ (16486 + 28183) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16486 + 28183)) (B := 3 ^ 28183)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 28183) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 84, D <= 16800: 20 strata survive. -/
theorem classify84 {k D Q : ℕ} (hk1 : 84 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 4847 ∧ Q = 8286) ∨
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5625 ∧ Q = 9616) ∨
    (D = 6014 ∧ Q = 10281) ∨
    (D = 6403 ∧ Q = 10946) ∨
    (D = 6792 ∧ Q = 11611) ∨
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 13973 ∧ Q = 23887) ∨
    (D = 14362 ∧ Q = 24552) ∨
    (D = 14751 ∧ Q = 25217) ∨
    (D = 15140 ∧ Q = 25882) ∨
    (D = 15529 ∧ Q = 26547) ∨
    (D = 15918 ∧ Q = 27212) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify39 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 306 ≤ 2 ^ (179 + 306) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (179 + 306)) (B := 3 ^ 306)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 306) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 971 ≤ 2 ^ (568 + 971) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (568 + 971)) (B := 3 ^ 971)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 971) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 1636 ≤ 2 ^ (957 + 1636) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (957 + 1636)) (B := 3 ^ 1636)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 1636) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 2301 ≤ 2 ^ (1346 + 2301) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (1346 + 2301)) (B := 3 ^ 2301)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 2301) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 2966 ≤ 2 ^ (1735 + 2966) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (1735 + 2966)) (B := 3 ^ 2966)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 2966) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 3631 ≤ 2 ^ (2124 + 3631) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2124 + 3631)) (B := 3 ^ 3631)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 3631) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 4296 ≤ 2 ^ (2513 + 4296) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2513 + 4296)) (B := 3 ^ 4296)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 4296) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 4961 ≤ 2 ^ (2902 + 4961) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2902 + 4961)) (B := 3 ^ 4961)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 4961) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 5626 ≤ 2 ^ (3291 + 5626) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (3291 + 5626)) (B := 3 ^ 5626)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 5626) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 6291 ≤ 2 ^ (3680 + 6291) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (3680 + 6291)) (B := 3 ^ 6291)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 6291) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 6956 ≤ 2 ^ (4069 + 6956) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (4069 + 6956)) (B := 3 ^ 6956)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 6956) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 7621 ≤ 2 ^ (4458 + 7621) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (4458 + 7621)) (B := 3 ^ 7621)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 7621) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 14577 ≤ 2 ^ (8527 + 14577) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8527 + 14577)) (B := 3 ^ 14577)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 14577) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 15242 ≤ 2 ^ (8916 + 15242) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8916 + 15242)) (B := 3 ^ 15242)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 15242) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 15907 ≤ 2 ^ (9305 + 15907) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (9305 + 15907)) (B := 3 ^ 15907)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 15907) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 16572 ≤ 2 ^ (9694 + 16572) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (9694 + 16572)) (B := 3 ^ 16572)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 16572) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 17237 ≤ 2 ^ (10083 + 17237) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (10083 + 17237)) (B := 3 ^ 17237)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 17237) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 17902 ≤ 2 ^ (10472 + 17902) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (10472 + 17902)) (B := 3 ^ 17902)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 17902) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 18567 ≤ 2 ^ (10861 + 18567) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (10861 + 18567)) (B := 3 ^ 18567)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 18567) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 19232 ≤ 2 ^ (11250 + 19232) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (11250 + 19232)) (B := 3 ^ 19232)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 19232) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 19897 ≤ 2 ^ (11639 + 19897) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (11639 + 19897)) (B := 3 ^ 19897)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 19897) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 20562 ≤ 2 ^ (12028 + 20562) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (12028 + 20562)) (B := 3 ^ 20562)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 20562) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 21227 ≤ 2 ^ (12417 + 21227) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (12417 + 21227)) (B := 3 ^ 21227)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 21227) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 21892 ≤ 2 ^ (12806 + 21892) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (12806 + 21892)) (B := 3 ^ 21892)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 21892) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 22557 ≤ 2 ^ (13195 + 22557) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (13195 + 22557)) (B := 3 ^ 22557)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 22557) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 23222 ≤ 2 ^ (13584 + 23222) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (13584 + 23222)) (B := 3 ^ 23222)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 23222) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 92, D <= 16800: 18 strata survive. -/
theorem classify92 {k D Q : ℕ} (hk1 : 92 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5625 ∧ Q = 9616) ∨
    (D = 6014 ∧ Q = 10281) ∨
    (D = 6403 ∧ Q = 10946) ∨
    (D = 6792 ∧ Q = 11611) ∨
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 14362 ∧ Q = 24552) ∨
    (D = 14751 ∧ Q = 25217) ∨
    (D = 15140 ∧ Q = 25882) ∨
    (D = 15529 ∧ Q = 26547) ∨
    (D = 15918 ∧ Q = 27212) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify84 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h
  · exfalso
    have hV : 106312 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 106312 * 3 ^ 8286 ≤ 2 ^ (4847 + 8286) * (2 * 106312 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (4847 + 8286)) (B := 3 ^ 8286)
      (V := 328 + 1152 * k) (v0 := 106312) (by norm_num) hV
      (pow_pos (by norm_num) 8286) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exfalso
    have hV : 106312 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 106312 * 3 ^ 23887 ≤ 2 ^ (13973 + 23887) * (2 * 106312 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (13973 + 23887)) (B := 3 ^ 23887)
      (V := 328 + 1152 * k) (v0 := 106312) (by norm_num) hV
      (pow_pos (by norm_num) 23887) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 100, D <= 16800: 16 strata survive. -/
theorem classify100 {k D Q : ℕ} (hk1 : 100 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 5625 ∧ Q = 9616) ∨
    (D = 6014 ∧ Q = 10281) ∨
    (D = 6403 ∧ Q = 10946) ∨
    (D = 6792 ∧ Q = 11611) ∨
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 14751 ∧ Q = 25217) ∨
    (D = 15140 ∧ Q = 25882) ∨
    (D = 15529 ∧ Q = 26547) ∨
    (D = 15918 ∧ Q = 27212) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify92 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h
  · exfalso
    have hV : 115528 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 115528 * 3 ^ 8951 ≤ 2 ^ (5236 + 8951) * (2 * 115528 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5236 + 8951)) (B := 3 ^ 8951)
      (V := 328 + 1152 * k) (v0 := 115528) (by norm_num) hV
      (pow_pos (by norm_num) 8951) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exfalso
    have hV : 115528 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 115528 * 3 ^ 24552 ≤ 2 ^ (14362 + 24552) * (2 * 115528 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (14362 + 24552)) (B := 3 ^ 24552)
      (V := 328 + 1152 * k) (v0 := 115528) (by norm_num) hV
      (pow_pos (by norm_num) 24552) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 111, D <= 16800: 14 strata survive. -/
theorem classify111 {k D Q : ℕ} (hk1 : 111 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 6014 ∧ Q = 10281) ∨
    (D = 6403 ∧ Q = 10946) ∨
    (D = 6792 ∧ Q = 11611) ∨
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 15140 ∧ Q = 25882) ∨
    (D = 15529 ∧ Q = 26547) ∨
    (D = 15918 ∧ Q = 27212) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify100 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h
  · exfalso
    have hV : 128200 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 128200 * 3 ^ 9616 ≤ 2 ^ (5625 + 9616) * (2 * 128200 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5625 + 9616)) (B := 3 ^ 9616)
      (V := 328 + 1152 * k) (v0 := 128200) (by norm_num) hV
      (pow_pos (by norm_num) 9616) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exfalso
    have hV : 128200 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 128200 * 3 ^ 25217 ≤ 2 ^ (14751 + 25217) * (2 * 128200 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (14751 + 25217)) (B := 3 ^ 25217)
      (V := 328 + 1152 * k) (v0 := 128200) (by norm_num) hV
      (pow_pos (by norm_num) 25217) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 124, D <= 16800: 12 strata survive. -/
theorem classify124 {k D Q : ℕ} (hk1 : 124 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 6403 ∧ Q = 10946) ∨
    (D = 6792 ∧ Q = 11611) ∨
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 15529 ∧ Q = 26547) ∨
    (D = 15918 ∧ Q = 27212) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify111 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h
  · exfalso
    have hV : 143176 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 143176 * 3 ^ 10281 ≤ 2 ^ (6014 + 10281) * (2 * 143176 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6014 + 10281)) (B := 3 ^ 10281)
      (V := 328 + 1152 * k) (v0 := 143176) (by norm_num) hV
      (pow_pos (by norm_num) 10281) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exfalso
    have hV : 143176 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 143176 * 3 ^ 25882 ≤ 2 ^ (15140 + 25882) * (2 * 143176 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15140 + 25882)) (B := 3 ^ 25882)
      (V := 328 + 1152 * k) (v0 := 143176) (by norm_num) hV
      (pow_pos (by norm_num) 25882) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 141, D <= 16800: 10 strata survive. -/
theorem classify141 {k D Q : ℕ} (hk1 : 141 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 6792 ∧ Q = 11611) ∨
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 15918 ∧ Q = 27212) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify124 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h
  · exfalso
    have hV : 162760 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 162760 * 3 ^ 10946 ≤ 2 ^ (6403 + 10946) * (2 * 162760 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6403 + 10946)) (B := 3 ^ 10946)
      (V := 328 + 1152 * k) (v0 := 162760) (by norm_num) hV
      (pow_pos (by norm_num) 10946) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exfalso
    have hV : 162760 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 162760 * 3 ^ 26547 ≤ 2 ^ (15529 + 26547) * (2 * 162760 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15529 + 26547)) (B := 3 ^ 26547)
      (V := 328 + 1152 * k) (v0 := 162760) (by norm_num) hV
      (pow_pos (by norm_num) 26547) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 163, D <= 16800: 8 strata survive. -/
theorem classify163 {k D Q : ℕ} (hk1 : 163 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 7181 ∧ Q = 12276) ∨
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 16307 ∧ Q = 27877) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify141 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h
  · exfalso
    have hV : 188104 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 188104 * 3 ^ 11611 ≤ 2 ^ (6792 + 11611) * (2 * 188104 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6792 + 11611)) (B := 3 ^ 11611)
      (V := 328 + 1152 * k) (v0 := 188104) (by norm_num) hV
      (pow_pos (by norm_num) 11611) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exfalso
    have hV : 188104 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 188104 * 3 ^ 27212 ≤ 2 ^ (15918 + 27212) * (2 * 188104 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15918 + 27212)) (B := 3 ^ 27212)
      (V := 328 + 1152 * k) (v0 := 188104) (by norm_num) hV
      (pow_pos (by norm_num) 27212) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 193, D <= 16800: 6 strata survive. -/
theorem classify193 {k D Q : ℕ} (hk1 : 193 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 16696 ∧ Q = 28542) := by
  rcases classify163 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | ⟨rfl, rfl⟩ | h
  · exfalso
    have hV : 222664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 222664 * 3 ^ 12276 ≤ 2 ^ (7181 + 12276) * (2 * 222664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7181 + 12276)) (B := 3 ^ 12276)
      (V := 328 + 1152 * k) (v0 := 222664) (by norm_num) hV
      (pow_pos (by norm_num) 12276) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exfalso
    have hV : 222664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 222664 * 3 ^ 27877 ≤ 2 ^ (16307 + 27877) * (2 * 222664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16307 + 27877)) (B := 3 ^ 27877)
      (V := 328 + 1152 * k) (v0 := 222664) (by norm_num) hV
      (pow_pos (by norm_num) 27877) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 237, D <= 16800: 4 strata survive. -/
theorem classify237 {k D Q : ℕ} (hk1 : 237 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) := by
  rcases classify193 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | ⟨rfl, rfl⟩
  · exfalso
    have hV : 273352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 273352 * 3 ^ 12941 ≤ 2 ^ (7570 + 12941) * (2 * 273352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7570 + 12941)) (B := 3 ^ 12941)
      (V := 328 + 1152 * k) (v0 := 273352) (by norm_num) hV
      (pow_pos (by norm_num) 12941) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ((h))))
  · exfalso
    have hV : 273352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 273352 * 3 ^ 28542 ≤ 2 ^ (16696 + 28542) * (2 * 273352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16696 + 28542)) (B := 3 ^ 28542)
      (V := 328 + 1152 * k) (v0 := 273352) (by norm_num) hV
      (pow_pos (by norm_num) 28542) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 306, D <= 16800: 3 strata survive. -/
theorem classify306 {k D Q : ℕ} (hk1 : 306 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) := by
  rcases classify237 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h
  · exfalso
    have hV : 352840 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 352840 * 3 ^ 13606 ≤ 2 ^ (7959 + 13606) * (2 * 352840 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7959 + 13606)) (B := 3 ^ 13606)
      (V := 328 + 1152 * k) (v0 := 352840) (by norm_num) hV
      (pow_pos (by norm_num) 13606) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((h)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 432, D <= 16800: 2 strata survive. -/
theorem classify432 {k D Q : ℕ} (hk1 : 432 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) := by
  rcases classify306 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h
  · exfalso
    have hV : 497992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 497992 * 3 ^ 14271 ≤ 2 ^ (8348 + 14271) * (2 * 497992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8348 + 14271)) (B := 3 ^ 14271)
      (V := 328 + 1152 * k) (v0 := 497992) (by norm_num) hV
      (pow_pos (by norm_num) 14271) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exact Or.inr ((h))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 737, D <= 16800: 1 strata survive. -/
theorem classify737 {k D Q : ℕ} (hk1 : 737 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 9126 ∧ Q = 15601) := by
  rcases classify432 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h
  · exfalso
    have hV : 849352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 849352 * 3 ^ 14936 ≤ 2 ^ (8737 + 14936) * (2 * 849352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8737 + 14936)) (B := 3 ^ 14936)
      (V := 328 + 1152 * k) (v0 := 849352) (by norm_num) hV
      (pow_pos (by norm_num) 14936) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 2505, D <= 16800: window empty. Sharp: (9126, 15601) passes k=2504. -/
theorem empty2505 {k D Q : ℕ} (hk1 : 2505 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 16800)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) : False := by
  obtain ⟨rfl, rfl⟩ := classify737 (by omega) hD1 hD2 h1 h2
  have hV : 2886088 ≤ 328 + 1152 * k := by omega
  have hcert : 2 * 2886088 * 3 ^ 15601 ≤ 2 ^ (9126 + 15601) * (2 * 2886088 - 105) := by
    decide
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (9126 + 15601))
    (B := 3 ^ 15601) (V := 328 + 1152 * k) (v0 := 2886088) (by norm_num) hV
    (pow_pos (by norm_num) 15601) h2
  exact lt_irrefl _ (lt_of_lt_of_le key hcert)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp236 :
    3 ^ 12941 < 2 ^ (7570 + 12941) ∧
    2 ^ (7570 + 12941) * (2 * (328 + 1152 * 236) - 105)
      < 2 * (328 + 1152 * 236) * 3 ^ 12941 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp305 :
    3 ^ 13606 < 2 ^ (7959 + 13606) ∧
    2 ^ (7959 + 13606) * (2 * (328 + 1152 * 305) - 105)
      < 2 * (328 + 1152 * 305) * 3 ^ 13606 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp431 :
    3 ^ 14271 < 2 ^ (8348 + 14271) ∧
    2 ^ (8348 + 14271) * (2 * (328 + 1152 * 431) - 105)
      < 2 * (328 + 1152 * 431) * 3 ^ 14271 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp736 :
    3 ^ 14936 < 2 ^ (8737 + 14936) ∧
    2 ^ (8737 + 14936) * (2 * (328 + 1152 * 736) - 105)
      < 2 * (328 + 1152 * 736) * 3 ^ 14936 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp2504 :
    3 ^ 15601 < 2 ^ (9126 + 15601) ∧
    2 ^ (9126 + 15601) * (2 * (328 + 1152 * 2504) - 105)
      < 2 * (328 + 1152 * 2504) * 3 ^ 15601 := by
  decide

end AlphaStrata16800
