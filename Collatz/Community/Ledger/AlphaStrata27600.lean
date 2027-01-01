import Mathlib
import Collatz.Community.Ledger.AlphaStrataThresholds
import Collatz.Community.Ledger.AlphaStrata26400
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
set_option synthInstance.maxSize 4096

/-! Alpha strata D<=27600 (lean-c; companion to AlphaStrata26400,
AlphaStrataThresholds). Exact integer arithmetic only.
Word/Below/DP identification NOT claimed; alpha_f NOT established.
Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrata27600



/-- Certificate candidate: 306D/179, corrected by +1 at the 5287 D in
[1, 27600] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  if D ≤ 26400 then AlphaStrata26400.cand D
  else 306 * D / 179 +
    (if [26403, 26406, 26407, 26410, 26413, 26414, 26417, 26420, 26424, 26427, 26431, 26434, 26437, 26438, 26441, 26444, 26445, 26448, 26451, 26455, 26458, 26462, 26465, 26468, 26469, 26472, 26475, 26476, 26479, 26482, 26486, 26489, 26493, 26496, 26499, 26500, 26503, 26506, 26507, 26510, 26513, 26517, 26520, 26523, 26524, 26527, 26530, 26531, 26534, 26537, 26538, 26541, 26544, 26548, 26551, 26554, 26555, 26558, 26561, 26562, 26565, 26568, 26569, 26572, 26575, 26579, 26582, 26585, 26586, 26589, 26592, 26593, 26596, 26599, 26600, 26603, 26606, 26610, 26613, 26616, 26617, 26620, 26623, 26624, 26627, 26630, 26634, 26637, 26641, 26644, 26647, 26648, 26651, 26654, 26655, 26658, 26661, 26665, 26668, 26672, 26675, 26678, 26679, 26682, 26685, 26686, 26689, 26692, 26696, 26699, 26702, 26703, 26706, 26709, 26710, 26713, 26716, 26717, 26720, 26723, 26727, 26730, 26733, 26734, 26737, 26740, 26741, 26744, 26747, 26748, 26751, 26754, 26758, 26761, 26764, 26765, 26768, 26771, 26772, 26775, 26778, 26779, 26782, 26785, 26789, 26792, 26795, 26796, 26799, 26802, 26803, 26806, 26809, 26813, 26816, 26820, 26823, 26826, 26827, 26830, 26833, 26834, 26837, 26840, 26844, 26847, 26851, 26854, 26857, 26858, 26861, 26864, 26865, 26868, 26871, 26875, 26878, 26881, 26882, 26885, 26888, 26889, 26892, 26895, 26896, 26899, 26902, 26906, 26909, 26912, 26913, 26916, 26919, 26920, 26923, 26926, 26927, 26930, 26933, 26937, 26940, 26943, 26944, 26947, 26950, 26951, 26954, 26957, 26958, 26961, 26964, 26968, 26971, 26974, 26975, 26978, 26981, 26982, 26985, 26988, 26989, 26992, 26995, 26999, 27002, 27005, 27006, 27009, 27012, 27013, 27016, 27019, 27023, 27026, 27030, 27033, 27036, 27037, 27040, 27043, 27044, 27047, 27050, 27054, 27057, 27060, 27061, 27064, 27067, 27068, 27071, 27074, 27075, 27078, 27081, 27085, 27088, 27091, 27092, 27095, 27098, 27099, 27102, 27105, 27106, 27109, 27112, 27116, 27119, 27122, 27123, 27126, 27129, 27130, 27133, 27136, 27137, 27140, 27143, 27147, 27150, 27153, 27154, 27157, 27160, 27161, 27164, 27167, 27168, 27171, 27174, 27178, 27181, 27184, 27185, 27188, 27191, 27192, 27195, 27198, 27202, 27205, 27209, 27212, 27215, 27216, 27219, 27222, 27223, 27226, 27229, 27233, 27236, 27239, 27240, 27243, 27246, 27247, 27250, 27253, 27254, 27257, 27260, 27264, 27267, 27270, 27271, 27274, 27277, 27278, 27281, 27284, 27285, 27288, 27291, 27295, 27298, 27301, 27302, 27305, 27308, 27309, 27312, 27315, 27316, 27319, 27322, 27326, 27329, 27332, 27333, 27336, 27339, 27340, 27343, 27346, 27347, 27350, 27353, 27357, 27360, 27363, 27364, 27367, 27370, 27371, 27374, 27377, 27378, 27381, 27384, 27388, 27391, 27394, 27395, 27398, 27401, 27402, 27405, 27408, 27412, 27415, 27418, 27419, 27422, 27425, 27426, 27429, 27432, 27433, 27436, 27439, 27443, 27446, 27449, 27450, 27453, 27456, 27457, 27460, 27463, 27464, 27467, 27470, 27474, 27477, 27480, 27481, 27484, 27487, 27488, 27491, 27494, 27495, 27498, 27501, 27505, 27508, 27511, 27512, 27515, 27518, 27519, 27522, 27525, 27526, 27529, 27532, 27536, 27539, 27542, 27543, 27546, 27549, 27550, 27553, 27556, 27557, 27560, 27563, 27567, 27570, 27573, 27574, 27577, 27580, 27581, 27584, 27587, 27591, 27594, 27597, 27598].contains D then 1 else 0)



































































theorem cert66 : ∀ D ∈ Finset.Icc 26401 26800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨ D = 23099 ∨ D = 23488 ∨ D = 23877 ∨ D = 24056 ∨ D = 24266 ∨ D = 24445 ∨ D = 24655 ∨ D = 24834 ∨ D = 25044 ∨ D = 25223 ∨ D = 25433 ∨ D = 25612 ∨ D = 25822 ∨ D = 26001 ∨ D = 26211 ∨ D = 26390 ∨ D = 26600 ∨ D = 26779 ∨ D = 26989 ∨ D = 27168 ∨ D = 27378 ∨ D = 27557 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert67 : ∀ D ∈ Finset.Icc 26801 27200,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨ D = 23099 ∨ D = 23488 ∨ D = 23877 ∨ D = 24056 ∨ D = 24266 ∨ D = 24445 ∨ D = 24655 ∨ D = 24834 ∨ D = 25044 ∨ D = 25223 ∨ D = 25433 ∨ D = 25612 ∨ D = 25822 ∨ D = 26001 ∨ D = 26211 ∨ D = 26390 ∨ D = 26600 ∨ D = 26779 ∨ D = 26989 ∨ D = 27168 ∨ D = 27378 ∨ D = 27557 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert68 : ∀ D ∈ Finset.Icc 27201 27600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨ D = 23099 ∨ D = 23488 ∨ D = 23877 ∨ D = 24056 ∨ D = 24266 ∨ D = 24445 ∨ D = 24655 ∨ D = 24834 ∨ D = 25044 ∨ D = 25223 ∨ D = 25433 ∨ D = 25612 ∨ D = 25822 ∨ D = 26001 ∨ D = 26211 ∨ D = 26390 ∨ D = 26600 ∨ D = 26779 ∨ D = 26989 ∨ D = 27168 ∨ D = 27378 ∨ D = 27557 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert27600 : ∀ D ∈ Finset.Icc 1 27600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨ D = 23099 ∨ D = 23488 ∨ D = 23877 ∨ D = 24056 ∨ D = 24266 ∨ D = 24445 ∨ D = 24655 ∨ D = 24834 ∨ D = 25044 ∨ D = 25223 ∨ D = 25433 ∨ D = 25612 ∨ D = 25822 ∨ D = 26001 ∨ D = 26211 ∨ D = 26390 ∨ D = 26600 ∨ D = 26779 ∨ D = 26989 ∨ D = 27168 ∨ D = 27378 ∨ D = 27557 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  intro D hD
  rw [Finset.mem_Icc] at hD
  by_cases hle : D ≤ 26400
  · obtain ⟨h1, h2, hpass⟩ := AlphaStrata26400.cert26400 D
      (Finset.mem_Icc.mpr ⟨hD.1, hle⟩)
    have hcand : cand D = AlphaStrata26400.cand D := by
      simp [cand, hle]
    rw [hcand]
    refine ⟨h1, h2, ?_⟩
    rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail <;>
      first | simp only [eq_self_iff_true, true_or, or_true] | simp only [hfail, or_true]
  · have hnew : 3 ^ cand D < 2 ^ (D + cand D) ∧
        2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
        (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨ D = 23099 ∨ D = 23488 ∨ D = 23877 ∨ D = 24056 ∨ D = 24266 ∨ D = 24445 ∨ D = 24655 ∨ D = 24834 ∨ D = 25044 ∨ D = 25223 ∨ D = 25433 ∨ D = 25612 ∨ D = 25822 ∨ D = 26001 ∨ D = 26211 ∨ D = 26390 ∨ D = 26600 ∨ D = 26779 ∨ D = 26989 ∨ D = 27168 ∨ D = 27378 ∨ D = 27557 ∨
          69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
      by_cases h0 : D ≤ 26800
      · exact cert66 D (Finset.mem_Icc.mpr ⟨by omega, h0⟩)
      · by_cases h1 : D ≤ 27200
        · exact cert67 D (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
        · exact cert68 D (Finset.mem_Icc.mpr ⟨by omega, hD.2⟩)
    exact hnew

theorem cand179 : cand 179 = 306 := by decide

theorem cand568 : cand 568 = 971 := by decide

theorem cand957 : cand 957 = 1636 := by decide

theorem cand1346 : cand 1346 = 2301 := by decide

theorem cand1735 : cand 1735 = 2966 := by decide

theorem cand2124 : cand 2124 = 3631 := by decide

theorem cand2513 : cand 2513 = 4296 := by decide

theorem cand2902 : cand 2902 = 4961 := by decide

theorem cand3291 : cand 3291 = 5626 := by decide

theorem cand3680 : cand 3680 = 6291 := by decide

theorem cand4069 : cand 4069 = 6956 := by decide

theorem cand4458 : cand 4458 = 7621 := by decide

theorem cand4847 : cand 4847 = 8286 := by decide

theorem cand5236 : cand 5236 = 8951 := by decide

theorem cand5415 : cand 5415 = 9257 := by decide

theorem cand5625 : cand 5625 = 9616 := by decide

theorem cand5804 : cand 5804 = 9922 := by decide

theorem cand6014 : cand 6014 = 10281 := by decide

theorem cand6193 : cand 6193 = 10587 := by decide

theorem cand6403 : cand 6403 = 10946 := by decide

theorem cand6582 : cand 6582 = 11252 := by decide

theorem cand6792 : cand 6792 = 11611 := by decide

theorem cand6971 : cand 6971 = 11917 := by decide

theorem cand7181 : cand 7181 = 12276 := by decide

theorem cand7360 : cand 7360 = 12582 := by decide

theorem cand7570 : cand 7570 = 12941 := by decide

theorem cand7749 : cand 7749 = 13247 := by decide

theorem cand7959 : cand 7959 = 13606 := by decide

theorem cand8138 : cand 8138 = 13912 := by decide

theorem cand8348 : cand 8348 = 14271 := by decide

theorem cand8527 : cand 8527 = 14577 := by decide

theorem cand8737 : cand 8737 = 14936 := by decide

theorem cand8916 : cand 8916 = 15242 := by decide

theorem cand9126 : cand 9126 = 15601 := by decide

theorem cand9305 : cand 9305 = 15907 := by decide

theorem cand9694 : cand 9694 = 16572 := by decide

theorem cand10083 : cand 10083 = 17237 := by decide

theorem cand10472 : cand 10472 = 17902 := by decide

theorem cand10861 : cand 10861 = 18567 := by decide

theorem cand11250 : cand 11250 = 19232 := by decide

theorem cand11639 : cand 11639 = 19897 := by decide

theorem cand12028 : cand 12028 = 20562 := by decide

theorem cand12417 : cand 12417 = 21227 := by decide

theorem cand12806 : cand 12806 = 21892 := by decide

theorem cand13195 : cand 13195 = 22557 := by decide

theorem cand13584 : cand 13584 = 23222 := by decide

theorem cand13973 : cand 13973 = 23887 := by decide

theorem cand14362 : cand 14362 = 24552 := by decide

theorem cand14541 : cand 14541 = 24858 := by decide

theorem cand14751 : cand 14751 = 25217 := by decide

theorem cand14930 : cand 14930 = 25523 := by decide

theorem cand15140 : cand 15140 = 25882 := by decide

theorem cand15319 : cand 15319 = 26188 := by decide

theorem cand15529 : cand 15529 = 26547 := by decide

theorem cand15708 : cand 15708 = 26853 := by decide

theorem cand15918 : cand 15918 = 27212 := by decide

theorem cand16097 : cand 16097 = 27518 := by decide

theorem cand16307 : cand 16307 = 27877 := by decide

theorem cand16486 : cand 16486 = 28183 := by decide

theorem cand16696 : cand 16696 = 28542 := by decide

theorem cand16875 : cand 16875 = 28848 := by decide

theorem cand17085 : cand 17085 = 29207 := by decide

theorem cand17264 : cand 17264 = 29513 := by decide

theorem cand17474 : cand 17474 = 29872 := by decide

theorem cand17653 : cand 17653 = 30178 := by decide

theorem cand17863 : cand 17863 = 30537 := by decide

theorem cand18042 : cand 18042 = 30843 := by decide

theorem cand18252 : cand 18252 = 31202 := by decide

theorem cand18431 : cand 18431 = 31508 := by decide

theorem cand18820 : cand 18820 = 32173 := by decide

theorem cand19209 : cand 19209 = 32838 := by decide

theorem cand19598 : cand 19598 = 33503 := by decide

theorem cand19987 : cand 19987 = 34168 := by decide

theorem cand20376 : cand 20376 = 34833 := by decide

theorem cand20765 : cand 20765 = 35498 := by decide

theorem cand21154 : cand 21154 = 36163 := by decide

theorem cand21543 : cand 21543 = 36828 := by decide

theorem cand21932 : cand 21932 = 37493 := by decide

theorem cand22321 : cand 22321 = 38158 := by decide

theorem cand22710 : cand 22710 = 38823 := by decide

theorem cand23099 : cand 23099 = 39488 := by decide

theorem cand23488 : cand 23488 = 40153 := by decide

theorem cand23877 : cand 23877 = 40818 := by decide

theorem cand24056 : cand 24056 = 41124 := by decide

theorem cand24266 : cand 24266 = 41483 := by decide

theorem cand24445 : cand 24445 = 41789 := by decide

theorem cand24655 : cand 24655 = 42148 := by decide

theorem cand24834 : cand 24834 = 42454 := by decide

theorem cand25044 : cand 25044 = 42813 := by decide

theorem cand25223 : cand 25223 = 43119 := by decide

theorem cand25433 : cand 25433 = 43478 := by decide

theorem cand25612 : cand 25612 = 43784 := by decide

theorem cand25822 : cand 25822 = 44143 := by decide

theorem cand26001 : cand 26001 = 44449 := by decide

theorem cand26211 : cand 26211 = 44808 := by decide

theorem cand26390 : cand 26390 = 45114 := by decide

theorem cand26600 : cand 26600 = 45473 := by decide

theorem cand26779 : cand 26779 = 45779 := by decide

theorem cand26989 : cand 26989 = 46138 := by decide

theorem cand27168 : cand 27168 = 46444 := by decide

theorem cand27378 : cand 27378 = 46803 := by decide

theorem cand27557 : cand 27557 = 47109 := by decide

theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 16875 ∧ Q = 28848) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17264 ∧ Q = 29513) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17653 ∧ Q = 30178) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18042 ∧ Q = 30843) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 18431 ∧ Q = 31508) ∨
    (D = 18820 ∧ Q = 32173) ∨
    (D = 19209 ∧ Q = 32838) ∨
    (D = 19598 ∧ Q = 33503) ∨
    (D = 19987 ∧ Q = 34168) ∨
    (D = 20376 ∧ Q = 34833) ∨
    (D = 20765 ∧ Q = 35498) ∨
    (D = 21154 ∧ Q = 36163) ∨
    (D = 21543 ∧ Q = 36828) ∨
    (D = 21932 ∧ Q = 37493) ∨
    (D = 22321 ∧ Q = 38158) ∨
    (D = 22710 ∧ Q = 38823) ∨
    (D = 23099 ∧ Q = 39488) ∨
    (D = 23488 ∧ Q = 40153) ∨
    (D = 23877 ∧ Q = 40818) ∨
    (D = 24056 ∧ Q = 41124) ∨
    (D = 24266 ∧ Q = 41483) ∨
    (D = 24445 ∧ Q = 41789) ∨
    (D = 24655 ∧ Q = 42148) ∨
    (D = 24834 ∧ Q = 42454) ∨
    (D = 25044 ∧ Q = 42813) ∨
    (D = 25223 ∧ Q = 43119) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25612 ∧ Q = 43784) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26001 ∧ Q = 44449) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26390 ∧ Q = 45114) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26779 ∧ Q = 45779) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27168 ∧ Q = 46444) ∨
    (D = 27378 ∧ Q = 46803) ∨
    (D = 27557 ∧ Q = 47109) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert27600 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D :=
    AlphaStrataThresholds.q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail <;>
    first | (rw [← hQ] at hfail; omega) | repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)

theorem classify39 {k D Q : ℕ} (hk1 : 39 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17653 ∧ Q = 30178) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18042 ∧ Q = 30843) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 18431 ∧ Q = 31508) ∨
    (D = 18820 ∧ Q = 32173) ∨
    (D = 19209 ∧ Q = 32838) ∨
    (D = 19598 ∧ Q = 33503) ∨
    (D = 19987 ∧ Q = 34168) ∨
    (D = 20376 ∧ Q = 34833) ∨
    (D = 20765 ∧ Q = 35498) ∨
    (D = 21154 ∧ Q = 36163) ∨
    (D = 21543 ∧ Q = 36828) ∨
    (D = 21932 ∧ Q = 37493) ∨
    (D = 22321 ∧ Q = 38158) ∨
    (D = 22710 ∧ Q = 38823) ∨
    (D = 23099 ∧ Q = 39488) ∨
    (D = 23488 ∧ Q = 40153) ∨
    (D = 23877 ∧ Q = 40818) ∨
    (D = 24266 ∧ Q = 41483) ∨
    (D = 24655 ∧ Q = 42148) ∨
    (D = 25044 ∧ Q = 42813) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27168 ∧ Q = 46444) ∨
    (D = 27378 ∧ Q = 46803) ∨
    (D = 27557 ∧ Q = 47109) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 9257 ≤ 2 ^ (5415 + 9257) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5415 + 9257)) (B := 3 ^ 9257)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 9257) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 9922 ≤ 2 ^ (5804 + 9922) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5804 + 9922)) (B := 3 ^ 9922)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 9922) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 10587 ≤ 2 ^ (6193 + 10587) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6193 + 10587)) (B := 3 ^ 10587)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 10587) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 11252 ≤ 2 ^ (6582 + 11252) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6582 + 11252)) (B := 3 ^ 11252)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 11252) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 11917 ≤ 2 ^ (6971 + 11917) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6971 + 11917)) (B := 3 ^ 11917)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 11917) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 12582 ≤ 2 ^ (7360 + 12582) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7360 + 12582)) (B := 3 ^ 12582)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 12582) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 13247 ≤ 2 ^ (7749 + 13247) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7749 + 13247)) (B := 3 ^ 13247)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 13247) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 13912 ≤ 2 ^ (8138 + 13912) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8138 + 13912)) (B := 3 ^ 13912)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 13912) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 24858 ≤ 2 ^ (14541 + 24858) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (14541 + 24858)) (B := 3 ^ 24858)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 24858) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 25523 ≤ 2 ^ (14930 + 25523) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (14930 + 25523)) (B := 3 ^ 25523)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 25523) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 26188 ≤ 2 ^ (15319 + 26188) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15319 + 26188)) (B := 3 ^ 26188)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 26188) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 26853 ≤ 2 ^ (15708 + 26853) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15708 + 26853)) (B := 3 ^ 26853)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 26853) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 27518 ≤ 2 ^ (16097 + 27518) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16097 + 27518)) (B := 3 ^ 27518)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 27518) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 28183 ≤ 2 ^ (16486 + 28183) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16486 + 28183)) (B := 3 ^ 28183)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 28183) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 28848 ≤ 2 ^ (16875 + 28848) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16875 + 28848)) (B := 3 ^ 28848)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 28848) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 29513 ≤ 2 ^ (17264 + 29513) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (17264 + 29513)) (B := 3 ^ 29513)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 29513) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 41124 ≤ 2 ^ (24056 + 41124) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (24056 + 41124)) (B := 3 ^ 41124)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 41124) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 41789 ≤ 2 ^ (24445 + 41789) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (24445 + 41789)) (B := 3 ^ 41789)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 41789) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 42454 ≤ 2 ^ (24834 + 42454) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (24834 + 42454)) (B := 3 ^ 42454)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 42454) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 43119 ≤ 2 ^ (25223 + 43119) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (25223 + 43119)) (B := 3 ^ 43119)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 43119) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 43784 ≤ 2 ^ (25612 + 43784) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (25612 + 43784)) (B := 3 ^ 43784)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 43784) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 44449 ≤ 2 ^ (26001 + 44449) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (26001 + 44449)) (B := 3 ^ 44449)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 44449) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 45114 ≤ 2 ^ (26390 + 45114) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (26390 + 45114)) (B := 3 ^ 45114)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 45114) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 45256 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 45256 * 3 ^ 45779 ≤ 2 ^ (26779 + 45779) * (2 * 45256 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (26779 + 45779)) (B := 3 ^ 45779)
      (V := 328 + 1152 * k) (v0 := 45256) (by norm_num) hV
      (pow_pos (by norm_num) 45779) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify84 {k D Q : ℕ} (hk1 : 84 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 23099 ∧ Q = 39488) ∨
    (D = 23488 ∧ Q = 40153) ∨
    (D = 23877 ∧ Q = 40818) ∨
    (D = 24266 ∧ Q = 41483) ∨
    (D = 24655 ∧ Q = 42148) ∨
    (D = 25044 ∧ Q = 42813) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify39 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩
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
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 14577 ≤ 2 ^ (8527 + 14577) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8527 + 14577)) (B := 3 ^ 14577)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 14577) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 15242 ≤ 2 ^ (8916 + 15242) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8916 + 15242)) (B := 3 ^ 15242)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 15242) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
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
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 30178 ≤ 2 ^ (17653 + 30178) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (17653 + 30178)) (B := 3 ^ 30178)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 30178) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 30843 ≤ 2 ^ (18042 + 30843) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (18042 + 30843)) (B := 3 ^ 30843)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 30843) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 31508 ≤ 2 ^ (18431 + 31508) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (18431 + 31508)) (B := 3 ^ 31508)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 31508) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 32173 ≤ 2 ^ (18820 + 32173) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (18820 + 32173)) (B := 3 ^ 32173)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 32173) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 32838 ≤ 2 ^ (19209 + 32838) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (19209 + 32838)) (B := 3 ^ 32838)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 32838) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 33503 ≤ 2 ^ (19598 + 33503) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (19598 + 33503)) (B := 3 ^ 33503)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 33503) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 34168 ≤ 2 ^ (19987 + 34168) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (19987 + 34168)) (B := 3 ^ 34168)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 34168) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 34833 ≤ 2 ^ (20376 + 34833) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (20376 + 34833)) (B := 3 ^ 34833)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 34833) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 35498 ≤ 2 ^ (20765 + 35498) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (20765 + 35498)) (B := 3 ^ 35498)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 35498) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 36163 ≤ 2 ^ (21154 + 36163) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (21154 + 36163)) (B := 3 ^ 36163)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 36163) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 36828 ≤ 2 ^ (21543 + 36828) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (21543 + 36828)) (B := 3 ^ 36828)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 36828) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 37493 ≤ 2 ^ (21932 + 37493) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (21932 + 37493)) (B := 3 ^ 37493)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 37493) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 38158 ≤ 2 ^ (22321 + 38158) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (22321 + 38158)) (B := 3 ^ 38158)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 38158) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 38823 ≤ 2 ^ (22710 + 38823) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (22710 + 38823)) (B := 3 ^ 38823)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 38823) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 46444 ≤ 2 ^ (27168 + 46444) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (27168 + 46444)) (B := 3 ^ 46444)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 46444) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 47109 ≤ 2 ^ (27557 + 47109) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (27557 + 47109)) (B := 3 ^ 47109)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 47109) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)

theorem classify92 {k D Q : ℕ} (hk1 : 92 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 23488 ∧ Q = 40153) ∨
    (D = 23877 ∧ Q = 40818) ∨
    (D = 24266 ∧ Q = 41483) ∨
    (D = 24655 ∧ Q = 42148) ∨
    (D = 25044 ∧ Q = 42813) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify84 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    have hV : 106312 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 106312 * 3 ^ 8286 ≤ 2 ^ (4847 + 8286) * (2 * 106312 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (4847 + 8286)) (B := 3 ^ 8286)
      (V := 328 + 1152 * k) (v0 := 106312) (by norm_num) hV
      (pow_pos (by norm_num) 8286) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 106312 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 106312 * 3 ^ 23887 ≤ 2 ^ (13973 + 23887) * (2 * 106312 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (13973 + 23887)) (B := 3 ^ 23887)
      (V := 328 + 1152 * k) (v0 := 106312) (by norm_num) hV
      (pow_pos (by norm_num) 23887) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 106312 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 106312 * 3 ^ 39488 ≤ 2 ^ (23099 + 39488) * (2 * 106312 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (23099 + 39488)) (B := 3 ^ 39488)
      (V := 328 + 1152 * k) (v0 := 106312) (by norm_num) hV
      (pow_pos (by norm_num) 39488) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify100 {k D Q : ℕ} (hk1 : 100 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 23877 ∧ Q = 40818) ∨
    (D = 24266 ∧ Q = 41483) ∨
    (D = 24655 ∧ Q = 42148) ∨
    (D = 25044 ∧ Q = 42813) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify92 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h
  · exfalso
    have hV : 115528 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 115528 * 3 ^ 8951 ≤ 2 ^ (5236 + 8951) * (2 * 115528 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5236 + 8951)) (B := 3 ^ 8951)
      (V := 328 + 1152 * k) (v0 := 115528) (by norm_num) hV
      (pow_pos (by norm_num) 8951) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 115528 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 115528 * 3 ^ 24552 ≤ 2 ^ (14362 + 24552) * (2 * 115528 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (14362 + 24552)) (B := 3 ^ 24552)
      (V := 328 + 1152 * k) (v0 := 115528) (by norm_num) hV
      (pow_pos (by norm_num) 24552) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 115528 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 115528 * 3 ^ 40153 ≤ 2 ^ (23488 + 40153) * (2 * 115528 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (23488 + 40153)) (B := 3 ^ 40153)
      (V := 328 + 1152 * k) (v0 := 115528) (by norm_num) hV
      (pow_pos (by norm_num) 40153) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify111 {k D Q : ℕ} (hk1 : 111 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 24266 ∧ Q = 41483) ∨
    (D = 24655 ∧ Q = 42148) ∨
    (D = 25044 ∧ Q = 42813) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify100 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h
  · exfalso
    have hV : 128200 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 128200 * 3 ^ 9616 ≤ 2 ^ (5625 + 9616) * (2 * 128200 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5625 + 9616)) (B := 3 ^ 9616)
      (V := 328 + 1152 * k) (v0 := 128200) (by norm_num) hV
      (pow_pos (by norm_num) 9616) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 128200 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 128200 * 3 ^ 25217 ≤ 2 ^ (14751 + 25217) * (2 * 128200 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (14751 + 25217)) (B := 3 ^ 25217)
      (V := 328 + 1152 * k) (v0 := 128200) (by norm_num) hV
      (pow_pos (by norm_num) 25217) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 128200 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 128200 * 3 ^ 40818 ≤ 2 ^ (23877 + 40818) * (2 * 128200 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (23877 + 40818)) (B := 3 ^ 40818)
      (V := 328 + 1152 * k) (v0 := 128200) (by norm_num) hV
      (pow_pos (by norm_num) 40818) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify124 {k D Q : ℕ} (hk1 : 124 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 24655 ∧ Q = 42148) ∨
    (D = 25044 ∧ Q = 42813) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify111 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h
  · exfalso
    have hV : 143176 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 143176 * 3 ^ 10281 ≤ 2 ^ (6014 + 10281) * (2 * 143176 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6014 + 10281)) (B := 3 ^ 10281)
      (V := 328 + 1152 * k) (v0 := 143176) (by norm_num) hV
      (pow_pos (by norm_num) 10281) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 143176 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 143176 * 3 ^ 25882 ≤ 2 ^ (15140 + 25882) * (2 * 143176 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15140 + 25882)) (B := 3 ^ 25882)
      (V := 328 + 1152 * k) (v0 := 143176) (by norm_num) hV
      (pow_pos (by norm_num) 25882) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 143176 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 143176 * 3 ^ 41483 ≤ 2 ^ (24266 + 41483) * (2 * 143176 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (24266 + 41483)) (B := 3 ^ 41483)
      (V := 328 + 1152 * k) (v0 := 143176) (by norm_num) hV
      (pow_pos (by norm_num) 41483) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify141 {k D Q : ℕ} (hk1 : 141 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 25044 ∧ Q = 42813) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify124 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h
  · exfalso
    have hV : 162760 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 162760 * 3 ^ 10946 ≤ 2 ^ (6403 + 10946) * (2 * 162760 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6403 + 10946)) (B := 3 ^ 10946)
      (V := 328 + 1152 * k) (v0 := 162760) (by norm_num) hV
      (pow_pos (by norm_num) 10946) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 162760 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 162760 * 3 ^ 26547 ≤ 2 ^ (15529 + 26547) * (2 * 162760 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15529 + 26547)) (B := 3 ^ 26547)
      (V := 328 + 1152 * k) (v0 := 162760) (by norm_num) hV
      (pow_pos (by norm_num) 26547) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 162760 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 162760 * 3 ^ 42148 ≤ 2 ^ (24655 + 42148) * (2 * 162760 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (24655 + 42148)) (B := 3 ^ 42148)
      (V := 328 + 1152 * k) (v0 := 162760) (by norm_num) hV
      (pow_pos (by norm_num) 42148) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify163 {k D Q : ℕ} (hk1 : 163 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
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
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 25433 ∧ Q = 43478) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify141 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h
  · exfalso
    have hV : 188104 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 188104 * 3 ^ 11611 ≤ 2 ^ (6792 + 11611) * (2 * 188104 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (6792 + 11611)) (B := 3 ^ 11611)
      (V := 328 + 1152 * k) (v0 := 188104) (by norm_num) hV
      (pow_pos (by norm_num) 11611) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 188104 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 188104 * 3 ^ 27212 ≤ 2 ^ (15918 + 27212) * (2 * 188104 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (15918 + 27212)) (B := 3 ^ 27212)
      (V := 328 + 1152 * k) (v0 := 188104) (by norm_num) hV
      (pow_pos (by norm_num) 27212) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 188104 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 188104 * 3 ^ 42813 ≤ 2 ^ (25044 + 42813) * (2 * 188104 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (25044 + 42813)) (B := 3 ^ 42813)
      (V := 328 + 1152 * k) (v0 := 188104) (by norm_num) hV
      (pow_pos (by norm_num) 42813) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify193 {k D Q : ℕ} (hk1 : 193 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 7570 ∧ Q = 12941) ∨
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 16696 ∧ Q = 28542) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 25822 ∧ Q = 44143) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify163 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h
  · exfalso
    have hV : 222664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 222664 * 3 ^ 12276 ≤ 2 ^ (7181 + 12276) * (2 * 222664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7181 + 12276)) (B := 3 ^ 12276)
      (V := 328 + 1152 * k) (v0 := 222664) (by norm_num) hV
      (pow_pos (by norm_num) 12276) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 222664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 222664 * 3 ^ 27877 ≤ 2 ^ (16307 + 27877) * (2 * 222664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16307 + 27877)) (B := 3 ^ 27877)
      (V := 328 + 1152 * k) (v0 := 222664) (by norm_num) hV
      (pow_pos (by norm_num) 27877) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 222664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 222664 * 3 ^ 43478 ≤ 2 ^ (25433 + 43478) * (2 * 222664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (25433 + 43478)) (B := 3 ^ 43478)
      (V := 328 + 1152 * k) (v0 := 222664) (by norm_num) hV
      (pow_pos (by norm_num) 43478) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify237 {k D Q : ℕ} (hk1 : 237 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 7959 ∧ Q = 13606) ∨
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 17085 ∧ Q = 29207) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 26211 ∧ Q = 44808) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify193 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h
  · exfalso
    have hV : 273352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 273352 * 3 ^ 12941 ≤ 2 ^ (7570 + 12941) * (2 * 273352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7570 + 12941)) (B := 3 ^ 12941)
      (V := 328 + 1152 * k) (v0 := 273352) (by norm_num) hV
      (pow_pos (by norm_num) 12941) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 273352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 273352 * 3 ^ 28542 ≤ 2 ^ (16696 + 28542) * (2 * 273352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (16696 + 28542)) (B := 3 ^ 28542)
      (V := 328 + 1152 * k) (v0 := 273352) (by norm_num) hV
      (pow_pos (by norm_num) 28542) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 273352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 273352 * 3 ^ 44143 ≤ 2 ^ (25822 + 44143) * (2 * 273352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (25822 + 44143)) (B := 3 ^ 44143)
      (V := 328 + 1152 * k) (v0 := 273352) (by norm_num) hV
      (pow_pos (by norm_num) 44143) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify306 {k D Q : ℕ} (hk1 : 306 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 26600 ∧ Q = 45473) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify237 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | ⟨rfl, rfl⟩ | h | h | h | ⟨rfl, rfl⟩ | h | h | h
  · exfalso
    have hV : 352840 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 352840 * 3 ^ 13606 ≤ 2 ^ (7959 + 13606) * (2 * 352840 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (7959 + 13606)) (B := 3 ^ 13606)
      (V := 328 + 1152 * k) (v0 := 352840) (by norm_num) hV
      (pow_pos (by norm_num) 13606) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 352840 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 352840 * 3 ^ 29207 ≤ 2 ^ (17085 + 29207) * (2 * 352840 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (17085 + 29207)) (B := 3 ^ 29207)
      (V := 328 + 1152 * k) (v0 := 352840) (by norm_num) hV
      (pow_pos (by norm_num) 29207) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 352840 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 352840 * 3 ^ 44808 ≤ 2 ^ (26211 + 44808) * (2 * 352840 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (26211 + 44808)) (B := 3 ^ 44808)
      (V := 328 + 1152 * k) (v0 := 352840) (by norm_num) hV
      (pow_pos (by norm_num) 44808) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify432 {k D Q : ℕ} (hk1 : 432 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 26989 ∧ Q = 46138) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify306 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | ⟨rfl, rfl⟩ | h | h | ⟨rfl, rfl⟩ | h | h
  · exfalso
    have hV : 497992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 497992 * 3 ^ 14271 ≤ 2 ^ (8348 + 14271) * (2 * 497992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8348 + 14271)) (B := 3 ^ 14271)
      (V := 328 + 1152 * k) (v0 := 497992) (by norm_num) hV
      (pow_pos (by norm_num) 14271) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 497992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 497992 * 3 ^ 29872 ≤ 2 ^ (17474 + 29872) * (2 * 497992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (17474 + 29872)) (B := 3 ^ 29872)
      (V := 328 + 1152 * k) (v0 := 497992) (by norm_num) hV
      (pow_pos (by norm_num) 29872) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 497992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 497992 * 3 ^ 45473 ≤ 2 ^ (26600 + 45473) * (2 * 497992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (26600 + 45473)) (B := 3 ^ 45473)
      (V := 328 + 1152 * k) (v0 := 497992) (by norm_num) hV
      (pow_pos (by norm_num) 45473) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify737 {k D Q : ℕ} (hk1 : 737 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 9126 ∧ Q = 15601) ∨
    (D = 18252 ∧ Q = 31202) ∨
    (D = 27378 ∧ Q = 46803) := by
  rcases classify432 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h
  · exfalso
    have hV : 849352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 849352 * 3 ^ 14936 ≤ 2 ^ (8737 + 14936) * (2 * 849352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (8737 + 14936)) (B := 3 ^ 14936)
      (V := 328 + 1152 * k) (v0 := 849352) (by norm_num) hV
      (pow_pos (by norm_num) 14936) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 849352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 849352 * 3 ^ 30537 ≤ 2 ^ (17863 + 30537) * (2 * 849352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (17863 + 30537)) (B := 3 ^ 30537)
      (V := 328 + 1152 * k) (v0 := 849352) (by norm_num) hV
      (pow_pos (by norm_num) 30537) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 849352 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 849352 * 3 ^ 46138 ≤ 2 ^ (26989 + 46138) * (2 * 849352 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (26989 + 46138)) (B := 3 ^ 46138)
      (V := 328 + 1152 * k) (v0 := 849352) (by norm_num) hV
      (pow_pos (by norm_num) 46138) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)

theorem classify1253 {k D Q : ℕ} (hk1 : 1253 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 9126 ∧ Q = 15601) := by
  rcases classify737 (by omega) hD1 hD2 h1 h2 with
    h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 1443784 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 1443784 * 3 ^ 31202 ≤ 2 ^ (18252 + 31202) * (2 * 1443784 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (18252 + 31202)) (B := 3 ^ 31202)
      (V := 328 + 1152 * k) (v0 := 1443784) (by norm_num) hV
      (pow_pos (by norm_num) 31202) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 1443784 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 1443784 * 3 ^ 46803 ≤ 2 ^ (27378 + 46803) * (2 * 1443784 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (27378 + 46803)) (B := 3 ^ 46803)
      (V := 328 + 1152 * k) (v0 := 1443784) (by norm_num) hV
      (pow_pos (by norm_num) 46803) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)

theorem empty2505 {k D Q : ℕ} (hk1 : 2505 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 27600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) : False := by
  obtain ⟨rfl, rfl⟩ := classify1253 (by omega) hD1 hD2 h1 h2
  have hV : 2886088 ≤ 328 + 1152 * k := by omega
  have hcert : 2 * 2886088 * 3 ^ 15601 ≤ 2 ^ (9126 + 15601) * (2 * 2886088 - 105) := by
    decide
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (9126 + 15601))
    (B := 3 ^ 15601) (V := 328 + 1152 * k) (v0 := 2886088) (by norm_num) hV
    (pow_pos (by norm_num) 15601) h2
  exact lt_irrefl _ (lt_of_lt_of_le key hcert)

theorem sharp236 :
    3 ^ 12941 < 2 ^ (7570 + 12941) ∧
    2 ^ (7570 + 12941) * (2 * (328 + 1152 * 236) - 105)
      < 2 * (328 + 1152 * 236) * 3 ^ 12941 := by
  decide

theorem sharp305 :
    3 ^ 13606 < 2 ^ (7959 + 13606) ∧
    2 ^ (7959 + 13606) * (2 * (328 + 1152 * 305) - 105)
      < 2 * (328 + 1152 * 305) * 3 ^ 13606 := by
  decide

theorem sharp431 :
    3 ^ 14271 < 2 ^ (8348 + 14271) ∧
    2 ^ (8348 + 14271) * (2 * (328 + 1152 * 431) - 105)
      < 2 * (328 + 1152 * 431) * 3 ^ 14271 := by
  decide

theorem sharp736 :
    3 ^ 14936 < 2 ^ (8737 + 14936) ∧
    2 ^ (8737 + 14936) * (2 * (328 + 1152 * 736) - 105)
      < 2 * (328 + 1152 * 736) * 3 ^ 14936 := by
  decide

theorem sharp2504 :
    3 ^ 15601 < 2 ^ (9126 + 15601) ∧
    2 ^ (9126 + 15601) * (2 * (328 + 1152 * 2504) - 105)
      < 2 * (328 + 1152 * 2504) * 3 ^ 15601 := by
  decide

theorem sharp1252 :
    3 ^ 31202 < 2 ^ (18252 + 31202) ∧
    2 ^ (18252 + 31202) * (2 * (328 + 1152 * 1252) - 105)
      < 2 * (328 + 1152 * 1252) * 3 ^ 31202 := by
  decide

end AlphaStrata27600
