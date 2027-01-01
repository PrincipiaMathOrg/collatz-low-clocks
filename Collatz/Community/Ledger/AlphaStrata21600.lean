import Mathlib
import Collatz.Community.Ledger.AlphaStrataThresholds
import Collatz.Community.Ledger.AlphaStrata20400

/-! Alpha strata D<=21600 (lean-c; companion to AlphaStrata20400,
AlphaStrataThresholds). Exact integer arithmetic only.
Word/Below/DP identification NOT claimed; alpha_f NOT established.
Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrata21600

/-- Certificate candidate: 306D/179, corrected by +1 at the 3223 D in
[1, 21600] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  if D ≤ 20400 then AlphaStrata20400.cand D
  else 306 * D / 179 +
    (if [20403, 20410, 20413, 20417, 20420, 20424, 20427, 20431, 20434, 20437, 20441, 20444, 20448, 20451, 20455, 20458, 20462, 20465, 20468, 20472, 20475, 20479, 20482, 20486, 20489, 20493, 20496, 20499, 20503, 20506, 20510, 20513, 20517, 20520, 20524, 20527, 20530, 20534, 20537, 20541, 20544, 20548, 20551, 20555, 20558, 20561, 20565, 20568, 20572, 20575, 20579, 20582, 20589, 20592, 20596, 20599, 20603, 20606, 20610, 20613, 20616, 20620, 20623, 20627, 20630, 20634, 20637, 20641, 20644, 20647, 20651, 20654, 20658, 20661, 20665, 20668, 20672, 20675, 20678, 20682, 20685, 20689, 20692, 20696, 20699, 20703, 20706, 20709, 20713, 20716, 20720, 20723, 20727, 20730, 20734, 20737, 20740, 20744, 20747, 20751, 20754, 20758, 20761, 20765, 20768, 20771, 20775, 20778, 20782, 20785, 20789, 20792, 20795, 20799, 20802, 20806, 20809, 20813, 20816, 20820, 20823, 20826, 20830, 20833, 20837, 20840, 20844, 20847, 20851, 20854, 20857, 20861, 20864, 20868, 20871, 20875, 20878, 20882, 20885, 20888, 20892, 20895, 20899, 20902, 20906, 20909, 20913, 20916, 20919, 20923, 20926, 20930, 20933, 20937, 20940, 20944, 20947, 20950, 20954, 20957, 20961, 20964, 20968, 20971, 20974, 20978, 20981, 20985, 20988, 20992, 20995, 20999, 21002, 21005, 21009, 21012, 21016, 21019, 21023, 21026, 21030, 21033, 21036, 21040, 21043, 21047, 21050, 21054, 21057, 21061, 21064, 21067, 21071, 21074, 21078, 21081, 21085, 21088, 21092, 21095, 21098, 21102, 21105, 21109, 21112, 21116, 21119, 21123, 21126, 21129, 21133, 21136, 21140, 21143, 21147, 21150, 21153, 21154, 21157, 21160, 21164, 21167, 21171, 21174, 21178, 21181, 21184, 21188, 21191, 21195, 21198, 21202, 21205, 21209, 21212, 21215, 21219, 21222, 21226, 21229, 21233, 21236, 21240, 21243, 21246, 21250, 21253, 21257, 21260, 21264, 21267, 21271, 21274, 21277, 21281, 21284, 21288, 21291, 21295, 21298, 21302, 21305, 21308, 21312, 21315, 21319, 21322, 21326, 21329, 21332, 21333, 21336, 21339, 21343, 21346, 21350, 21353, 21357, 21360, 21363, 21367, 21370, 21374, 21377, 21381, 21384, 21388, 21391, 21394, 21398, 21401, 21405, 21408, 21412, 21415, 21419, 21422, 21425, 21429, 21432, 21436, 21439, 21443, 21446, 21450, 21453, 21456, 21460, 21463, 21467, 21470, 21474, 21477, 21481, 21484, 21487, 21491, 21494, 21498, 21501, 21505, 21508, 21511, 21512, 21515, 21518, 21522, 21525, 21529, 21532, 21536, 21539, 21542, 21543, 21546, 21549, 21553, 21556, 21560, 21563, 21567, 21570, 21573, 21577, 21580, 21584, 21587, 21591, 21594, 21598].contains D then 1 else 0)




















































set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert51 : ∀ D ∈ Finset.Icc 20401 20800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert52 : ∀ D ∈ Finset.Icc 20801 21200,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert53 : ∀ D ∈ Finset.Icc 21201 21600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert21600 : ∀ D ∈ Finset.Icc 1 21600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  intro D hD
  rw [Finset.mem_Icc] at hD
  by_cases hle : D ≤ 20400
  · obtain ⟨h1, h2, hpass⟩ := AlphaStrata20400.cert20400 D
      (Finset.mem_Icc.mpr ⟨hD.1, hle⟩)
    have hcand : cand D = AlphaStrata20400.cand D := by
      simp [cand, hle]
    rw [hcand]
    refine ⟨h1, h2, ?_⟩
    rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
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
        (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨
          69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
      by_cases h0 : D ≤ 20800
      · exact cert51 D (Finset.mem_Icc.mpr ⟨by omega, h0⟩)
      · by_cases h1 : D ≤ 21200
        · exact cert52 D (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
        · exact cert53 D (Finset.mem_Icc.mpr ⟨by omega, hD.2⟩)
    exact hnew

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand179 : cand 179 = 306 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand568 : cand 568 = 971 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand957 : cand 957 = 1636 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand1346 : cand 1346 = 2301 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand1735 : cand 1735 = 2966 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand2124 : cand 2124 = 3631 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand2513 : cand 2513 = 4296 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand2902 : cand 2902 = 4961 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand3291 : cand 3291 = 5626 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand3680 : cand 3680 = 6291 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand4069 : cand 4069 = 6956 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand4458 : cand 4458 = 7621 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand4847 : cand 4847 = 8286 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand5236 : cand 5236 = 8951 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand5415 : cand 5415 = 9257 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand5625 : cand 5625 = 9616 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand5804 : cand 5804 = 9922 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand6014 : cand 6014 = 10281 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand6193 : cand 6193 = 10587 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand6403 : cand 6403 = 10946 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand6582 : cand 6582 = 11252 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand6792 : cand 6792 = 11611 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand6971 : cand 6971 = 11917 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand7181 : cand 7181 = 12276 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand7360 : cand 7360 = 12582 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand7570 : cand 7570 = 12941 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand7749 : cand 7749 = 13247 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand7959 : cand 7959 = 13606 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand8138 : cand 8138 = 13912 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand8348 : cand 8348 = 14271 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand8527 : cand 8527 = 14577 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand8737 : cand 8737 = 14936 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand8916 : cand 8916 = 15242 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand9126 : cand 9126 = 15601 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand9305 : cand 9305 = 15907 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand9694 : cand 9694 = 16572 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand10083 : cand 10083 = 17237 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand10472 : cand 10472 = 17902 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand10861 : cand 10861 = 18567 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand11250 : cand 11250 = 19232 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand11639 : cand 11639 = 19897 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand12028 : cand 12028 = 20562 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand12417 : cand 12417 = 21227 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand12806 : cand 12806 = 21892 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand13195 : cand 13195 = 22557 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand13584 : cand 13584 = 23222 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand13973 : cand 13973 = 23887 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand14362 : cand 14362 = 24552 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand14541 : cand 14541 = 24858 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand14751 : cand 14751 = 25217 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand14930 : cand 14930 = 25523 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand15140 : cand 15140 = 25882 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand15319 : cand 15319 = 26188 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand15529 : cand 15529 = 26547 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand15708 : cand 15708 = 26853 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand15918 : cand 15918 = 27212 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand16097 : cand 16097 = 27518 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand16307 : cand 16307 = 27877 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand16486 : cand 16486 = 28183 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand16696 : cand 16696 = 28542 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand16875 : cand 16875 = 28848 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand17085 : cand 17085 = 29207 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand17264 : cand 17264 = 29513 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand17474 : cand 17474 = 29872 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand17653 : cand 17653 = 30178 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand17863 : cand 17863 = 30537 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand18042 : cand 18042 = 30843 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand18252 : cand 18252 = 31202 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand18431 : cand 18431 = 31508 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand18820 : cand 18820 = 32173 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand19209 : cand 19209 = 32838 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand19598 : cand 19598 = 33503 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand19987 : cand 19987 = 34168 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand20376 : cand 20376 = 34833 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand20765 : cand 20765 = 35498 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand21154 : cand 21154 = 36163 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand21543 : cand 21543 = 36828 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 30, D <= 21600: 77 strata survive. -/
theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 21543 ∧ Q = 36828) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert21600 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D :=
    AlphaStrataThresholds.q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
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
/-- k >= 39, D <= 21600: 61 strata survive. -/
theorem classify39 {k D Q : ℕ} (hk1 : 39 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 21543 ∧ Q = 36828) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 84, D <= 21600: 24 strata survive. -/
theorem classify84 {k D Q : ℕ} (hk1 : 84 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify39 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 92, D <= 21600: 22 strata survive. -/
theorem classify92 {k D Q : ℕ} (hk1 : 92 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify84 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 100, D <= 21600: 20 strata survive. -/
theorem classify100 {k D Q : ℕ} (hk1 : 100 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify92 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 111, D <= 21600: 18 strata survive. -/
theorem classify111 {k D Q : ℕ} (hk1 : 111 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify100 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 124, D <= 21600: 16 strata survive. -/
theorem classify124 {k D Q : ℕ} (hk1 : 124 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify111 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 141, D <= 21600: 14 strata survive. -/
theorem classify141 {k D Q : ℕ} (hk1 : 141 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify124 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 163, D <= 21600: 12 strata survive. -/
theorem classify163 {k D Q : ℕ} (hk1 : 163 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify141 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 193, D <= 21600: 10 strata survive. -/
theorem classify193 {k D Q : ℕ} (hk1 : 193 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify163 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 237, D <= 21600: 8 strata survive. -/
theorem classify237 {k D Q : ℕ} (hk1 : 237 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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
    (D = 18252 ∧ Q = 31202) := by
  rcases classify193 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | ⟨rfl, rfl⟩ | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 306, D <= 21600: 6 strata survive. -/
theorem classify306 {k D Q : ℕ} (hk1 : 306 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 8348 ∧ Q = 14271) ∨
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 17474 ∧ Q = 29872) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) := by
  rcases classify237 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | ⟨rfl, rfl⟩ | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 432, D <= 21600: 4 strata survive. -/
theorem classify432 {k D Q : ℕ} (hk1 : 432 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 8737 ∧ Q = 14936) ∨
    (D = 9126 ∧ Q = 15601) ∨
    (D = 17863 ∧ Q = 30537) ∨
    (D = 18252 ∧ Q = 31202) := by
  rcases classify306 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | ⟨rfl, rfl⟩ | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 737, D <= 21600: 2 strata survive. -/
theorem classify737 {k D Q : ℕ} (hk1 : 737 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 9126 ∧ Q = 15601) ∨
    (D = 18252 ∧ Q = 31202) := by
  rcases classify432 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 1253, D <= 21600: 1 strata survive. -/
theorem classify1253 {k D Q : ℕ} (hk1 : 1253 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 9126 ∧ Q = 15601) := by
  rcases classify737 (by omega) hD1 hD2 h1 h2 with
    h | ⟨rfl, rfl⟩
  · repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · exfalso
    have hV : 1443784 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 1443784 * 3 ^ 31202 ≤ 2 ^ (18252 + 31202) * (2 * 1443784 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (18252 + 31202)) (B := 3 ^ 31202)
      (V := 328 + 1152 * k) (v0 := 1443784) (by norm_num) hV
      (pow_pos (by norm_num) 31202) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 2505, D <= 21600: window empty. Sharp: (9126, 15601) passes k=2504. -/
theorem empty2505 {k D Q : ℕ} (hk1 : 2505 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 21600)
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp1252 :
    3 ^ 31202 < 2 ^ (18252 + 31202) ∧
    2 ^ (18252 + 31202) * (2 * (328 + 1152 * 1252) - 105)
      < 2 * (328 + 1152 * 1252) * 3 ^ 31202 := by
  decide

end AlphaStrata21600
