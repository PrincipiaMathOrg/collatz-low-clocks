import Mathlib
import Collatz.Community.Ledger.AlphaStrataThresholds
import Collatz.Community.Ledger.AlphaStrata21600

/-! Alpha strata D<=22800 (lean-c; companion to AlphaStrata21600,
AlphaStrataThresholds). Exact integer arithmetic only.
Word/Below/DP identification NOT claimed; alpha_f NOT established.
Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrata22800

/-- Certificate candidate: 306D/179, corrected by +1 at the 3595 D in
[1, 22800] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  if D ≤ 21600 then AlphaStrata21600.cand D
  else 306 * D / 179 +
    (if [21601, 21604, 21608, 21611, 21615, 21618, 21622, 21625, 21629, 21632, 21635, 21639, 21642, 21646, 21649, 21653, 21656, 21660, 21663, 21666, 21670, 21673, 21677, 21680, 21684, 21687, 21690, 21691, 21694, 21697, 21701, 21704, 21708, 21711, 21715, 21718, 21721, 21722, 21725, 21728, 21732, 21735, 21739, 21742, 21746, 21749, 21752, 21756, 21759, 21763, 21766, 21770, 21773, 21777, 21780, 21783, 21787, 21790, 21794, 21797, 21801, 21804, 21808, 21811, 21814, 21818, 21821, 21825, 21828, 21832, 21835, 21839, 21842, 21845, 21849, 21852, 21856, 21859, 21863, 21866, 21869, 21870, 21873, 21876, 21880, 21883, 21887, 21890, 21894, 21897, 21900, 21901, 21904, 21907, 21911, 21914, 21918, 21921, 21925, 21928, 21931, 21932, 21935, 21938, 21942, 21945, 21949, 21952, 21956, 21959, 21962, 21966, 21969, 21973, 21976, 21980, 21983, 21987, 21990, 21993, 21997, 22000, 22004, 22007, 22011, 22014, 22018, 22021, 22024, 22028, 22031, 22035, 22038, 22042, 22045, 22048, 22049, 22052, 22055, 22059, 22062, 22066, 22069, 22073, 22076, 22079, 22080, 22083, 22086, 22090, 22093, 22097, 22100, 22104, 22107, 22110, 22111, 22114, 22117, 22121, 22124, 22128, 22131, 22135, 22138, 22141, 22145, 22148, 22152, 22155, 22159, 22162, 22166, 22169, 22172, 22176, 22179, 22183, 22186, 22190, 22193, 22197, 22200, 22203, 22207, 22210, 22214, 22217, 22221, 22224, 22227, 22228, 22231, 22234, 22238, 22241, 22245, 22248, 22252, 22255, 22258, 22259, 22262, 22265, 22269, 22272, 22276, 22279, 22283, 22286, 22289, 22290, 22293, 22296, 22300, 22303, 22307, 22310, 22314, 22317, 22320, 22321, 22324, 22327, 22331, 22334, 22338, 22341, 22345, 22348, 22351, 22355, 22358, 22362, 22365, 22369, 22372, 22376, 22379, 22382, 22386, 22389, 22393, 22396, 22400, 22403, 22406, 22407, 22410, 22413, 22417, 22420, 22424, 22427, 22431, 22434, 22437, 22438, 22441, 22444, 22448, 22451, 22455, 22458, 22462, 22465, 22468, 22469, 22472, 22475, 22479, 22482, 22486, 22489, 22493, 22496, 22499, 22500, 22503, 22506, 22510, 22513, 22517, 22520, 22524, 22527, 22530, 22534, 22537, 22541, 22544, 22548, 22551, 22555, 22558, 22561, 22565, 22568, 22572, 22575, 22579, 22582, 22585, 22586, 22589, 22592, 22596, 22599, 22603, 22606, 22610, 22613, 22616, 22617, 22620, 22623, 22627, 22630, 22634, 22637, 22641, 22644, 22647, 22648, 22651, 22654, 22658, 22661, 22665, 22668, 22672, 22675, 22678, 22679, 22682, 22685, 22689, 22692, 22696, 22699, 22703, 22706, 22709, 22710, 22713, 22716, 22720, 22723, 22727, 22730, 22734, 22737, 22740, 22744, 22747, 22751, 22754, 22758, 22761, 22764, 22765, 22768, 22771, 22775, 22778, 22782, 22785, 22789, 22792, 22795, 22796, 22799].contains D then 1 else 0)























































set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert54 : ∀ D ∈ Finset.Icc 21601 22000,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert55 : ∀ D ∈ Finset.Icc 22001 22400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert56 : ∀ D ∈ Finset.Icc 22401 22800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert22800 : ∀ D ∈ Finset.Icc 1 22800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  intro D hD
  rw [Finset.mem_Icc] at hD
  by_cases hle : D ≤ 21600
  · obtain ⟨h1, h2, hpass⟩ := AlphaStrata21600.cert21600 D
      (Finset.mem_Icc.mpr ⟨hD.1, hle⟩)
    have hcand : cand D = AlphaStrata21600.cand D := by
      simp [cand, hle]
    rw [hcand]
    refine ⟨h1, h2, ?_⟩
    rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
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
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [eq_self_iff_true, true_or, or_true]
    · simp only [hfail, or_true]
  · have hnew : 3 ^ cand D < 2 ^ (D + cand D) ∧
        2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
        (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨ D = 20765 ∨ D = 21154 ∨ D = 21543 ∨ D = 21932 ∨ D = 22321 ∨ D = 22710 ∨
          69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
      by_cases h0 : D ≤ 22000
      · exact cert54 D (Finset.mem_Icc.mpr ⟨by omega, h0⟩)
      · by_cases h1 : D ≤ 22400
        · exact cert55 D (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
        · exact cert56 D (Finset.mem_Icc.mpr ⟨by omega, hD.2⟩)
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
theorem cand21932 : cand 21932 = 37493 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand22321 : cand 22321 = 38158 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cand22710 : cand 22710 = 38823 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 30, D <= 22800: 80 strata survive. -/
theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
    (D = 22710 ∧ Q = 38823) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert22800 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D :=
    AlphaStrataThresholds.q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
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
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · repeat (first | exact Or.inl ⟨rfl, by rw [hQ]; decide⟩ | exact ⟨rfl, by rw [hQ]; decide⟩ | apply Or.inr)
  · rw [← hQ] at hfail
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 39, D <= 22800: 64 strata survive. -/
theorem classify39 {k D Q : ℕ} (hk1 : 39 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
    (D = 22710 ∧ Q = 38823) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 84, D <= 22800: 24 strata survive. -/
theorem classify84 {k D Q : ℕ} (hk1 : 84 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 92, D <= 22800: 22 strata survive. -/
theorem classify92 {k D Q : ℕ} (hk1 : 92 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 100, D <= 22800: 20 strata survive. -/
theorem classify100 {k D Q : ℕ} (hk1 : 100 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 111, D <= 22800: 18 strata survive. -/
theorem classify111 {k D Q : ℕ} (hk1 : 111 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 124, D <= 22800: 16 strata survive. -/
theorem classify124 {k D Q : ℕ} (hk1 : 124 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 141, D <= 22800: 14 strata survive. -/
theorem classify141 {k D Q : ℕ} (hk1 : 141 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 163, D <= 22800: 12 strata survive. -/
theorem classify163 {k D Q : ℕ} (hk1 : 163 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 193, D <= 22800: 10 strata survive. -/
theorem classify193 {k D Q : ℕ} (hk1 : 193 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 237, D <= 22800: 8 strata survive. -/
theorem classify237 {k D Q : ℕ} (hk1 : 237 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 306, D <= 22800: 6 strata survive. -/
theorem classify306 {k D Q : ℕ} (hk1 : 306 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 432, D <= 22800: 4 strata survive. -/
theorem classify432 {k D Q : ℕ} (hk1 : 432 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 737, D <= 22800: 2 strata survive. -/
theorem classify737 {k D Q : ℕ} (hk1 : 737 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 1253, D <= 22800: 1 strata survive. -/
theorem classify1253 {k D Q : ℕ} (hk1 : 1253 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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
/-- k >= 2505, D <= 22800: window empty. Sharp: (9126, 15601) passes k=2504. -/
theorem empty2505 {k D Q : ℕ} (hk1 : 2505 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 22800)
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

end AlphaStrata22800
