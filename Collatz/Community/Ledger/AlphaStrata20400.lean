import Mathlib
import Collatz.Community.Ledger.AlphaStrataThresholds
import Collatz.Community.Ledger.AlphaStrata19200

/-! Alpha strata D<=20400 (lean-c; companion to AlphaStrata19200,
AlphaStrataThresholds). Exact integer arithmetic only.
Word/Below/DP identification NOT claimed; alpha_f NOT established.
Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrata20400

/-- Certificate candidate: 306D/179, corrected by +1 at the 2873 D in
[1, 20400] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  if D ≤ 19200 then AlphaStrata19200.cand D
  else 306 * D / 179 +
    (if [19202, 19205, 19209, 19212, 19215, 19219, 19222, 19226, 19229, 19233, 19236, 19243, 19246, 19250, 19253, 19257, 19260, 19264, 19267, 19274, 19277, 19281, 19284, 19288, 19291, 19295, 19298, 19305, 19308, 19312, 19315, 19319, 19322, 19326, 19329, 19336, 19339, 19343, 19346, 19350, 19353, 19357, 19360, 19363, 19367, 19370, 19374, 19377, 19381, 19384, 19388, 19391, 19394, 19398, 19401, 19405, 19408, 19412, 19415, 19422, 19425, 19429, 19432, 19436, 19439, 19443, 19446, 19453, 19456, 19460, 19463, 19467, 19470, 19474, 19477, 19484, 19487, 19491, 19494, 19498, 19501, 19505, 19508, 19515, 19518, 19522, 19525, 19529, 19532, 19536, 19539, 19542, 19546, 19549, 19553, 19556, 19560, 19563, 19567, 19570, 19573, 19577, 19580, 19584, 19587, 19591, 19594, 19598, 19601, 19604, 19608, 19611, 19615, 19618, 19622, 19625, 19632, 19635, 19639, 19642, 19646, 19649, 19653, 19656, 19663, 19666, 19670, 19673, 19677, 19680, 19684, 19687, 19694, 19697, 19701, 19704, 19708, 19711, 19715, 19718, 19721, 19725, 19728, 19732, 19735, 19739, 19742, 19746, 19749, 19752, 19756, 19759, 19763, 19766, 19770, 19773, 19777, 19780, 19783, 19787, 19790, 19794, 19797, 19801, 19804, 19811, 19814, 19818, 19821, 19825, 19828, 19832, 19835, 19842, 19845, 19849, 19852, 19856, 19859, 19863, 19866, 19873, 19876, 19880, 19883, 19887, 19890, 19894, 19897, 19900, 19904, 19907, 19911, 19914, 19918, 19921, 19925, 19928, 19931, 19935, 19938, 19942, 19945, 19949, 19952, 19956, 19959, 19962, 19966, 19969, 19973, 19976, 19980, 19983, 19987, 19990, 19993, 19997, 20000, 20004, 20007, 20011, 20014, 20021, 20024, 20028, 20031, 20035, 20038, 20042, 20045, 20052, 20055, 20059, 20062, 20066, 20069, 20073, 20076, 20079, 20083, 20086, 20090, 20093, 20097, 20100, 20104, 20107, 20110, 20114, 20117, 20121, 20124, 20128, 20131, 20135, 20138, 20141, 20145, 20148, 20152, 20155, 20159, 20162, 20166, 20169, 20172, 20176, 20179, 20183, 20186, 20190, 20193, 20200, 20203, 20207, 20210, 20214, 20217, 20221, 20224, 20231, 20234, 20238, 20241, 20245, 20248, 20252, 20255, 20258, 20262, 20265, 20269, 20272, 20276, 20279, 20283, 20286, 20289, 20293, 20296, 20300, 20303, 20307, 20310, 20314, 20317, 20320, 20324, 20327, 20331, 20334, 20338, 20341, 20345, 20348, 20351, 20355, 20358, 20362, 20365, 20369, 20372, 20376, 20379, 20382, 20386, 20389, 20393, 20396, 20400].contains D then 1 else 0)

















































set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert48 : ∀ D ∈ Finset.Icc 19201 19600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert49 : ∀ D ∈ Finset.Icc 19601 20000,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
set_option synthInstance.maxSize 4096 in
theorem cert50 : ∀ D ∈ Finset.Icc 20001 20400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert20400 : ∀ D ∈ Finset.Icc 1 20400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  intro D hD
  rw [Finset.mem_Icc] at hD
  by_cases hle : D ≤ 19200
  · obtain ⟨h1, h2, hpass⟩ := AlphaStrata19200.cert19200 D
      (Finset.mem_Icc.mpr ⟨hD.1, hle⟩)
    have hcand : cand D = AlphaStrata19200.cand D := by
      simp [cand, hle]
    rw [hcand]
    refine ⟨h1, h2, ?_⟩
    rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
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
        (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨ D = 6014 ∨ D = 6193 ∨ D = 6403 ∨ D = 6582 ∨ D = 6792 ∨ D = 6971 ∨ D = 7181 ∨ D = 7360 ∨ D = 7570 ∨ D = 7749 ∨ D = 7959 ∨ D = 8138 ∨ D = 8348 ∨ D = 8527 ∨ D = 8737 ∨ D = 8916 ∨ D = 9126 ∨ D = 9305 ∨ D = 9694 ∨ D = 10083 ∨ D = 10472 ∨ D = 10861 ∨ D = 11250 ∨ D = 11639 ∨ D = 12028 ∨ D = 12417 ∨ D = 12806 ∨ D = 13195 ∨ D = 13584 ∨ D = 13973 ∨ D = 14362 ∨ D = 14541 ∨ D = 14751 ∨ D = 14930 ∨ D = 15140 ∨ D = 15319 ∨ D = 15529 ∨ D = 15708 ∨ D = 15918 ∨ D = 16097 ∨ D = 16307 ∨ D = 16486 ∨ D = 16696 ∨ D = 16875 ∨ D = 17085 ∨ D = 17264 ∨ D = 17474 ∨ D = 17653 ∨ D = 17863 ∨ D = 18042 ∨ D = 18252 ∨ D = 18431 ∨ D = 18820 ∨ D = 19209 ∨ D = 19598 ∨ D = 19987 ∨ D = 20376 ∨
          69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
      by_cases h0 : D ≤ 19600
      · exact cert48 D (Finset.mem_Icc.mpr ⟨by omega, h0⟩)
      · by_cases h1 : D ≤ 20000
        · exact cert49 D (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
        · exact cert50 D (Finset.mem_Icc.mpr ⟨by omega, hD.2⟩)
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
set_option exponentiation.threshold 20000 in
/-- k >= 30, D <= 20400: 74 strata survive. -/
theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
    (D = 20376 ∧ Q = 34833) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert20400 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D :=
    AlphaStrataThresholds.q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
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
/-- k >= 39, D <= 20400: 58 strata survive. -/
theorem classify39 {k D Q : ℕ} (hk1 : 39 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
    (D = 20376 ∧ Q = 34833) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 84, D <= 20400: 24 strata survive. -/
theorem classify84 {k D Q : ℕ} (hk1 : 84 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 92, D <= 20400: 22 strata survive. -/
theorem classify92 {k D Q : ℕ} (hk1 : 92 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 100, D <= 20400: 20 strata survive. -/
theorem classify100 {k D Q : ℕ} (hk1 : 100 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 111, D <= 20400: 18 strata survive. -/
theorem classify111 {k D Q : ℕ} (hk1 : 111 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 124, D <= 20400: 16 strata survive. -/
theorem classify124 {k D Q : ℕ} (hk1 : 124 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 141, D <= 20400: 14 strata survive. -/
theorem classify141 {k D Q : ℕ} (hk1 : 141 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 163, D <= 20400: 12 strata survive. -/
theorem classify163 {k D Q : ℕ} (hk1 : 163 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 193, D <= 20400: 10 strata survive. -/
theorem classify193 {k D Q : ℕ} (hk1 : 193 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 237, D <= 20400: 8 strata survive. -/
theorem classify237 {k D Q : ℕ} (hk1 : 237 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 306, D <= 20400: 6 strata survive. -/
theorem classify306 {k D Q : ℕ} (hk1 : 306 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 432, D <= 20400: 4 strata survive. -/
theorem classify432 {k D Q : ℕ} (hk1 : 432 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 737, D <= 20400: 2 strata survive. -/
theorem classify737 {k D Q : ℕ} (hk1 : 737 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 1253, D <= 20400: 1 strata survive. -/
theorem classify1253 {k D Q : ℕ} (hk1 : 1253 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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
/-- k >= 2505, D <= 20400: window empty. Sharp: (9126, 15601) passes k=2504. -/
theorem empty2505 {k D Q : ℕ} (hk1 : 2505 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 20400)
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

end AlphaStrata20400
