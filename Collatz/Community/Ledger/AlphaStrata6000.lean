import Mathlib
import Collatz.Community.Ledger.AlphaStrataThresholds

/-! Alpha strata D<=6000 (lean-c; companion to AlphaStrata4800,
AlphaStrataThresholds). Exact integer arithmetic only.
Word/Below/DP identification NOT claimed; alpha_f NOT established.
Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrata6000

/-- Certificate candidate: 306D/179, corrected by +1 at the 235 D in
[1, 6000] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  306 * D / 179 +
    (if [568, 747, 926, 957, 1105, 1136, 1284, 1315, 1346, 1463, 1494, 1525, 1642, 1673, 1704, 1735, 1821, 1852, 1883, 1914, 2000, 2031, 2062, 2093, 2124, 2179, 2210, 2241, 2272, 2303, 2358, 2389, 2420, 2451, 2482, 2513, 2537, 2568, 2599, 2630, 2661, 2692, 2716, 2747, 2778, 2809, 2840, 2871, 2895, 2902, 2926, 2957, 2988, 3019, 3050, 3074, 3081, 3105, 3136, 3167, 3198, 3229, 3253, 3260, 3284, 3291, 3315, 3346, 3377, 3408, 3432, 3439, 3463, 3470, 3494, 3525, 3556, 3587, 3611, 3618, 3642, 3649, 3673, 3680, 3704, 3735, 3766, 3790, 3797, 3821, 3828, 3852, 3859, 3883, 3914, 3945, 3969, 3976, 4000, 4007, 4031, 4038, 4062, 4069, 4093, 4124, 4148, 4155, 4179, 4186, 4210, 4217, 4241, 4248, 4272, 4303, 4327, 4334, 4358, 4365, 4389, 4396, 4420, 4427, 4451, 4458, 4482, 4506, 4513, 4537, 4544, 4568, 4575, 4599, 4606, 4630, 4637, 4661, 4685, 4692, 4716, 4723, 4747, 4754, 4778, 4785, 4809, 4816, 4840, 4847, 4864, 4871, 4895, 4902, 4926, 4933, 4957, 4964, 4988, 4995, 5019, 5026, 5043, 5050, 5074, 5081, 5105, 5112, 5136, 5143, 5167, 5174, 5198, 5205, 5222, 5229, 5236, 5253, 5260, 5284, 5291, 5315, 5322, 5346, 5353, 5377, 5384, 5401, 5408, 5415, 5432, 5439, 5463, 5470, 5494, 5501, 5525, 5532, 5556, 5563, 5580, 5587, 5594, 5611, 5618, 5625, 5642, 5649, 5673, 5680, 5704, 5711, 5735, 5742, 5759, 5766, 5773, 5790, 5797, 5804, 5821, 5828, 5852, 5859, 5883, 5890, 5914, 5921, 5938, 5945, 5952, 5969, 5976, 5983, 6000].contains D then 1 else 0)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert0 : ∀ D ∈ Finset.Icc 1 400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert1 : ∀ D ∈ Finset.Icc 401 800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert2 : ∀ D ∈ Finset.Icc 801 1200,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert3 : ∀ D ∈ Finset.Icc 1201 1600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert4 : ∀ D ∈ Finset.Icc 1601 2000,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert5 : ∀ D ∈ Finset.Icc 2001 2400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert6 : ∀ D ∈ Finset.Icc 2401 2800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert7 : ∀ D ∈ Finset.Icc 2801 3200,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert8 : ∀ D ∈ Finset.Icc 3201 3600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert9 : ∀ D ∈ Finset.Icc 3601 4000,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert10 : ∀ D ∈ Finset.Icc 4001 4400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert11 : ∀ D ∈ Finset.Icc 4401 4800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert12 : ∀ D ∈ Finset.Icc 4801 5200,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert13 : ∀ D ∈ Finset.Icc 5201 5600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem cert14 : ∀ D ∈ Finset.Icc 5601 6000,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert6000 : ∀ D ∈ Finset.Icc 1 6000,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨ D = 3680 ∨ D = 4069 ∨ D = 4458 ∨ D = 4847 ∨ D = 5236 ∨ D = 5415 ∨ D = 5625 ∨ D = 5804 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  intro D hD
  rw [Finset.mem_Icc] at hD
  by_cases h0 : D ≤ 400
  · exact cert0 D (Finset.mem_Icc.mpr ⟨hD.1, h0⟩)
  by_cases h1 : D ≤ 800
  · exact cert1 D (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
  by_cases h2 : D ≤ 1200
  · exact cert2 D (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : D ≤ 1600
  · exact cert3 D (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  by_cases h4 : D ≤ 2000
  · exact cert4 D (Finset.mem_Icc.mpr ⟨by omega, h4⟩)
  by_cases h5 : D ≤ 2400
  · exact cert5 D (Finset.mem_Icc.mpr ⟨by omega, h5⟩)
  by_cases h6 : D ≤ 2800
  · exact cert6 D (Finset.mem_Icc.mpr ⟨by omega, h6⟩)
  by_cases h7 : D ≤ 3200
  · exact cert7 D (Finset.mem_Icc.mpr ⟨by omega, h7⟩)
  by_cases h8 : D ≤ 3600
  · exact cert8 D (Finset.mem_Icc.mpr ⟨by omega, h8⟩)
  by_cases h9 : D ≤ 4000
  · exact cert9 D (Finset.mem_Icc.mpr ⟨by omega, h9⟩)
  by_cases h10 : D ≤ 4400
  · exact cert10 D (Finset.mem_Icc.mpr ⟨by omega, h10⟩)
  by_cases h11 : D ≤ 4800
  · exact cert11 D (Finset.mem_Icc.mpr ⟨by omega, h11⟩)
  by_cases h12 : D ≤ 5200
  · exact cert12 D (Finset.mem_Icc.mpr ⟨by omega, h12⟩)
  by_cases h13 : D ≤ 5600
  · exact cert13 D (Finset.mem_Icc.mpr ⟨by omega, h13⟩)
  · exact cert14 D (Finset.mem_Icc.mpr ⟨by omega, hD.2⟩)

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

/-- k >= 30, D <= 6000: exactly seventeen strata survive. -/
theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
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
    (D = 5804 ∧ Q = 9922) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert6000 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D :=
    AlphaStrataThresholds.q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
  · exact Or.inl ⟨rfl, by rw [hQ, cand179]⟩
  · exact Or.inr (Or.inl ⟨rfl, by rw [hQ, cand568]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand957]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand1346]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand1735]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand2124]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand2513]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand2902]⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand3291]⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand3680]⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand4069]⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand4458]⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand4847]⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand5236]⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand5415]⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand5625]⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, by rw [hQ, cand5804]⟩))))))))))))))))
  · rw [← hQ] at hfail
    omega

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 32, D <= 6000: fifteen strata (5415/5804 drop, max k 30/31). -/
theorem classify32 {k D Q : ℕ} (hk1 : 32 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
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
    (D = 5625 ∧ Q = 9616) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩
  · exact Or.inl h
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
    have hV : 37192 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 37192 * 3 ^ 9257 ≤ 2 ^ (5415 + 9257) * (2 * 37192 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5415 + 9257)) (B := 3 ^ 9257)
      (V := 328 + 1152 * k) (v0 := 37192) (by norm_num) hV
      (pow_pos (by norm_num) 9257) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))))))))
  · exfalso
    have hV : 37192 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 37192 * 3 ^ 9922 ≤ 2 ^ (5804 + 9922) * (2 * 37192 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5804 + 9922)) (B := 3 ^ 9922)
      (V := 328 + 1152 * k) (v0 := 37192) (by norm_num) hV
      (pow_pos (by norm_num) 9922) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 68, D <= 6000: six largest strata survive. -/
theorem classify68 {k D Q : ℕ} (hk1 : 68 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 3680 ∧ Q = 6291) ∨
    (D = 4069 ∧ Q = 6956) ∨
    (D = 4458 ∧ Q = 7621) ∨
    (D = 4847 ∧ Q = 8286) ∨
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5625 ∧ Q = 9616) := by
  rcases classify32 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 306 ≤ 2 ^ (179 + 306) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (179 + 306)) (B := 3 ^ 306)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 306) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 971 ≤ 2 ^ (568 + 971) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (568 + 971)) (B := 3 ^ 971)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 971) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 1636 ≤ 2 ^ (957 + 1636) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (957 + 1636)) (B := 3 ^ 1636)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 1636) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 2301 ≤ 2 ^ (1346 + 2301) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (1346 + 2301)) (B := 3 ^ 2301)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 2301) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 2966 ≤ 2 ^ (1735 + 2966) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (1735 + 2966)) (B := 3 ^ 2966)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 2966) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 3631 ≤ 2 ^ (2124 + 3631) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2124 + 3631)) (B := 3 ^ 3631)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 3631) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 4296 ≤ 2 ^ (2513 + 4296) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2513 + 4296)) (B := 3 ^ 4296)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 4296) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 4961 ≤ 2 ^ (2902 + 4961) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2902 + 4961)) (B := 3 ^ 4961)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 4961) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 78664 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 78664 * 3 ^ 5626 ≤ 2 ^ (3291 + 5626) * (2 * 78664 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (3291 + 5626)) (B := 3 ^ 5626)
      (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
      (pow_pos (by norm_num) 5626) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 73, D <= 6000: five strata survive. -/
theorem classify73 {k D Q : ℕ} (hk1 : 73 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 4069 ∧ Q = 6956) ∨
    (D = 4458 ∧ Q = 7621) ∨
    (D = 4847 ∧ Q = 8286) ∨
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5625 ∧ Q = 9616) := by
  rcases classify68 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h | h
  · exfalso
    have hV : 84424 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 84424 * 3 ^ 6291 ≤ 2 ^ (3680 + 6291) * (2 * 84424 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (3680 + 6291)) (B := 3 ^ 6291)
      (V := 328 + 1152 * k) (v0 := 84424) (by norm_num) hV
      (pow_pos (by norm_num) 6291) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h))))

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 78, D <= 6000: four strata survive. -/
theorem classify78 {k D Q : ℕ} (hk1 : 78 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 4458 ∧ Q = 7621) ∨
    (D = 4847 ∧ Q = 8286) ∨
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5625 ∧ Q = 9616) := by
  rcases classify73 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h | h
  · exfalso
    have hV : 90184 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 90184 * 3 ^ 6956 ≤ 2 ^ (4069 + 6956) * (2 * 90184 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (4069 + 6956)) (B := 3 ^ 6956)
      (V := 328 + 1152 * k) (v0 := 90184) (by norm_num) hV
      (pow_pos (by norm_num) 6956) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 84, D <= 6000: (4847,8286)/(5236,8951)/(5625,9616) survive. -/
theorem classify84 {k D Q : ℕ} (hk1 : 84 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 4847 ∧ Q = 8286) ∨
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5625 ∧ Q = 9616) := by
  rcases classify78 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h | h
  · exfalso
    have hV : 97096 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 97096 * 3 ^ 7621 ≤ 2 ^ (4458 + 7621) * (2 * 97096 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (4458 + 7621)) (B := 3 ^ 7621)
      (V := 328 + 1152 * k) (v0 := 97096) (by norm_num) hV
      (pow_pos (by norm_num) 7621) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h))

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 92, D <= 6000: (5236,8951)/(5625,9616) survive. -/
theorem classify92 {k D Q : ℕ} (hk1 : 92 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 5236 ∧ Q = 8951) ∨
    (D = 5625 ∧ Q = 9616) := by
  rcases classify84 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h
  · exfalso
    have hV : 106312 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 106312 * 3 ^ 8286 ≤ 2 ^ (4847 + 8286) * (2 * 106312 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (4847 + 8286)) (B := 3 ^ 8286)
      (V := 328 + 1152 * k) (v0 := 106312) (by norm_num) hV
      (pow_pos (by norm_num) 8286) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr (h)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 100, D <= 6000: only (5625,9616) survives. -/
theorem classify100 {k D Q : ℕ} (hk1 : 100 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 5625 ∧ Q = 9616) := by
  rcases classify92 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h
  · exfalso
    have hV : 115528 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 115528 * 3 ^ 8951 ≤ 2 ^ (5236 + 8951) * (2 * 115528 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5236 + 8951)) (B := 3 ^ 8951)
      (V := 328 + 1152 * k) (v0 := 115528) (by norm_num) hV
      (pow_pos (by norm_num) 8951) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact h

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 111, D <= 6000: window empty. Sharp: (5625, 9616) passes k=110. -/
theorem empty111 {k D Q : ℕ} (hk1 : 111 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 6000)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) : False := by
  obtain ⟨rfl, rfl⟩ := classify100 (by omega) hD1 hD2 h1 h2
  have hV : 128200 ≤ 328 + 1152 * k := by omega
  have hcert : 2 * 128200 * 3 ^ 9616 ≤ 2 ^ (5625 + 9616) * (2 * 128200 - 105) := by
    decide
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (5625 + 9616))
    (B := 3 ^ 9616) (V := 328 + 1152 * k) (v0 := 128200) (by norm_num) hV
    (pow_pos (by norm_num) 9616) h2
  exact lt_irrefl _ (lt_of_lt_of_le key hcert)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp91 :
    3 ^ 8286 < 2 ^ (4847 + 8286) ∧
    2 ^ (4847 + 8286) * (2 * (328 + 1152 * 91) - 105)
      < 2 * (328 + 1152 * 91) * 3 ^ 8286 := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp99 :
    3 ^ 8951 < 2 ^ (5236 + 8951) ∧
    2 ^ (5236 + 8951) * (2 * (328 + 1152 * 99) - 105)
      < 2 * (328 + 1152 * 99) * 3 ^ 8951 := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp110 :
    3 ^ 9616 < 2 ^ (5625 + 9616) ∧
    2 ^ (5625 + 9616) * (2 * (328 + 1152 * 110) - 105)
      < 2 * (328 + 1152 * 110) * 3 ^ 9616 := by
  decide

end AlphaStrata6000
