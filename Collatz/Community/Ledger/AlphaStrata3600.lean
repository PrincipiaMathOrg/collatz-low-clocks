import Mathlib
import Collatz.Community.Ledger.AlphaStrataThresholds

/-! Alpha strata D<=3600 (lean-c; companion to AlphaStrata2400
63cd10f8, AlphaStrataThresholds). Exact integer arithmetic only.
Word/Below/DP identification NOT claimed; alpha_f NOT established.
Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrata3600

/-- Certificate candidate: 306D/179, corrected by +1 at the 78 D in
[1, 3600] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  306 * D / 179 +
    (if [568, 747, 926, 957, 1105, 1136, 1284, 1315, 1346, 1463, 1494, 1525, 1642, 1673, 1704, 1735, 1821, 1852, 1883, 1914, 2000, 2031, 2062, 2093, 2124, 2179, 2210, 2241, 2272, 2303, 2358, 2389, 2420, 2451, 2482, 2513, 2537, 2568, 2599, 2630, 2661, 2692, 2716, 2747, 2778, 2809, 2840, 2871, 2895, 2902, 2926, 2957, 2988, 3019, 3050, 3074, 3081, 3105, 3136, 3167, 3198, 3229, 3253, 3260, 3284, 3291, 3315, 3346, 3377, 3408, 3432, 3439, 3463, 3470, 3494, 3525, 3556, 3587].contains D then 1 else 0)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem certA1 : ∀ D ∈ Finset.Icc 1 450,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem certA2 : ∀ D ∈ Finset.Icc 451 900,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem certB1 : ∀ D ∈ Finset.Icc 901 1350,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem certB2 : ∀ D ∈ Finset.Icc 1351 1800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem certC1 : ∀ D ∈ Finset.Icc 1801 2250,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem certC2 : ∀ D ∈ Finset.Icc 2251 2700,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem certD1 : ∀ D ∈ Finset.Icc 2701 3150,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem certD2 : ∀ D ∈ Finset.Icc 3151 3600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert3600 : ∀ D ∈ Finset.Icc 1 3600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨ D = 2513 ∨ D = 2902 ∨ D = 3291 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  intro D hD
  rw [Finset.mem_Icc] at hD
  by_cases h1 : D ≤ 450
  · exact certA1 D (Finset.mem_Icc.mpr ⟨hD.1, h1⟩)
  by_cases h2 : D ≤ 900
  · exact certA2 D (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : D ≤ 1350
  · exact certB1 D (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  by_cases h4 : D ≤ 1800
  · exact certB2 D (Finset.mem_Icc.mpr ⟨by omega, h4⟩)
  by_cases h5 : D ≤ 2250
  · exact certC1 D (Finset.mem_Icc.mpr ⟨by omega, h5⟩)
  by_cases h6 : D ≤ 2700
  · exact certC2 D (Finset.mem_Icc.mpr ⟨by omega, h6⟩)
  by_cases h7 : D ≤ 3150
  · exact certD1 D (Finset.mem_Icc.mpr ⟨by omega, h7⟩)
  · exact certD2 D (Finset.mem_Icc.mpr ⟨by omega, hD.2⟩)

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

/-- k >= 30, D <= 3600: exactly nine strata survive. -/
theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 3600)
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
    (D = 3291 ∧ Q = 5626) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert3600 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D :=
    AlphaStrataThresholds.q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfail
  · exact Or.inl ⟨rfl, by rw [hQ, cand179]⟩
  · exact Or.inr (Or.inl ⟨rfl, by rw [hQ, cand568]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand957]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand1346]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand1735]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand2124]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand2513]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand2902]⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hQ, cand3291]⟩)))))))
  · rw [← hQ] at hfail
    omega

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 57, D <= 3600: only the three largest strata survive. -/
theorem classify57 {k D Q : ℕ} (hk1 : 57 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 3600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 2513 ∧ Q = 4296) ∨
    (D = 2902 ∧ Q = 4961) ∨
    (D = 3291 ∧ Q = 5626) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h
  · exfalso
    have hV : 65992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 65992 * 3 ^ 306 ≤ 2 ^ (179 + 306) * (2 * 65992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (179 + 306)) (B := 3 ^ 306)
      (V := 328 + 1152 * k) (v0 := 65992) (by norm_num) hV
      (pow_pos (by norm_num) 306) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 65992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 65992 * 3 ^ 971 ≤ 2 ^ (568 + 971) * (2 * 65992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (568 + 971)) (B := 3 ^ 971)
      (V := 328 + 1152 * k) (v0 := 65992) (by norm_num) hV
      (pow_pos (by norm_num) 971) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 65992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 65992 * 3 ^ 1636 ≤ 2 ^ (957 + 1636) * (2 * 65992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (957 + 1636)) (B := 3 ^ 1636)
      (V := 328 + 1152 * k) (v0 := 65992) (by norm_num) hV
      (pow_pos (by norm_num) 1636) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 65992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 65992 * 3 ^ 2301 ≤ 2 ^ (1346 + 2301) * (2 * 65992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (1346 + 2301)) (B := 3 ^ 2301)
      (V := 328 + 1152 * k) (v0 := 65992) (by norm_num) hV
      (pow_pos (by norm_num) 2301) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 65992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 65992 * 3 ^ 2966 ≤ 2 ^ (1735 + 2966) * (2 * 65992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (1735 + 2966)) (B := 3 ^ 2966)
      (V := 328 + 1152 * k) (v0 := 65992) (by norm_num) hV
      (pow_pos (by norm_num) 2966) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 65992 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 65992 * 3 ^ 3631 ≤ 2 ^ (2124 + 3631) * (2 * 65992 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2124 + 3631)) (B := 3 ^ 3631)
      (V := 328 + 1152 * k) (v0 := 65992) (by norm_num) hV
      (pow_pos (by norm_num) 3631) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 60, D <= 3600: (2902, 4961) and (3291, 5626) survive. -/
theorem classify60 {k D Q : ℕ} (hk1 : 60 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 3600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 2902 ∧ Q = 4961) ∨ (D = 3291 ∧ Q = 5626) := by
  rcases classify57 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h
  · exfalso
    have hV : 69448 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 69448 * 3 ^ 4296 ≤ 2 ^ (2513 + 4296) * (2 * 69448 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2513 + 4296)) (B := 3 ^ 4296)
      (V := 328 + 1152 * k) (v0 := 69448) (by norm_num) hV
      (pow_pos (by norm_num) 4296) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr h

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 64, D <= 3600: only (3291, 5626) survives. -/
theorem classify64 {k D Q : ℕ} (hk1 : 64 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 3600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 3291 ∧ Q = 5626) := by
  rcases classify60 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h
  · exfalso
    have hV : 74056 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 74056 * 3 ^ 4961 ≤ 2 ^ (2902 + 4961) * (2 * 74056 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2902 + 4961)) (B := 3 ^ 4961)
      (V := 328 + 1152 * k) (v0 := 74056) (by norm_num) hV
      (pow_pos (by norm_num) 4961) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact h

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
/-- k >= 68, D <= 3600: window empty. Sharp: (3291, 5626) passes
k = 67 (sharp67 below). -/
theorem empty68 {k D Q : ℕ} (hk1 : 68 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 3600)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) : False := by
  obtain ⟨rfl, rfl⟩ := classify64 (by omega) hD1 hD2 h1 h2
  have hV : 78664 ≤ 328 + 1152 * k := by omega
  have hcert : 2 * 78664 * 3 ^ 5626 ≤ 2 ^ (3291 + 5626) * (2 * 78664 - 105) := by
    decide
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (3291 + 5626))
    (B := 3 ^ 5626) (V := 328 + 1152 * k) (v0 := 78664) (by norm_num) hV
    (pow_pos (by norm_num) 5626) h2
  exact lt_irrefl _ (lt_of_lt_of_le key hcert)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp59 :
    3 ^ 4296 < 2 ^ (2513 + 4296) ∧
    2 ^ (2513 + 4296) * (2 * (328 + 1152 * 59) - 105)
      < 2 * (328 + 1152 * 59) * 3 ^ 4296 := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp63 :
    3 ^ 4961 < 2 ^ (2902 + 4961) ∧
    2 ^ (2902 + 4961) * (2 * (328 + 1152 * 63) - 105)
      < 2 * (328 + 1152 * 63) * 3 ^ 4961 := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 20000 in
theorem sharp67 :
    3 ^ 5626 < 2 ^ (3291 + 5626) ∧
    2 ^ (3291 + 5626) * (2 * (328 + 1152 * 67) - 105)
      < 2 * (328 + 1152 * 67) * 3 ^ 5626 := by
  decide

end AlphaStrata3600
