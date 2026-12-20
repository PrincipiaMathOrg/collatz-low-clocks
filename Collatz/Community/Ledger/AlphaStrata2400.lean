import Mathlib
import Collatz.Community.Ledger.AlphaStrataThresholds

/-! Alpha strata D<=2400 (lean-c; companion to AlphaStrataThresholds
f36d17a4, AlphaStrataWide, AlphaStrataUnbounded). Exact integer
arithmetic only. Word/Below/DP identification NOT claimed; alpha_f NOT
established. Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrata2400

/-- Certificate candidate: 306D/179, corrected by +1 at the 32 D in
[1, 2400] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  306 * D / 179 +
    (if D = 568 ∨
      D = 747 ∨
      D = 926 ∨
      D = 957 ∨
      D = 1105 ∨
      D = 1136 ∨
      D = 1284 ∨
      D = 1315 ∨
      D = 1346 ∨
      D = 1463 ∨
      D = 1494 ∨
      D = 1525 ∨
      D = 1642 ∨
      D = 1673 ∨
      D = 1704 ∨
      D = 1735 ∨
      D = 1821 ∨
      D = 1852 ∨
      D = 1883 ∨
      D = 1914 ∨
      D = 2000 ∨
      D = 2031 ∨
      D = 2062 ∨
      D = 2093 ∨
      D = 2124 ∨
      D = 2179 ∨
      D = 2210 ∨
      D = 2241 ∨
      D = 2272 ∨
      D = 2303 ∨
      D = 2358 ∨
      D = 2389
     then 1 else 0)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem certA : ∀ D ∈ Finset.Icc 1 800,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem certB : ∀ D ∈ Finset.Icc 801 1600,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem certC : ∀ D ∈ Finset.Icc 1601 2400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cert2400 : ∀ D ∈ Finset.Icc 1 2400,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨ D = 1346 ∨ D = 1735 ∨ D = 2124 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  intro D hD
  rw [Finset.mem_Icc] at hD
  by_cases h1 : D ≤ 800
  · exact certA D (Finset.mem_Icc.mpr ⟨hD.1, h1⟩)
  by_cases h2 : D ≤ 1600
  · exact certB D (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  · exact certC D (Finset.mem_Icc.mpr ⟨by omega, hD.2⟩)

theorem cand179 : cand 179 = 306 := by decide
theorem cand568 : cand 568 = 971 := by decide
theorem cand957 : cand 957 = 1636 := by decide
theorem cand1346 : cand 1346 = 2301 := by decide
theorem cand1735 : cand 1735 = 2966 := by decide
theorem cand2124 : cand 2124 = 3631 := by decide

/-- k >= 30, D <= 2400: exactly six strata survive. -/
theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 2400)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 179 ∧ Q = 306) ∨ (D = 568 ∧ Q = 971) ∨
    (D = 957 ∧ Q = 1636) ∨ (D = 1346 ∧ Q = 2301) ∨
    (D = 1735 ∧ Q = 2966) ∨ (D = 2124 ∧ Q = 3631) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert2400 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D :=
    AlphaStrataThresholds.q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | rfl | rfl | rfl | hfail
  · exact Or.inl ⟨rfl, by rw [hQ, cand179]⟩
  · exact Or.inr (Or.inl ⟨rfl, by rw [hQ, cand568]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand957]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand1346]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hQ, cand1735]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hQ, cand2124]⟩))))
  · rw [← hQ] at hfail
    omega

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
/-- k >= 49, D <= 2400: only the three large strata survive. -/
theorem classify49 {k D Q : ℕ} (hk1 : 49 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 2400)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 1346 ∧ Q = 2301) ∨ (D = 1735 ∧ Q = 2966) ∨
    (D = 2124 ∧ Q = 3631) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h
  · exfalso
    have hV : 56776 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 56776 * 3 ^ 306 ≤ 2 ^ (179 + 306) * (2 * 56776 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (179 + 306)) (B := 3 ^ 306)
      (V := 328 + 1152 * k) (v0 := 56776) (by norm_num) hV
      (pow_pos (by norm_num) 306) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 56776 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 56776 * 3 ^ 971 ≤ 2 ^ (568 + 971) * (2 * 56776 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (568 + 971)) (B := 3 ^ 971)
      (V := 328 + 1152 * k) (v0 := 56776) (by norm_num) hV
      (pow_pos (by norm_num) 971) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 56776 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 56776 * 3 ^ 1636 ≤ 2 ^ (957 + 1636) * (2 * 56776 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (957 + 1636)) (B := 3 ^ 1636)
      (V := 328 + 1152 * k) (v0 := 56776) (by norm_num) hV
      (pow_pos (by norm_num) 1636) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
/-- k >= 54, D <= 2400: only (2124, 3631) survives. -/
theorem classify54 {k D Q : ℕ} (hk1 : 54 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 2400)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    D = 2124 ∧ Q = 3631 := by
  rcases classify49 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
  · exfalso
    have hV : 62536 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 62536 * 3 ^ 2301 ≤ 2 ^ (1346 + 2301) * (2 * 62536 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (1346 + 2301)) (B := 3 ^ 2301)
      (V := 328 + 1152 * k) (v0 := 62536) (by norm_num) hV
      (pow_pos (by norm_num) 2301) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exfalso
    have hV : 62536 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 62536 * 3 ^ 2966 ≤ 2 ^ (1735 + 2966) * (2 * 62536 - 105) := by
      decide
    have key := AlphaStrataThresholds.window_mono (A := 2 ^ (1735 + 2966)) (B := 3 ^ 2966)
      (V := 328 + 1152 * k) (v0 := 62536) (by norm_num) hV
      (pow_pos (by norm_num) 2966) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact h

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
/-- k >= 57, D <= 2400: window empty. Sharp: (2124, 3631) passes
k = 56 (sharp56 below). -/
theorem empty57 {k D Q : ℕ} (hk1 : 57 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 2400)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) : False := by
  obtain ⟨rfl, rfl⟩ := classify54 (by omega) hD1 hD2 h1 h2
  have hV : 65992 ≤ 328 + 1152 * k := by omega
  have hcert : 2 * 65992 * 3 ^ 3631 ≤ 2 ^ (2124 + 3631) * (2 * 65992 - 105) := by
    decide
  have key := AlphaStrataThresholds.window_mono (A := 2 ^ (2124 + 3631))
    (B := 3 ^ 3631) (V := 328 + 1152 * k) (v0 := 65992) (by norm_num) hV
    (pow_pos (by norm_num) 3631) h2
  exact lt_irrefl _ (lt_of_lt_of_le key hcert)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem sharp50 :
    3 ^ 2301 < 2 ^ (1346 + 2301) ∧
    2 ^ (1346 + 2301) * (2 * (328 + 1152 * 50) - 105)
      < 2 * (328 + 1152 * 50) * 3 ^ 2301 := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem sharp53 :
    3 ^ 2966 < 2 ^ (1735 + 2966) ∧
    2 ^ (1735 + 2966) * (2 * (328 + 1152 * 53) - 105)
      < 2 * (328 + 1152 * 53) * 3 ^ 2966 := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem sharp56 :
    3 ^ 3631 < 2 ^ (2124 + 3631) ∧
    2 ^ (2124 + 3631) * (2 * (328 + 1152 * 56) - 105)
      < 2 * (328 + 1152 * 56) * 3 ^ 3631 := by
  decide

end AlphaStrata2400
