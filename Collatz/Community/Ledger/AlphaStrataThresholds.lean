import Mathlib

/-! Alpha strata thresholds (lean-c, lean-f4cff76d8ae5; companion to
AlphaStrataWide and AlphaStrataUnbounded). Exact integer arithmetic
only. Word/Below/DP identification NOT claimed; alpha_f NOT
established. Window: V = 328 + 1152k, 3^Q < 2^(D+Q) and
2^(D+Q) * (2V - 105) < 2V * 3^Q. -/

namespace AlphaStrataThresholds

/-- Downward closure: if 3^b < 2^(D+b) and a <= b then 3^a < 2^(D+a). -/
theorem down {D a b : ℕ} (h : 3 ^ b < 2 ^ (D + b)) (hab : a ≤ b) :
    3 ^ a < 2 ^ (D + a) := by
  by_contra hle
  push_neg at hle
  obtain ⟨t, rfl⟩ : ∃ t, b = a + t := ⟨b - a, by omega⟩
  have h1 : 2 ^ (D + (a + t)) = 2 ^ (D + a) * 2 ^ t := by
    rw [show D + (a + t) = (D + a) + t by ring, pow_add]
  have h2 : 2 ^ (D + a) * 2 ^ t ≤ 3 ^ a * 3 ^ t :=
    Nat.mul_le_mul hle (Nat.pow_le_pow_left (by norm_num) t)
  have h3 : (3 : ℕ) ^ a * 3 ^ t = 3 ^ (a + t) := by rw [← pow_add]
  omega

/-- The window bound with ratio constant d/c ≤ 3/2 forces Q to equal
the certificate candidate q. -/
theorem q_eq {D Q q c d : ℕ} (hcd : 2 * d ≤ 3 * c)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (hbound : 2 ^ (D + Q) * c < d * 3 ^ Q)
    (hq1 : 3 ^ q < 2 ^ (D + q))
    (hq2 : 2 ^ (D + q + 1) ≤ 3 ^ (q + 1)) :
    Q = q := by
  have hQle : Q ≤ q := by
    by_contra hgt
    push_neg at hgt
    have hd := down h1 (show q + 1 ≤ Q by omega)
    rw [show D + (q + 1) = D + q + 1 by ring] at hd
    omega
  have hqle : q ≤ Q := by
    by_contra hgt
    push_neg at hgt
    have hd := down hq1 (show Q + 1 ≤ q by omega)
    rw [show D + (Q + 1) = D + Q + 1 by ring, pow_succ, pow_succ] at hd
    nlinarith [hbound, hd, hcd, pow_pos (by norm_num : (0 : ℕ) < 3) Q,
      pow_pos (by norm_num : (0 : ℕ) < 2) (D + Q)]
  omega

/-- Window monotonicity: A*(2V-105) < 2V*B at V implies the same at any
53 <= v0 <= V. -/
theorem window_mono {A B V v0 : ℕ} (hv0 : 53 ≤ v0) (hV : v0 ≤ V)
    (hB : 0 < B) (h : A * (2 * V - 105) < 2 * V * B) :
    A * (2 * v0 - 105) < 2 * v0 * B := by
  have hcast : (A : ℤ) * (2 * V - 105) < 2 * V * B := by
    have h' := h
    zify [show 105 ≤ 2 * V by omega] at h'
    push_cast at h'; linarith
  have hgoal : (A : ℤ) * (2 * v0 - 105) < 2 * v0 * B := by
    by_cases hAB : A ≤ B
    · have hB' : (0 : ℤ) < B := by exact_mod_cast hB
      have hv0' : (53 : ℤ) ≤ v0 := by exact_mod_cast hv0
      nlinarith [mul_nonneg (sub_nonneg.mpr (show (A : ℤ) ≤ B by exact_mod_cast hAB))
          (show (0 : ℤ) ≤ 2 * v0 - 105 by linarith),
        mul_pos hB' (show (0 : ℤ) < 105 by norm_num)]
    · push_neg at hAB
      have hprod : (0 : ℤ) ≤ (V - v0) * (A - B) :=
        mul_nonneg (sub_nonneg.mpr (show (v0 : ℤ) ≤ V by exact_mod_cast hV))
          (sub_nonneg.mpr (show (B : ℤ) ≤ A by exact_mod_cast le_of_lt hAB))
      nlinarith [hcast, hprod]
  zify [show 105 ≤ 2 * v0 by omega]
  push_cast; linarith

/-- Certificate candidate: 306D/179, corrected by +1 at the six D in
[1, 1200] where the uncorrected value is one too small. -/
def cand (D : ℕ) : ℕ :=
  306 * D / 179 +
    (if D = 568 ∨ D = 747 ∨ D = 926 ∨ D = 957 ∨ D = 1105 ∨ D = 1136
     then 1 else 0)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
/-- Finite certificate on D in [1, 1200]: cand D is the unique
candidate, and the k = 30 window (V = 34888) passes only at
D = 179, 568, 957. -/
theorem cert1200 : ∀ D ∈ Finset.Icc 1 1200,
    3 ^ cand D < 2 ^ (D + cand D) ∧
    2 ^ (D + cand D + 1) ≤ 3 ^ (cand D + 1) ∧
    (D = 179 ∨ D = 568 ∨ D = 957 ∨
      69776 * 3 ^ cand D ≤ 69671 * 2 ^ (D + cand D)) := by
  decide

theorem cand179 : cand 179 = 306 := by decide
theorem cand568 : cand 568 = 971 := by decide
theorem cand957 : cand 957 = 1636 := by decide

/-- k >= 30, D <= 1200: exactly three strata survive. -/
theorem classify30 {k D Q : ℕ} (hk1 : 30 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 1200)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 179 ∧ Q = 306) ∨ (D = 568 ∧ Q = 971) ∨
    (D = 957 ∧ Q = 1636) := by
  have hV : 34888 ≤ 328 + 1152 * k := by omega
  have key := window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 34888) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  have hbound : 2 ^ (D + Q) * 69671 < 69776 * 3 ^ Q := by
    norm_num at key ⊢; exact key
  obtain ⟨hq1, hq2, hpass⟩ := cert1200 D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = cand D := q_eq (by norm_num) h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | rfl | hfail
  · exact Or.inl ⟨rfl, by rw [hQ, cand179]⟩
  · exact Or.inr (Or.inl ⟨rfl, by rw [hQ, cand568]⟩)
  · exact Or.inr (Or.inr ⟨rfl, by rw [hQ, cand957]⟩)
  · rw [← hQ] at hfail
    omega

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
/-- k >= 45, D <= 1200: (179, 306) drops out (its exact threshold is
k = 44, sharp44 below). -/
theorem classify45 {k D Q : ℕ} (hk1 : 45 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 1200)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 568 ∧ Q = 971) ∨ (D = 957 ∧ Q = 1636) := by
  rcases classify30 (by omega) hD1 hD2 h1 h2 with
    ⟨rfl, rfl⟩ | h | h
  · exfalso
    have hV : 52168 ≤ 328 + 1152 * k := by omega
    have hcert : 2 * 52168 * 3 ^ 306 ≤ 2 ^ (179 + 306) * (2 * 52168 - 105) := by
      decide
    have key := window_mono (A := 2 ^ (179 + 306)) (B := 3 ^ 306)
      (V := 328 + 1152 * k) (v0 := 52168) (by norm_num) hV
      (pow_pos (by norm_num) 306) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · exact Or.inl h
  · exact Or.inr h

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
/-- k >= 49, D <= 1200: window empty. Sharp: (957, 1636) passes
k = 48 (sharp48 below), (568, 971) passes k = 46 (sharp46). -/
theorem empty49 {k D Q : ℕ} (hk1 : 49 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 1200)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) : False := by
  have hV : 56776 ≤ 328 + 1152 * k := by omega
  rcases classify45 (by omega) hD1 hD2 h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcert : 2 * 56776 * 3 ^ 971 ≤ 2 ^ (568 + 971) * (2 * 56776 - 105) := by
      decide
    have key := window_mono (A := 2 ^ (568 + 971)) (B := 3 ^ 971)
      (V := 328 + 1152 * k) (v0 := 56776) (by norm_num) hV
      (pow_pos (by norm_num) 971) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)
  · have hcert : 2 * 56776 * 3 ^ 1636 ≤ 2 ^ (957 + 1636) * (2 * 56776 - 105) := by
      decide
    have key := window_mono (A := 2 ^ (957 + 1636)) (B := 3 ^ 1636)
      (V := 328 + 1152 * k) (v0 := 56776) (by norm_num) hV
      (pow_pos (by norm_num) 1636) h2
    exact lt_irrefl _ (lt_of_lt_of_le key hcert)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem sharp44 :
    3 ^ 306 < 2 ^ (179 + 306) ∧
    2 ^ (179 + 306) * (2 * (328 + 1152 * 44) - 105)
      < 2 * (328 + 1152 * 44) * 3 ^ 306 := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem sharp46 :
    3 ^ 971 < 2 ^ (568 + 971) ∧
    2 ^ (568 + 971) * (2 * (328 + 1152 * 46) - 105)
      < 2 * (328 + 1152 * 46) * 3 ^ 971 := by
  decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 8192 in
theorem sharp48 :
    3 ^ 1636 < 2 ^ (957 + 1636) ∧
    2 ^ (957 + 1636) * (2 * (328 + 1152 * 48) - 105)
      < 2 * (328 + 1152 * 48) * 3 ^ 1636 := by
  decide

end AlphaStrataThresholds
