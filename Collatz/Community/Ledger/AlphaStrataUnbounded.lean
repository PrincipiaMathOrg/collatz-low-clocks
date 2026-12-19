import Mathlib

/-! Alpha strata arithmetic (lean-c prep, lean-ac3598c5a696).
Exact integer arithmetic only. Word/Below/DP identification NOT
claimed; alpha_f NOT established. -/

namespace AlphaStrataUnbounded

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

/-- The window bound forces Q to equal the certificate candidate q. -/
theorem q_eq {D Q q : ℕ}
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (hbound : 2 ^ (D + Q) * 30503 < 30608 * 3 ^ Q)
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
    -- hd : 3 ^ Q * 3 < 2 ^ (D + Q) * 2 ; combine with hbound
    nlinarith [hbound, hd, pow_pos (by norm_num : (0:ℕ) < 3) Q]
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

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1024 in
/-- Finite certificate: q(D) = 306*D/179 is the unique candidate for
every D in [1,240], and only D = 148, 179 pass the k = 13 window. -/
theorem cert : ∀ D ∈ Finset.Icc 1 240,
    3 ^ (306 * D / 179) < 2 ^ (D + 306 * D / 179) ∧
    2 ^ (D + 306 * D / 179 + 1) ≤ 3 ^ (306 * D / 179 + 1) ∧
    (D = 148 ∨ D = 179 ∨
      30608 * 3 ^ (306 * D / 179) ≤ 30503 * 2 ^ (D + 306 * D / 179)) := by
  decide

/-- k = 13 window classification. -/
theorem classify13 {D Q : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ 240)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (hbound : 2 ^ (D + Q) * 30503 < 30608 * 3 ^ Q) :
    (D = 148 ∧ Q = 253) ∨ (D = 179 ∧ Q = 306) := by
  obtain ⟨hq1, hq2, hpass⟩ := cert D (Finset.mem_Icc.mpr ⟨hD1, hD2⟩)
  have hQ : Q = 306 * D / 179 := q_eq h1 hbound hq1 hq2
  rcases hpass with rfl | rfl | hfail
  · left; exact ⟨rfl, by rw [hQ]⟩
  · right; exact ⟨rfl, by rw [hQ]⟩
  · rw [← hQ] at hfail
    omega

/-- General k window: V0 = 328 + 1152k, 13 <= k <= 35.
Exact integer form of 1 < 2^(D+Q)/3^Q < V0/(V0 - 105/2). -/
theorem classify {k D Q : ℕ} (hk1 : 13 ≤ k) (hk2 : k ≤ 35)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 240)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 148 ∧ Q = 253) ∨ (D = 179 ∧ Q = 306) := by
  apply classify13 hD1 hD2 h1
  have hV : 15304 ≤ 328 + 1152 * k := by omega
  have key := window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 15304) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  norm_num at key ⊢; exact key

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1024 in
/-- For k >= 15 the (148,253) case is excluded. -/
theorem classify15 {k D Q : ℕ} (hk1 : 15 ≤ k) (hk2 : k ≤ 35)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 240)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    D = 179 ∧ Q = 306 := by
  rcases classify (by omega) hk2 hD1 hD2 h1 h2 with ⟨rfl, rfl⟩ | h
  · exfalso
    have hV : 17608 ≤ 328 + 1152 * k := by omega
    have hcert : 35216 * 3 ^ 253 ≤ 35111 * 2 ^ (148 + 253) := by decide
    have key := window_mono (A := 2 ^ (148 + 253)) (B := 3 ^ 253)
      (V := 328 + 1152 * k) (v0 := 17608) (by norm_num) hV
      (pow_pos (by norm_num) 253) h2
    have key' : 35111 * 2 ^ (148 + 253) < 35216 * 3 ^ 253 := by
      ring_nf at key ⊢
      linarith [key]
    exact lt_irrefl _ (lt_of_lt_of_le key' hcert)
  · exact h

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1024 in
/-- The surviving ratio bound. -/
theorem ratio179 : 10000 * 2 ^ 485 < 10011 * 3 ^ 306 := by decide

/-- Unbounded k: the k<=35 upper bound is unnecessary (window only
tightens as V0 grows). Consumer a068 Below tail / strata consumer. -/
theorem classify_unbounded {k D Q : ℕ} (hk1 : 13 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 240)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    (D = 148 ∧ Q = 253) ∨ (D = 179 ∧ Q = 306) := by
  apply classify13 hD1 hD2 h1
  have hV : 15304 ≤ 328 + 1152 * k := by omega
  have key := window_mono (A := 2 ^ (D + Q)) (B := 3 ^ Q)
    (V := 328 + 1152 * k) (v0 := 15304) (by norm_num) hV
    (pow_pos (by norm_num) Q) h2
  norm_num at key ⊢; exact key

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1024 in
theorem classify15_unbounded {k D Q : ℕ} (hk1 : 15 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 240)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) :
    D = 179 ∧ Q = 306 := by
  rcases classify_unbounded (by omega) hD1 hD2 h1 h2 with ⟨rfl, rfl⟩ | h
  · exfalso
    have hV : 17608 ≤ 328 + 1152 * k := by omega
    have hcert : 35216 * 3 ^ 253 ≤ 35111 * 2 ^ (148 + 253) := by decide
    have key := window_mono (A := 2 ^ (148 + 253)) (B := 3 ^ 253)
      (V := 328 + 1152 * k) (v0 := 17608) (by norm_num) hV
      (pow_pos (by norm_num) 253) h2
    have key' : 35111 * 2 ^ (148 + 253) < 35216 * 3 ^ 253 := by
      ring_nf at key ⊢
      linarith [key]
    exact lt_irrefl _ (lt_of_lt_of_le key' hcert)
  · exact h

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1024 in
/-- For k >= 45 the window is empty on D <= 240: even (179,306)
fails, and it is the only candidate for k >= 15. -/
theorem empty45 {k D Q : ℕ} (hk1 : 45 ≤ k)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 240)
    (h1 : 3 ^ Q < 2 ^ (D + Q))
    (h2 : 2 ^ (D + Q) * (2 * (328 + 1152 * k) - 105)
      < 2 * (328 + 1152 * k) * 3 ^ Q) : False := by
  obtain ⟨rfl, rfl⟩ := classify15_unbounded (by omega) hD1 hD2 h1 h2
  have hV : 52168 ≤ 328 + 1152 * k := by omega
  have hcert : 2 * 52168 * 3 ^ 306 ≤ 2 ^ (179 + 306) * (2 * 52168 - 105) := by
    decide
  have key := window_mono (A := 2 ^ (179 + 306)) (B := 3 ^ 306)
    (V := 328 + 1152 * k) (v0 := 52168) (by norm_num) hV
    (pow_pos (by norm_num) 306) h2
  exact lt_irrefl _ (lt_of_lt_of_le key hcert)

end AlphaStrataUnbounded
