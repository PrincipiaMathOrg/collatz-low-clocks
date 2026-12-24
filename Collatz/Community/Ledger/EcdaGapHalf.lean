import Mathlib
import Collatz.Community.Ledger.EcdaElimination

set_option maxHeartbeats 3200000

namespace EcdaGapHalf

open EcdaElimination

/-- Core uniform ECDA gap: for `δ ≤ 1`, `a ≥ 1`, not `s = δ = 0`, `0 ≤ c < 2`,
one of the same-count partners `EACD(s)`, `DEAC(s)`, or (when `a ≤ d`)
`ACDE(s+a)` beats `ECDA(s)` by at least `1/2`; in the exceptional
`(s,δ,a) = (0,1,1)`, `d ≥ 1` case the partner is at `s' = 1` instead,
handled in `ecda_gap_half` below via `gap_011`. -/
theorem gap_core {c : ℝ} {s a d δ : ℕ}
    (hδ : δ ≤ 1) (ha1 : 1 ≤ a) (hnot : ¬ (s = 0 ∧ δ = 0))
    (hc0 : 0 ≤ c) (hc2 : c < 2)
    (hexc : ¬ (s = 0 ∧ δ = 1 ∧ a = 1 ∧ 1 ≤ d)) :
    1 / 2 ≤ eacd c s a d δ - ecda c s a d δ
      ∨ 1 / 2 ≤ deac c s a d δ - ecda c s a d δ
      ∨ (a ≤ d ∧ 1 / 2 ≤ acdeTop c s a d δ - ecda c s a d δ) := by
  set X : ℝ := (1 / 2 : ℝ) ^ a with hXdef
  set Y : ℝ := (1 / 2 : ℝ) ^ (s + δ) with hYdef
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set P : ℝ := (3 / 2 : ℝ) ^ a with hPdef
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hU1 : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hV1 : 1 ≤ V := one_le_pow₀ (by norm_num)
  have hXle : X ≤ 1 / 2 := by
    rw [hXdef]
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
      _ = 1 / 2 := by norm_num
  have hYle : Y ≤ 1 / 2 := by
    have h : 1 ≤ s + δ := by
      by_contra h
      push_neg at h
      interval_cases hsd : s + δ
      · exact hnot ⟨by omega, by omega⟩
    rw [hYdef]
    calc (1 / 2 : ℝ) ^ (s + δ) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      _ = 1 / 2 := by norm_num
  have hE1 := eacd_sub_ecda c s a d δ
  have hD := deac_sub_ecda c s a d δ
  simp only [← hXdef, ← hYdef, ← hUdef, ← hVdef] at hE1 hD
  set D1 : ℝ := (c + 2) * (1 - X) * (1 - Y) with hD1def
  set eU : ℝ := (1 - X) * (2 * c - Y * (c + 2)) with heUdef
  set dU : ℝ := X * (-2 * c + Y * ((c + 2) * V - 2 + c)) with hdUdef
  have hD1 : 1 / 2 ≤ D1 := by
    rw [hD1def]
    have h1 : (2 : ℝ) * (1 / 2) * (1 / 2) ≤ (c + 2) * (1 - X) * (1 - Y) :=
      mul_le_mul
        (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
        (by linarith) (by norm_num)
        (mul_nonneg (by linarith) (by linarith))
    linarith
  have hE1' : eacd c s a d δ - ecda c s a d δ = D1 + (U - 1) * eU := by
    rw [hE1, hD1def, heUdef]; ring
  have hD' : deac c s a d δ - ecda c s a d δ = D1 + (U - 1) * dU := by
    rw [hD, hD1def, hdUdef]
  by_cases heU : 0 ≤ eU
  · left
    rw [hE1']
    have h : 0 ≤ (U - 1) * eU := mul_nonneg (by linarith) heU
    linarith
  by_cases hdU : 0 ≤ dU
  · right; left
    rw [hD']
    have h : 0 ≤ (U - 1) * dU := mul_nonneg (by linarith) hdU
    linarith
  by_cases hd0 : d = 0
  · right; left
    have hUv : U = 1 := by rw [hUdef, hd0]; norm_num
    rw [hD', hUv]; norm_num; linarith
  push_neg at heU hdU
  have hd1 : 1 ≤ d := by omega
  have hYA : 2 * c < Y * (c + 2) := by
    rw [heUdef] at heU
    have h2 : 2 * c - Y * (c + 2) < 0 := by
      rcases mul_neg_iff.mp heU with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith
    linarith
  have hYAV : Y * ((c + 2) * V - 2 + c) < 2 * c := by
    rw [hdUdef] at hdU
    have h2 : -2 * c + Y * ((c + 2) * V - 2 + c) < 0 := by
      rcases mul_neg_iff.mp hdU with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith [hXpos]
    linarith
  have hs1 : s ≤ 1 := by
    by_contra hs
    push_neg at hs
    have hVge : 9 / 4 ≤ V := by
      rw [hVdef]
      calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (3 / 2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
    have h1 : (c + 2) * V - 2 + c < c + 2 := by
      have h2 : Y * ((c + 2) * V - 2 + c) < Y * (c + 2) := lt_trans hYAV hYA
      exact lt_of_mul_lt_mul_left h2 hYpos.le
    have h3 : (c + 2) * (V - 1) < 2 - c := by linarith
    have h4 : (5 / 2 : ℝ) ≤ (c + 2) * (V - 1) := by
      calc (5 / 2 : ℝ) = 2 * (5 / 4) := by norm_num
        _ ≤ (c + 2) * (V - 1) :=
            mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  -- weighted-combo setup
  set M1 : ℝ := 4 - X * (2 - c) - 2 * c * X - (c + 2) * P * V + 2 * c * V
    + X * Y * (2 - c) * (V - 1) with hM1def
  set mU : ℝ := -2 * c * X + 2 * c * V + X * Y * (2 - c) * (V - 1) with hmUdef
  have hM : ∀ (had : a ≤ d),
      acdeTop c s a d δ - ecda c s a d δ = M1 + (U - 1) * mU := by
    intro had
    have h := acdeTop_sub_ecda (c := c) (s := s) (a := a) (d := d) (δ := δ) had
    simp only [← hXdef, ← hYdef, ← hUdef, ← hVdef, ← hPdef] at h
    rw [h, hM1def, hmUdef]
  have hXP : X * P = (3 / 4 : ℝ) ^ a := by
    rw [hXdef, hPdef, ← mul_pow]; norm_num
  have hweighted : ∀ (had : a ≤ d), 0 < mU →
      0 ≤ mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) →
      1 / 2 ≤ deac c s a d δ - ecda c s a d δ
        ∨ (a ≤ d ∧ 1 / 2 ≤ acdeTop c s a d δ - ecda c s a d δ) := by
    intro had hmUpos hE
    by_cases hDnn : 1 / 2 ≤ deac c s a d δ - ecda c s a d δ
    · exact Or.inl hDnn
    · right
      refine ⟨had, ?_⟩
      by_contra hMneg
      push_neg at hMneg hDnn
      have hsum : mU * ((deac c s a d δ - ecda c s a d δ) - 1 / 2)
          + (-dU) * ((acdeTop c s a d δ - ecda c s a d δ) - 1 / 2)
          = mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) := by
        rw [hD', hM had]; ring
      have hneg1 : mU * ((deac c s a d δ - ecda c s a d δ) - 1 / 2) < 0 :=
        mul_neg_of_pos_of_neg hmUpos (by linarith)
      have hneg2 : (-dU) * ((acdeTop c s a d δ - ecda c s a d δ) - 1 / 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
  have hXU : d < a → X * U ≤ 3 / 8 := by
    intro hda
    have hsplit : X * U = (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) := by
      rw [hXdef, hUdef]
      have haa : a = d + (a - d) := by omega
      conv_lhs => rw [haa, pow_add]
      rw [show (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) * (3 / 2 : ℝ) ^ d
          = ((1 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ (a - d) by ring,
        ← mul_pow]
      norm_num
    rw [hsplit]
    have h1 : (3 / 4 : ℝ) ^ d ≤ 3 / 4 := by
      calc (3 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
        _ = 3 / 4 := by norm_num
    have h2 : (1 / 2 : ℝ) ^ (a - d) ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ (a - d) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    calc (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)
        ≤ (3 / 4) * (1 / 2) := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 3 / 8 := by norm_num
  interval_cases s <;> interval_cases δ
  · exact absurd ⟨rfl, rfl⟩ hnot
  · -- (0,1)
    have hYv : Y = 1 / 2 := by rw [hYdef]; norm_num
    have hVv : V = 1 := by rw [hVdef]; norm_num
    have hc23 : c < 2 / 3 := by rw [hYv] at hYA; linarith
    have hdUv : dU = -c * X := by rw [hdUdef, hYv, hVv]; ring
    have hcpos : 0 < c := by
      rw [hdUv] at hdU
      nlinarith [hXpos, hdU]
    by_cases hda : d < a
    · right; left
      have ha2 : 2 ≤ a := by omega
      have hXle14 : X ≤ 1 / 4 := by
        rw [hXdef]
        calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
          _ = 1 / 4 := by norm_num
      have hD1ge : 3 / 4 ≤ D1 := by
        rw [hD1def, hYv]
        nlinarith [hcpos, hXle14, hXpos,
          mul_le_mul_of_nonneg_left (show (3:ℝ) / 4 ≤ 1 - X by linarith)
            (show (0:ℝ) ≤ c + 2 by linarith)]
      rw [hD', hdUv]
      have hsub : (U - 1) * (c * X) ≤ 1 / 4 := by
        have h1 : (U - 1) * (c * X) ≤ c * (X * U) := by
          nlinarith [hXpos, hcpos, hU1]
        have h2 : c * (X * U) ≤ (2 / 3) * (3 / 8) :=
          mul_le_mul hc23.le (hXU hda) (by positivity) (by norm_num)
        linarith
      nlinarith [hD1ge, hsub]
    · push_neg at hda
      have ha2 : 2 ≤ a := by
        by_contra h
        push_neg at h
        interval_cases a
        exact hexc ⟨rfl, rfl, rfl, hd1⟩
      have hmUv : mU = 2 * c * (1 - X) := by rw [hmUdef, hYv, hVv]; ring
      have hD1v : D1 = (c + 2) * (1 - X) / 2 := by rw [hD1def, hYv]; ring
      have hM1v : M1 = 4 + 2 * c - X * (2 + c) - (c + 2) * P := by
        rw [hM1def, hYv, hVv]; ring
      have hmUpos : 0 < mU := by
        rw [hmUv]
        exact mul_pos (mul_pos (by norm_num) hcpos) (by linarith)
      have hE : 0 ≤ mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) := by
        by_cases ha2' : a = 2
        · have hXv : X = 1 / 4 := by rw [hXdef, ha2']; norm_num
          have hPv : P = 9 / 4 := by rw [hPdef, ha2']; norm_num
          have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) = 7 * c ^ 2 / 16 := by
            rw [hmUv, hD1v, hdUv, hM1v, hXv, hPv]; ring
          rw [heq]; positivity
        by_cases ha3 : a = 3
        · have hXv : X = 1 / 8 := by rw [hXdef, ha3]; norm_num
          have hPv : P = 27 / 8 := by rw [hPdef, ha3]; norm_num
          have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
              = c * (37 * c + 14) / 64 := by
            rw [hmUv, hD1v, hdUv, hM1v, hXv, hPv]; ring
          rw [heq]; positivity
        · have ha4 : 4 ≤ a := by omega
          have hXle16 : X ≤ 1 / 16 := by
            rw [hXdef]
            calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 4 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) ha4
              _ = 1 / 16 := by norm_num
          have hqle : (3 / 4 : ℝ) ^ a ≤ 81 / 256 := by
            calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 4 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) ha4
              _ = 81 / 256 := by norm_num
          have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
              = c * ((c + 2) * ((1 - X) ^ 2 - X * P) - (1 - X)
                  + X * (7 / 2 + 2 * c - X * (2 + c))) := by
            rw [hmUv, hD1v, hdUv, hM1v]; ring
          rw [heq]
          apply mul_nonneg hcpos.le
          have hcoeff : 9 / 16 ≤ (1 - X) ^ 2 - X * P := by
            rw [hXP]
            nlinarith [hXle16, hXpos, hqle, sq_nonneg (1 - X - 15 / 16)]
          have hterm1 : 9 / 8 ≤ (c + 2) * ((1 - X) ^ 2 - X * P) := by
            calc (9:ℝ) / 8 = 2 * (9 / 16) := by norm_num
              _ ≤ (c + 2) * ((1 - X) ^ 2 - X * P) :=
                  mul_le_mul (by linarith) hcoeff (by norm_num) (by linarith)
          have hterm3 : 0 ≤ X * (7 / 2 + 2 * c - X * (2 + c)) := by
            apply mul_nonneg hXpos.le
            nlinarith [hXle16, hcpos, hc23,
              mul_le_mul_of_nonneg_right hXle16 (show (0:ℝ) ≤ 2 + c by linarith)]
          linarith
      rcases hweighted hda hmUpos hE with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · -- (1,0): contradiction
    exfalso
    have hYv : Y = 1 / 2 := by rw [hYdef]; norm_num
    have hVv : V = 3 / 2 := by rw [hVdef]; norm_num
    rw [hYv] at hYA
    rw [hYv, hVv] at hYAV
    nlinarith
  · -- (1,1)
    have hYv : Y = 1 / 4 := by rw [hYdef]; norm_num
    have hVv : V = 3 / 2 := by rw [hVdef]; norm_num
    have hc27 : c < 2 / 7 := by rw [hYv] at hYA; linarith
    have hc211 : 2 / 11 < c := by
      rw [hYv, hVv] at hYAV; nlinarith
    have hdUv : dU = X * (2 - 11 * c) / 8 := by
      rw [hdUdef, hYv, hVv]; ring
    by_cases hda : d < a
    · right; left
      have ha2 : 2 ≤ a := by omega
      have hXle14 : X ≤ 1 / 4 := by
        rw [hXdef]
        calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
          _ = 1 / 4 := by norm_num
      have hD1ge : 9 / 8 ≤ D1 := by
        rw [hD1def, hYv]
        nlinarith [hc211, hXle14, hXpos,
          mul_le_mul_of_nonneg_left (show (3:ℝ) / 4 ≤ 1 - X by linarith)
            (show (0:ℝ) ≤ c + 2 by linarith)]
      rw [hD', hdUv]
      have hsub : (U - 1) * (X * (11 * c - 2) / 8) ≤ 3 / 56 := by
        have h1 : (U - 1) * (X * (11 * c - 2) / 8) ≤ (X * U) * (11 * c - 2) / 8 := by
          nlinarith [hXpos, hU1, hc211]
        have h2 : (X * U) * (11 * c - 2) / 8 ≤ (3 / 8) * (8 / 7) / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul (hXU hda) (by linarith) (by linarith) (by norm_num)
        linarith
      nlinarith [hD1ge, hsub]
    · push_neg at hda
      have hmUv : mU = 3 * c + X * (2 - 17 * c) / 8 := by
        rw [hmUdef, hYv, hVv]; ring
      have hD1v : D1 = 3 * (c + 2) * (1 - X) / 4 := by
        rw [hD1def, hYv]; ring
      have hM1v : M1 = 4 + 3 * c - X * (14 + 9 * c) / 8
          - 3 * (c + 2) * P / 2 := by
        rw [hM1def, hYv, hVv]; ring
      have hmUpos : 0 < mU := by
        rw [hmUv]
        nlinarith [hc211, hc27, hXle, hXpos,
          mul_le_mul_of_nonneg_right hXle (show (0:ℝ) ≤ 17 * c - 2 by linarith)]
      have hE : 0 ≤ mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) := by
        by_cases ha1' : a = 1
        · have hXv : X = 1 / 2 := by rw [hXdef, ha1']; norm_num
          have hPv : P = 3 / 2 := by rw [hPdef, ha1']; norm_num
          have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
              = (219 * c ^ 2 - 200 * c + 68) / 256 := by
            rw [hmUv, hD1v, hdUv, hM1v, hXv, hPv]; ring
          rw [heq]
          nlinarith [hc211, hc27, sq_nonneg (c - 2 / 7),
            mul_pos (show (0:ℝ) < 2 / 7 - c by linarith)
              (show (0:ℝ) < 219 * c + 100 by linarith)]
        by_cases ha2' : a = 2
        · have hXv : X = 1 / 4 := by rw [hXdef, ha2']; norm_num
          have hPv : P = 9 / 4 := by rw [hPdef, ha2']; norm_num
          have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
              = 3 * (397 * c ^ 2 + 120 * c + 92) / 1024 := by
            rw [hmUv, hD1v, hdUv, hM1v, hXv, hPv]; ring
          rw [heq]; positivity
        · have ha3 : 3 ≤ a := by omega
          have hXle18 : X ≤ 1 / 8 := by
            rw [hXdef]
            calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 3 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) ha3
              _ = 1 / 8 := by norm_num
          have hqle : X * P ≤ 27 / 64 := by
            rw [hXP]
            calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 3 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) ha3
              _ = 27 / 64 := by norm_num
          have hmUge : 1 / 2 ≤ mU := by
            rw [hmUv]
            nlinarith [hc211, hc27, hXle18, hXpos,
              mul_le_mul_of_nonneg_right hXle18
                (show (0:ℝ) ≤ 17 * c - 2 by linarith)]
          have hD1ge : 13 / 16 ≤ D1 - 1 / 2 := by
            rw [hD1v]
            nlinarith [hc211, hXle18,
              mul_le_mul_of_nonneg_left (show (7:ℝ) / 8 ≤ 1 - X by linarith)
                (show (0:ℝ) ≤ 3 * (c + 2) / 4 by linarith)]
          have hT1 : 13 / 32 ≤ mU * (D1 - 1 / 2) := by
            calc (13:ℝ) / 32 = (1 / 2) * (13 / 16) := by norm_num
              _ ≤ mU * (D1 - 1 / 2) :=
                  mul_le_mul hmUge hD1ge (by norm_num) (by linarith)
          have hmid : 0 ≤ (-dU) * (7 / 2 + 3 * c - X * (14 + 9 * c) / 8) := by
            apply mul_nonneg (by linarith)
            nlinarith [hXle18, hc211, hc27,
              mul_le_mul_of_nonneg_right hXle18
                (show (0:ℝ) ≤ 14 + 9 * c by linarith)]
          have hneg : (-dU) * (3 * (c + 2) * P / 2) ≤ 81 / 392 := by
            have hprod : (11 * c - 2) * (c + 2) ≤ 128 / 49 := by
              nlinarith [hc211, hc27,
                mul_pos (show (0:ℝ) < 2 / 7 - c by linarith)
                  (show (0:ℝ) < 11 * c + 162 / 7 by linarith)]
            have heq : (-dU) * (3 * (c + 2) * P / 2)
                = 3 * (X * P) / 16 * ((11 * c - 2) * (c + 2)) := by
              rw [hdUv]; ring
            rw [heq]
            calc 3 * (X * P) / 16 * ((11 * c - 2) * (c + 2))
                ≤ 3 * (27 / 64) / 16 * (128 / 49) :=
                  mul_le_mul (by linarith [hqle]) hprod
                    (by nlinarith [hc211]) (by norm_num)
              _ = 81 / 392 := by norm_num
          have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
              = mU * (D1 - 1 / 2)
                + (-dU) * (7 / 2 + 3 * c - X * (14 + 9 * c) / 8)
                - (-dU) * (3 * (c + 2) * P / 2) := by
            rw [hM1v]; ring
          rw [heq]
          linarith [hT1, hmid, hneg]
      rcases hweighted hda hmUpos hE with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-- Exceptional `(s,δ,a) = (0,1,1)`, `d ≥ 1`: one of the `s' = 1` partners
`ACDE(1)`, `DEAC(1)` beats `ECDA(0)` by at least `1/2`. -/
theorem gap_011 {c : ℝ} {d : ℕ} (hd1 : 1 ≤ d) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    1 / 2 ≤ partnerACDE c 1 d 1 1 - ecda c 0 1 d 1
      ∨ 1 / 2 ≤ partnerDEAC c 1 d 1 1 - ecda c 0 1 d 1 := by
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  have hUge : 3 / 2 ≤ U := by
    rw [hUdef]
    calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
  have hUd : (3 / 2 : ℝ) ^ (d - 1) = 2 * U / 3 := by
    rw [hUdef]
    have h : d = (d - 1) + 1 := by omega
    conv_rhs => rw [h, pow_add]
    norm_num
    ring
  have hACDE : partnerACDE c 1 d 1 1 - ecda c 0 1 d 1 = c * (U - 1) := by
    unfold partnerACDE ecda blockA blockC blockD blockE
    rw [hUd]
    simp only [← hUdef]
    ring
  have hDEAC : partnerDEAC c 1 d 1 1 - ecda c 0 1 d 1
      = 3 / 4 + c * (7 - 4 * U) / 8 := by
    unfold partnerDEAC ecda blockA blockC blockD blockE
    rw [hUd]
    simp only [← hUdef]
    ring
  by_cases h : 1 / 2 ≤ c * (U - 1)
  · exact Or.inl (by rw [hACDE]; exact h)
  · right
    rw [hDEAC]
    push_neg at h
    by_cases hU7 : 4 * U ≤ 7
    · nlinarith [hc0, hUge]
    · push_neg at hU7
      have h1 : c * (4 * U - 7) ≤ 2 := by
        have h2 : c * (4 * U - 7) < (4 * U - 7) / (2 * (U - 1)) := by
          rw [lt_div_iff₀ (by linarith : (0:ℝ) < 2 * (U - 1))]
          nlinarith [h, hU7]
        have h3 : (4 * U - 7) / (2 * (U - 1)) ≤ 2 := by
          rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * (U - 1))]
          linarith
        linarith
      nlinarith [h1]

/-- Uniform ECDA gap `≥ 1/2`, `δ ∈ {0,1}`: some partner
`ACDE/DEAC/EACD` at some `s' ≤ min(r,k)` beats `ECDA(s)` by at least `1/2`,
for `a = r - s ≥ 1`, not `s = δ = 0`, `0 ≤ c < 2`.  This is the
existence form of `max_{s'} {ACDE,DEAC,EACD}(s') - ECDA(s) ≥ 1/2`. -/
theorem ecda_gap_half {c : ℝ} {r k s δ : ℕ}
    (hδ : δ ≤ 1) (hsr : s ≤ r) (hsk : s ≤ k) (ha : 1 ≤ r - s)
    (hnot : ¬ (s = 0 ∧ δ = 0)) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    ∃ sp, sp ≤ min r k ∧
      (1 / 2 ≤ partnerACDE c r k δ sp - ecda c s (r - s) (k - s) δ
        ∨ 1 / 2 ≤ partnerDEAC c r k δ sp - ecda c s (r - s) (k - s) δ
        ∨ 1 / 2 ≤ partnerEACD c r k δ sp - ecda c s (r - s) (k - s) δ) := by
  obtain ⟨a, rfl⟩ : ∃ a, r = s + a := ⟨r - s, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = s + d := ⟨k - s, by omega⟩
  have ha1 : 1 ≤ a := by
    have h : s + a - s = a := Nat.add_sub_cancel_left s a
    omega
  have hsub1 : s + a - s = a := Nat.add_sub_cancel_left s a
  have hsub2 : s + d - s = d := Nat.add_sub_cancel_left s d
  by_cases hexc : s = 0 ∧ δ = 1 ∧ a = 1 ∧ 1 ≤ d
  · obtain ⟨rfl, rfl, rfl, hd1⟩ := hexc
    refine ⟨1, by omega, ?_⟩
    rw [hsub1, hsub2]
    simp only [zero_add]
    rcases gap_011 hd1 hc0 hc2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hcore := gap_core (c := c) (s := s) (a := a) (d := d) (δ := δ)
      hδ ha1 hnot hc0 hc2 hexc
    rw [hsub1, hsub2]
    rcases hcore with h | h | ⟨had, h⟩
    · refine ⟨s, by omega, Or.inr (Or.inr ?_)⟩
      unfold partnerEACD
      rw [hsub1, hsub2]
      exact h
    · refine ⟨s, by omega, Or.inr (Or.inl ?_)⟩
      unfold partnerDEAC
      rw [hsub1, hsub2]
      exact h
    · refine ⟨s + a, by omega, Or.inl ?_⟩
      unfold partnerACDE
      have h1 : s + a - (s + a) = 0 := Nat.sub_self _
      have h2 : s + d - (s + a) = d - a := by omega
      rw [h1, h2]
      exact h

#print axioms gap_core
#print axioms gap_011
#print axioms ecda_gap_half

end EcdaGapHalf
