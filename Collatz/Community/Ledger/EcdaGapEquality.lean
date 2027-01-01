import Mathlib
import Collatz.Community.Ledger.EcdaElimination

set_option maxHeartbeats 12800000

namespace EcdaGapEquality

open EcdaElimination

/-- Exceptional `a = 1`, `s = 0`: one of the `s' = 1` partners beats
`ECDA(0)` by at least `1/2`, for every `δ ≥ 1` (so `Y = 2^-δ ≤ 1/2`). -/
theorem gap_a1_s0_strict {c : ℝ} {d δ : ℕ} (hd1 : 1 ≤ d) (hδ1 : 1 ≤ δ)
    (hc0 : 0 < c) (hc2 : c < 2) :
    1 / 2 < partnerACDE c 1 d δ 1 - ecda c 0 1 d δ
      ∨ 1 / 2 < partnerDEAC c 1 d δ 1 - ecda c 0 1 d δ := by
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  set Y : ℝ := (1 / 2 : ℝ) ^ δ with hYdef
  have hUge : 3 / 2 ≤ U := by
    rw [hUdef]
    calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
  have hYpos : 0 < Y := by positivity
  have hYle : Y ≤ 1 / 2 := by
    rw [hYdef]
    calc (1 / 2 : ℝ) ^ δ ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ1
      _ = 1 / 2 := by norm_num
  have hUd : (3 / 2 : ℝ) ^ (d - 1) = 2 * U / 3 := by
    rw [hUdef]
    have h : d = (d - 1) + 1 := by omega
    conv_rhs => rw [h, pow_add]
    norm_num
    ring
  have hY1 : (1 / 2 : ℝ) ^ (1 + δ) = Y / 2 := by
    rw [hYdef, pow_add]; norm_num; ring
  have hACDE : partnerACDE c 1 d δ 1 - ecda c 0 1 d δ = c * (U - 1) := by
    unfold partnerACDE ecda blockA blockC blockD blockE
    rw [hUd, hY1]
    simp only [← hUdef, ← hYdef]
    ring
  have hDEAC : partnerDEAC c 1 d δ 1 - ecda c 0 1 d δ
      = (1 - Y / 2) + c * (-(1 - Y) * U + 3 / 2 - 5 * Y / 4) := by
    unfold partnerDEAC ecda blockA blockC blockD blockE
    rw [hUd, hY1]
    simp only [← hUdef, ← hYdef]
    ring
  by_cases h : 1 / 2 < c * (U - 1)
  · exact Or.inl (by rw [hACDE]; exact h)
  · right
    rw [hDEAC]
    push_neg at h
    have heq : (1 - Y / 2) + c * (-(1 - Y) * U + 3 / 2 - 5 * Y / 4) - 1 / 2
        = (1 - Y) * (1 / 2 - c * (U - 1)) + c * (1 / 2 - Y / 4) := by ring
    have h1 : 0 ≤ (1 - Y) * (1 / 2 - c * (U - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    have h3 : 0 < c * (1 / 2 - Y / 4) :=
      mul_pos hc0 (by linarith)
    linarith [heq, h1, h3]

/-- Exceptional `a = 1`, `s = 1`, `δ ≥ 1` (so `g = 1 + δ ≥ 2`,
`Y = 2^-g ≤ 1/4`), in the remaining branch `c * (2 - Y) < 2 * Y`:
one of the `s' = 2` partners beats `ECDA(1)` by at least `1/2`. -/
theorem gap_a1_s1_strict {c : ℝ} {d δ : ℕ} (hd1 : 1 ≤ d) (hδ1 : 1 ≤ δ)
    (hc0 : 0 ≤ c) (hc2 : c < 2)
    (hchi : c * (2 - (1 / 2 : ℝ) ^ (1 + δ)) < 2 * (1 / 2 : ℝ) ^ (1 + δ)) :
    1 / 2 < partnerACDE c 2 (1 + d) δ 2 - ecda c 1 1 d δ
      ∨ 1 / 2 < partnerDEAC c 2 (1 + d) δ 2 - ecda c 1 1 d δ := by
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  set Y : ℝ := (1 / 2 : ℝ) ^ (1 + δ) with hYdef
  have hUge : 3 / 2 ≤ U := by
    rw [hUdef]
    calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
  have hYpos : 0 < Y := by positivity
  have hYle : Y ≤ 1 / 4 := by
    rw [hYdef]
    calc (1 / 2 : ℝ) ^ (1 + δ) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hUd : (3 / 2 : ℝ) ^ (1 + d - 2) = 2 * U / 3 := by
    have h1 : 1 + d - 2 = d - 1 := by omega
    rw [h1, hUdef]
    have h : d = (d - 1) + 1 := by omega
    conv_rhs => rw [h, pow_add]
    norm_num
    ring
  have hY2 : (1 / 2 : ℝ) ^ (2 + δ) = Y / 2 := by
    rw [hYdef]
    have h : 2 + δ = (1 + δ) + 1 := by omega
    rw [h, pow_add]; norm_num; ring
  have hACDE : partnerACDE c 2 (1 + d) δ 2 - ecda c 1 1 d δ
      = (U * Y / 2 - 3 / 2) + c * (2 * U - U * Y / 4 - 7 / 4) := by
    unfold partnerACDE ecda blockA blockC blockD blockE
    rw [hUd, hY2]
    simp only [← hUdef, ← hYdef]
    ring
  have hDEAC : partnerDEAC c 2 (1 + d) δ 2 - ecda c 1 1 d δ
      = (U * Y / 2 - 5 * Y / 4 + 1)
        + c * (5 * U * Y / 4 - U - 13 * Y / 8 + 3 / 2) := by
    unfold partnerDEAC ecda blockA blockC blockD blockE
    rw [hUd, hY2]
    simp only [← hUdef, ← hYdef]
    ring
  set pf : ℝ := 2 * U - U * Y / 4 - 7 / 4 with hpfdef
  set pg : ℝ := 5 * U * Y / 4 - U - 13 * Y / 8 + 3 / 2 with hpgdef
  have hpf : 0 < pf := by
    rw [hpfdef]
    have h1 : U * Y / 4 ≤ U / 16 := by
      have h2 : U * Y ≤ U * (1 / 4) :=
        mul_le_mul_of_nonneg_left hYle (by linarith)
      linarith
    linarith
  by_cases hpg : 0 ≤ pg
  · right
    rw [hDEAC]
    have h1 : 0 ≤ c * pg := mul_nonneg hc0 hpg
    have h2 : 0 ≤ U * Y / 2 := by positivity
    rw [← hpgdef] at *
    linarith
  push_neg at hpg
  by_cases hUY : U * Y ≤ 1
  · right
    rw [hDEAC]
    have hchi' : c < 2 * Y / (2 - Y) := by
      rw [lt_div_iff₀ (by linarith : (0:ℝ) < 2 - Y)]
      linarith [hchi]
    have heq : (U * Y / 2 - 5 * Y / 4 + 1) + c * pg - 1 / 2
        = (1 - 2 * Y ^ 2 - U * Y * (1 - 2 * Y)) / (2 - Y)
          + pg * (c - 2 * Y / (2 - Y)) := by
      rw [hpgdef]
      have hY2ne : (2 - Y) ≠ 0 := by linarith
      field_simp
      ring
    have hnum : 0 ≤ 1 - 2 * Y ^ 2 - U * Y * (1 - 2 * Y) := by
      have h1 : (1:ℝ) - 2 * Y ^ 2 - U * Y * (1 - 2 * Y)
          = (1 - U * Y) + 2 * Y ^ 2 * (U - 1) := by ring
      rw [h1]
      have h2 : 0 ≤ 2 * Y ^ 2 * (U - 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hterm1 : 0 ≤ (1 - 2 * Y ^ 2 - U * Y * (1 - 2 * Y)) / (2 - Y) :=
      div_nonneg hnum (by linarith)
    have hterm2 : 0 < pg * (c - 2 * Y / (2 - Y)) :=
      mul_pos_of_neg_of_neg hpg (by linarith)
    linarith [heq, hterm1, hterm2]
  · push_neg at hUY
    by_contra hcon
    push_neg at hcon
    rw [hACDE] at hcon
    rw [hDEAC] at hcon
    obtain ⟨hf, hg⟩ := hcon
    have hN : -pg * ((U * Y / 2 - 3 / 2) + c * pf - 1 / 2)
        + pf * ((U * Y / 2 - 5 * Y / 4 + 1) + c * pg - 1 / 2)
        = (2 - Y) * (12 * U ^ 2 * Y - 18 * U * Y - 8 * U + 17) / 16 := by
      rw [hpfdef, hpgdef]; ring
    have hneg : -pg * ((U * Y / 2 - 3 / 2) + c * pf - 1 / 2)
        + pf * ((U * Y / 2 - 5 * Y / 4 + 1) + c * pg - 1 / 2) ≤ 0 := by
      have h1 : -pg * ((U * Y / 2 - 3 / 2) + c * pf - 1 / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2 : pf * ((U * Y / 2 - 5 * Y / 4 + 1) + c * pg - 1 / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpf.le (by linarith)
      linarith
    have hinner : 0 < 12 * U ^ 2 * Y - 18 * U * Y - 8 * U + 17 := by
      set t : ℝ := U * Y with htdef
      have ht1 : 1 < t := hUY
      have hYinv : 4 ≤ 1 / Y := by
        rw [le_div_iff₀ hYpos]
        nlinarith [hYle]
      have hnum : 0 ≤ 12 * t ^ 2 - 8 * t := by nlinarith [ht1]
      have hbound : 4 * (12 * t ^ 2 - 8 * t) ≤ (12 * t ^ 2 - 8 * t) / Y := by
        rw [div_eq_mul_inv]
        have hYinv' : (4:ℝ) ≤ Y⁻¹ := by rw [← one_div]; exact hYinv
        calc 4 * (12 * t ^ 2 - 8 * t) = (12 * t ^ 2 - 8 * t) * 4 := by ring
          _ ≤ (12 * t ^ 2 - 8 * t) * Y⁻¹ :=
              mul_le_mul_of_nonneg_left hYinv' hnum
      have heq2 : 12 * U ^ 2 * Y - 18 * U * Y - 8 * U + 17
          = (12 * t ^ 2 - 8 * t) / Y - 18 * t + 17 := by
        rw [htdef]
        field_simp
        ring
      rw [heq2]
      nlinarith [hbound, ht1, sq_nonneg (t - 1)]
    have hpos : 0 < (2 - Y) * (12 * U ^ 2 * Y - 18 * U * Y - 8 * U + 17) / 16 :=
      div_pos (mul_pos (by linarith) hinner) (by norm_num)
    linarith [hN, hneg, hpos]

/-- Core uniform ECDA gap `≥ 1/2` for ALL `δ` with `g = s + δ ≥ 1`,
`a ≥ 1`, `0 ≤ c < 2`: one of the same-count partners `EACD(s)`,
`DEAC(s)`, or (when `a ≤ d`) `ACDE(s+a)` beats `ECDA(s)` by at least
`1/2`; in the exceptional `a = 1`, `d ≥ 1` remaining branch the partner
is at `s' = s + 1` instead.  This extends the `δ ≤ 1` form
(`EcdaGapHalf.gap_core`) to every `δ`. -/
theorem gap_core_eq {c : ℝ} {s a d δ : ℕ}
    (hg : 1 ≤ s + δ) (ha1 : 1 ≤ a) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    1 / 2 < eacd c s a d δ - ecda c s a d δ
      ∨ 1 / 2 < deac c s a d δ - ecda c s a d δ
      ∨ (a ≤ d ∧ 1 / 2 < acdeTop c s a d δ - ecda c s a d δ)
      ∨ (a = 1 ∧ 1 ≤ d ∧
          (1 / 2 < partnerACDE c (s + 1) (s + d) δ (s + 1) - ecda c s a d δ
            ∨ 1 / 2 < partnerDEAC c (s + 1) (s + d) δ (s + 1)
                - ecda c s a d δ))
      ∨ (c = 0 ∧ a = 1 ∧ s + δ = 1 ∧ d = 0) := by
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
    rw [hYdef]
    calc (1 / 2 : ℝ) ^ (s + δ) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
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
  have hparams : D1 = 1 / 2 → c = 0 ∧ a = 1 ∧ s + δ = 1 := by
    intro hD1eq
    have hexp : D1 - 1 / 2
        = c / 4 + (c + 2) * ((1 / 2 - X) + (1 / 2 - Y)) / 2
          + (c + 2) * (1 / 2 - X) * (1 / 2 - Y) := by
      rw [hD1def]; ring
    have ht1 : 0 ≤ c / 4 := by linarith
    have ht2 : 0 ≤ (c + 2) * ((1 / 2 - X) + (1 / 2 - Y)) / 2 := by
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg (by linarith) (by linarith)
    have ht3 : 0 ≤ (c + 2) * (1 / 2 - X) * (1 / 2 - Y) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hc0' : c = 0 := by linarith [hexp, hD1eq, ht1, ht2, ht3]
    have ht2eq : (c + 2) * ((1 / 2 - X) + (1 / 2 - Y)) / 2 = 0 := by
      linarith [hexp, hD1eq, ht1, ht2, ht3, hc0']
    rw [hc0'] at ht2eq
    norm_num at ht2eq
    have hXv : X = 1 / 2 := by linarith [ht2eq, hXle, hYle]
    have hYv : Y = 1 / 2 := by linarith [ht2eq, hXle, hYle]
    have ha1' : a = 1 := by
      by_contra h
      have ha2 : 2 ≤ a := by omega
      have hXle14 : X ≤ 1 / 4 := by
        rw [hXdef]
        calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
          _ = 1 / 4 := by norm_num
      linarith
    have hg1 : s + δ = 1 := by
      by_contra h
      have hg2 : 2 ≤ s + δ := by omega
      have hYle14 : Y ≤ 1 / 4 := by
        rw [hYdef]
        calc (1 / 2 : ℝ) ^ (s + δ) ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hg2
          _ = 1 / 4 := by norm_num
      linarith
    exact ⟨hc0', ha1', hg1⟩
  by_cases heU : 0 ≤ eU
  · left
    rw [hE1']
    have h : 0 ≤ (U - 1) * eU := mul_nonneg (by linarith) heU
    rcases lt_or_eq_of_le hD1 with hlt | heq
    · linarith
    · obtain ⟨hc0', ha1', hg1⟩ := hparams heq.symm
      have hXv : X = 1 / 2 := by rw [hXdef, ha1']; norm_num
      have hYv : Y = 1 / 2 := by rw [hYdef, hg1]; norm_num
      rw [heUdef, hc0', hXv, hYv] at heU
      norm_num at heU
  by_cases hdU : 0 ≤ dU
  · rcases lt_or_eq_of_le hD1 with hlt | heq
    · right; left
      rw [hD']
      have h : 0 ≤ (U - 1) * dU := mul_nonneg (by linarith) hdU
      linarith
    · obtain ⟨hc0', ha1', hg1⟩ := hparams heq.symm
      by_cases hd0 : d = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hc0', ha1', hg1, hd0⟩)))
      have hd1' : 1 ≤ d := by omega
      have hsle : s ≤ 1 := by omega
      interval_cases s
      · -- s = 0, δ = 1: exceptional DEAC(1) diff = 3/4
        have hδv : δ = 1 := by omega
        right; right; right; left
        refine ⟨ha1', hd1', Or.inr ?_⟩
        subst hc0'; subst ha1'; subst hδv
        unfold partnerDEAC ecda blockA blockC blockD blockE
        norm_num
      · -- s = 1, δ = 0: dU = 1/4, U > 1
        have hδv : δ = 0 := by omega
        right; left
        rw [hD', ← heq]
        have hXv : X = 1 / 2 := by rw [hXdef, ha1']; norm_num
        have hYv : Y = 1 / 2 := by rw [hYdef, hg1]; norm_num
        have hVv : V = 3 / 2 := by rw [hVdef]; norm_num
        have hdUv : dU = 1 / 4 := by rw [hdUdef, hc0', hXv, hYv, hVv]; norm_num
        have hUgt : 1 < U := by
          rw [hUdef]
          calc (1:ℝ) < (3 / 2 : ℝ) ^ 1 := by norm_num
            _ ≤ (3 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1'
        rw [hdUv]
        nlinarith [hUgt]
  by_cases hd0 : d = 0
  · have hUv : U = 1 := by rw [hUdef, hd0]; norm_num
    rcases lt_or_eq_of_le hD1 with hlt | heq
    · right; left
      rw [hD', hUv]; norm_num; linarith
    · obtain ⟨hc0', ha1', hg1⟩ := hparams heq.symm
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hc0', ha1', hg1, hd0⟩)))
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
      0 < mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) →
      1 / 2 < deac c s a d δ - ecda c s a d δ
        ∨ (a ≤ d ∧ 1 / 2 < acdeTop c s a d δ - ecda c s a d δ) := by
    intro had hmUpos hE
    by_cases hDnn : 1 / 2 < deac c s a d δ - ecda c s a d δ
    · exact Or.inl hDnn
    · right
      refine ⟨had, ?_⟩
      by_contra hMneg
      push_neg at hMneg hDnn
      have hsum : mU * ((deac c s a d δ - ecda c s a d δ) - 1 / 2)
          + (-dU) * ((acdeTop c s a d δ - ecda c s a d δ) - 1 / 2)
          = mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) := by
        rw [hD', hM had]; ring
      have hneg1 : mU * ((deac c s a d δ - ecda c s a d δ) - 1 / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hmUpos.le (by linarith)
      have hneg2 : (-dU) * ((acdeTop c s a d δ - ecda c s a d δ) - 1 / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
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
  -- `a ≥ 2`, `d < a`: DEAC(s) alone, delta-free
  have hdeac_da : 2 ≤ a → d < a →
      1 / 2 < deac c s a d δ - ecda c s a d δ := by
    intro ha2 hda
    have hXle14 : X ≤ 1 / 4 := by
      rw [hXdef]
      calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
        _ = 1 / 4 := by norm_num
    have hdUbound : -dU ≤ 2 * X * c * (1 - Y) := by
      rw [hdUdef]
      have h1 : (c + 2) * V - 2 + c ≥ 2 * c := by nlinarith [hV1, hc0]
      have h2 : Y * (2 * c) ≤ Y * ((c + 2) * V - 2 + c) :=
        mul_le_mul_of_nonneg_left h1 hYpos.le
      nlinarith [h2, hXpos]
    have hloss : (U - 1) * (-dU) ≤ 3 * c * (1 - Y) / 4 := by
      have h1 : (U - 1) * (-dU) ≤ (U - 1) * (2 * X * c * (1 - Y)) :=
        mul_le_mul_of_nonneg_left hdUbound (by linarith)
      have h2 : (U - 1) * (2 * X * c * (1 - Y)) ≤ 2 * (X * U) * c * (1 - Y) := by
        nlinarith [hXpos, hc0, hYle, hU1,
          mul_nonneg hc0 (show (0:ℝ) ≤ 1 - Y by linarith)]
      have h3 : 2 * (X * U) * c * (1 - Y) ≤ 3 * c * (1 - Y) / 4 := by
        have h4 : X * U ≤ 3 / 8 := hXU hda
        nlinarith [h4, hc0, hYle,
          mul_nonneg hc0 (show (0:ℝ) ≤ 1 - Y by linarith),
          mul_le_mul_of_nonneg_right h4
            (mul_nonneg hc0 (show (0:ℝ) ≤ 1 - Y by linarith))]
      linarith
    have hD1ge : (c + 2) * (3 / 4) * (1 - Y) ≤ D1 := by
      rw [hD1def]
      have h1 : (3:ℝ) / 4 ≤ 1 - X := by linarith
      have h2 : (c + 2) * (3 / 4) ≤ (c + 2) * (1 - X) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    rw [hD']
    nlinarith [hD1ge, hloss, hYle]
  interval_cases s
  · -- s = 0, δ ≥ 1, Y ≤ 1/2, V = 1
    have hδ1 : 1 ≤ δ := by omega
    have hVv : V = 1 := by rw [hVdef]; norm_num
    have hcpos : 0 < c := by
      have hdUv : dU = -2 * X * c * (1 - Y) := by
        rw [hdUdef, hVv]; ring
      rw [hdUv] at hdU
      nlinarith [hXpos, hYle, hdU]
    by_cases ha1' : a = 1
    · right; right; right; left
      refine ⟨ha1', hd1, ?_⟩
      subst ha1'
      have h := gap_a1_s0_strict (c := c) (d := d) (δ := δ) hd1 hδ1 hcpos hc2
      simpa using h
    have ha2 : 2 ≤ a := by omega
    by_cases hda : d < a
    · exact Or.inr (Or.inl (hdeac_da ha2 hda))
    push_neg at hda
    -- weighted, s = 0
    have hdUv : dU = -2 * X * c * (1 - Y) := by rw [hdUdef, hVv]; ring
    have hmUv : mU = 2 * c * (1 - X) := by rw [hmUdef, hVv]; ring
    have hmUpos : 0 < mU := by
      rw [hmUv]
      exact mul_pos (mul_pos (by norm_num) hcpos) (by linarith)
    have hE : 0 < mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) := by
      have hXle14 : X ≤ 1 / 4 := by
        rw [hXdef]
        calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
          _ = 1 / 4 := by norm_num
      have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
          = 2 * c * ((c + 2) * (1 - Y) * (1 - 2 * X - X * P)
              - (1 - X) / 2 + X * (1 - Y) * (7 / 2 + 2 * c)) := by
        rw [hmUv, hdUv, hD1def, hM1def, hVv]; ring
      rw [heq]
      apply mul_pos (mul_pos (by norm_num) hcpos)
      by_cases ha2' : a = 2
      · have hXv : X = 1 / 4 := by rw [hXdef, ha2']; norm_num
        have hPv : P = 9 / 4 := by rw [hPdef, ha2']; norm_num
        rw [hXv, hPv]
        nlinarith [hcpos, hYle, hYpos,
          mul_le_mul_of_nonneg_right (show (1:ℝ) / 2 ≤ 1 - Y by linarith)
            (show (0:ℝ) ≤ 12 + 7 * c by linarith),
          mul_pos hcpos (show (0:ℝ) < 1 - Y by linarith)]
      by_cases ha3 : a = 3
      · have hXv : X = 1 / 8 := by rw [hXdef, ha3]; norm_num
        have hPv : P = 27 / 8 := by rw [hPdef, ha3]; norm_num
        rw [hXv, hPv]
        nlinarith [hcpos, hYle, hYpos,
          mul_le_mul (show (2:ℝ) ≤ c + 2 by linarith)
            (show (1:ℝ) / 2 ≤ 1 - Y by linarith) (by norm_num) (by linarith),
          mul_pos (show (0:ℝ) < 1 - Y by linarith)
            (show (0:ℝ) < 7 / 2 + 2 * c by linarith)]
      · have ha4 : 4 ≤ a := by omega
        have hXle16 : X ≤ 1 / 16 := by
          rw [hXdef]
          calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 4 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha4
            _ = 1 / 16 := by norm_num
        have hqle : X * P ≤ 81 / 256 := by
          rw [hXP]
          calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 4 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha4
            _ = 81 / 256 := by norm_num
        have hcoeff : 143 / 256 ≤ 1 - 2 * X - X * P := by linarith
        have hterm1 : 143 / 256 ≤ (c + 2) * (1 - Y) * (1 - 2 * X - X * P) := by
          have h1 : (1:ℝ) ≤ (c + 2) * (1 - Y) := by
            calc (1:ℝ) = 2 * (1 / 2) := by norm_num
              _ ≤ (c + 2) * (1 - Y) :=
                  mul_le_mul (by linarith) (by linarith) (by norm_num)
                    (by linarith)
          calc (143:ℝ) / 256 = 1 * (143 / 256) := by norm_num
            _ ≤ (c + 2) * (1 - Y) * (1 - 2 * X - X * P) :=
                mul_le_mul h1 hcoeff (by norm_num) (by linarith)
        have hterm3 : 0 < X * (1 - Y) * (7 / 2 + 2 * c) :=
          mul_pos (mul_pos hXpos (by linarith)) (by linarith)
        linarith [hterm1, hterm3, hXpos]
    rcases hweighted hda hmUpos hE with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · -- s = 1, δ ≥ 1, Y ≤ 1/4, V = 3/2
    have hδ1 : 1 ≤ δ := by
      by_contra h
      push_neg at h
      interval_cases δ
      · have hYv : Y = 1 / 2 := by rw [hYdef]; norm_num
        have hVv : V = 3 / 2 := by rw [hVdef]; norm_num
        rw [hYv] at hYA
        rw [hYv, hVv] at hYAV
        nlinarith
    have hVv : V = 3 / 2 := by rw [hVdef]; norm_num
    have hYle14 : Y ≤ 1 / 4 := by
      rw [hYdef]
      calc (1 / 2 : ℝ) ^ (1 + δ) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hdUv : dU = X * (-2 * c + Y * (5 * c + 2) / 2) := by
      rw [hdUdef, hVv]; ring
    have hcpos : 0 < c := by
      rw [hdUv] at hdU
      nlinarith [hXpos, hYpos, hdU, hc0]
    have hchi : c * (2 - Y) < 2 * Y := by linarith [hYA]
    by_cases ha1' : a = 1
    · right; right; right; left
      refine ⟨ha1', hd1, ?_⟩
      subst ha1'
      have hchi' : c * (2 - (1 / 2 : ℝ) ^ (1 + δ))
          < 2 * (1 / 2 : ℝ) ^ (1 + δ) := by
        rw [← hYdef]; exact hchi
      have h := gap_a1_s1_strict (c := c) (d := d) (δ := δ) hd1 hδ1 hc0 hc2 hchi'
      simpa using h
    have ha2 : 2 ≤ a := by omega
    by_cases hda : d < a
    · exact Or.inr (Or.inl (hdeac_da ha2 hda))
    push_neg at hda
    -- weighted, s = 1
    have hmUv : mU = 2 * c * (3 / 2 - X) + X * Y * (2 - c) / 2 := by
      rw [hmUdef, hVv]; ring
    have hXle14 : X ≤ 1 / 4 := by
      rw [hXdef]
      calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
        _ = 1 / 4 := by norm_num
    have hmUpos : 0 < mU := by
      rw [hmUv]
      have h1 : 0 < 2 * c * (3 / 2 - X) :=
        mul_pos (mul_pos (by norm_num) hcpos) (by linarith)
      have h2 : 0 ≤ X * Y * (2 - c) / 2 := by positivity
      linarith
    have hE : 0 < mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2) := by
      by_cases ha2' : a = 2
      · have hXv : X = 1 / 4 := by rw [hXdef, ha2']; norm_num
        have hPv : P = 9 / 4 := by rw [hPdef, ha2']; norm_num
        have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
            = ((100 - 105 * Y + 11 * Y ^ 2) * c ^ 2
              + (40 - 68 * Y - 8 * Y ^ 2) * c + Y * (76 - 28 * Y)) / 64 := by
          rw [hmUv, hdUv, hD1def, hM1def, hVv, hXv, hPv]; ring
        rw [heq]
        apply div_pos _ (by norm_num)
        nlinarith [hcpos, hYpos, hYle14, sq_nonneg c, sq_nonneg Y,
          mul_pos hcpos hYpos]
      by_cases ha3 : a = 3
      · have hXv : X = 1 / 8 := by rw [hXdef, ha3]; norm_num
        have hPv : P = 27 / 8 := by rw [hPdef, ha3]; norm_num
        have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
            = ((476 - 459 * Y + 19 * Y ^ 2) * c ^ 2
              + (440 - 596 * Y - 8 * Y ^ 2) * c + Y * (260 - 60 * Y)) / 256 := by
          rw [hmUv, hdUv, hD1def, hM1def, hVv, hXv, hPv]; ring
        rw [heq]
        apply div_pos _ (by norm_num)
        nlinarith [hcpos, hYpos, hYle14, sq_nonneg c, sq_nonneg Y,
          mul_pos hcpos hYpos]
      by_cases ha4 : a = 4
      · have hXv : X = 1 / 16 := by rw [hXdef, ha4]; norm_num
        have hPv : P = 81 / 16 := by rw [hPdef, ha4]; norm_num
        have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
            = ((2164 - 2049 * Y + 35 * Y ^ 2) * c ^ 2
              + (2536 - 3308 * Y - 8 * Y ^ 2) * c
              + Y * (844 - 124 * Y)) / 1024 := by
          rw [hmUv, hdUv, hD1def, hM1def, hVv, hXv, hPv]; ring
        rw [heq]
        apply div_pos _ (by norm_num)
        nlinarith [hcpos, hYpos, hYle14, sq_nonneg c, sq_nonneg Y,
          mul_pos hcpos hYpos]
      by_cases ha5 : a = 5
      · have hXv : X = 1 / 32 := by rw [hXdef, ha5]; norm_num
        have hPv : P = 243 / 32 := by rw [hPdef, ha5]; norm_num
        have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
            = ((9500 - 9027 * Y + 67 * Y ^ 2) * c ^ 2
              + (12344 - 16004 * Y - 8 * Y ^ 2) * c
              + Y * (2660 - 252 * Y)) / 4096 := by
          rw [hmUv, hdUv, hD1def, hM1def, hVv, hXv, hPv]; ring
        rw [heq]
        apply div_pos _ (by norm_num)
        nlinarith [hcpos, hYpos, hYle14, sq_nonneg c, sq_nonneg Y,
          mul_pos hcpos hYpos]
      · have ha6 : 6 ≤ a := by omega
        have hXle64 : X ≤ 1 / 64 := by
          rw [hXdef]
          calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 6 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha6
            _ = 1 / 64 := by norm_num
        have hqle : X * P ≤ 729 / 4096 := by
          rw [hXP]
          calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 6 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha6
            _ = 729 / 4096 := by norm_num
        have hc27 : c < 2 / 7 := by
          nlinarith [hchi, hYle14, hcpos, hYpos]
        have hmUge : 5 * c / 2 ≤ mU := by
          rw [hmUv]
          have h2 : 0 ≤ X * Y * (2 - c) / 2 := by positivity
          nlinarith [hXle64, hcpos, h2]
        have hD1ge : 5 / 8 ≤ D1 - 1 / 2 := by
          rw [hD1def]
          nlinarith [hcpos, hXle14, hYle14,
            mul_le_mul (show (2:ℝ) ≤ c + 2 by linarith)
              (show (3:ℝ) / 4 ≤ 1 - X by linarith) (by norm_num) (by linarith),
            mul_le_mul_of_nonneg_right
              (mul_le_mul (show (2:ℝ) ≤ c + 2 by linarith)
                (show (3:ℝ) / 4 ≤ 1 - X by linarith) (by norm_num)
                (by linarith))
              (show (0:ℝ) ≤ 1 - Y by linarith)]
        have hdUbound : -dU < 2 * X * c := by
          rw [hdUv]
          nlinarith [hXpos, hYpos, hcpos]
        by_cases hM1 : 1 / 2 ≤ M1
        · have h1 : 0 < mU * (D1 - 1 / 2) :=
            mul_pos hmUpos (by linarith [hD1ge])
          have h2 : 0 ≤ -dU * (M1 - 1 / 2) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        push_neg at hM1
        have hM1bound : 1 / 2 - M1 ≤ (c + 2) * X + 3 * (c + 2) * P / 2 := by
          rw [hM1def, hVv]
          nlinarith [hcpos, hXpos, hYpos,
            mul_nonneg (mul_nonneg hXpos.le hYpos.le)
              (show (0:ℝ) ≤ 2 - c by linarith)]
        have hterm1 : 25 * c / 16 ≤ mU * (D1 - 1 / 2) := by
          calc (25:ℝ) * c / 16 = (5 * c / 2) * (5 / 8) := by ring
            _ ≤ mU * (D1 - 1 / 2) :=
                mul_le_mul hmUge hD1ge (by norm_num) (by linarith)
        have hterm2 : (-dU) * (1 / 2 - M1)
            ≤ 2 * X * c * ((c + 2) * X + 3 * (c + 2) * P / 2) := by
          apply mul_le_mul hdUbound.le hM1bound (by linarith) (by positivity)
        have hterm3 : 2 * X * c * ((c + 2) * X + 3 * (c + 2) * P / 2)
            < 25 * c / 16 := by
          have hA : c + 2 < 16 / 7 := by linarith
          have h1 : 2 * X * c * ((c + 2) * X + 3 * (c + 2) * P / 2)
              = c * (2 * (c + 2) * X ^ 2 + 3 * (c + 2) * (X * P)) := by ring
          rw [h1]
          have h2 : 2 * (c + 2) * X ^ 2 + 3 * (c + 2) * (X * P)
              < 25 / 16 := by
            have hX2 : X ^ 2 ≤ 1 / 4096 := by
              have h := mul_le_mul hXle64 hXle64 hXpos.le (by norm_num)
              rw [pow_two]
              norm_num at h ⊢
              exact h
            have hb1 : 2 * (c + 2) * X ^ 2
                ≤ 2 * (16 / 7) * (1 / 4096) :=
              mul_le_mul (by linarith) hX2 (by positivity) (by norm_num)
            have hb2 : 3 * (c + 2) * (X * P)
                ≤ 3 * (16 / 7) * (729 / 4096) :=
              mul_le_mul (by linarith) hqle
                (by rw [hXP]; positivity) (by norm_num)
            norm_num at hb1 hb2
            linarith
          nlinarith [h2, hcpos]
        have heq : mU * (D1 - 1 / 2) - dU * (M1 - 1 / 2)
            = mU * (D1 - 1 / 2) - (-dU) * (1 / 2 - M1) := by ring
        rw [heq]
        linarith [hterm1, hterm2, hterm3]
    rcases hweighted hda hmUpos hE with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))


/-- Equality classification for the uniform ECDA gap `≥ 1/2`
(`EcdaGapHalfAll.ecda_gap_half_all`): every partner
`ACDE/DEAC/EACD` at every `t ≤ min(r,k)` beats `ECDA(s)` by at most
`1/2` iff `c = 0`, `a = r - s = 1`, `g = s + δ = 1` and `d = k - s = 0`
(in particular `s ≤ 4`, indeed `s ≤ 1` since `δ` is a natural). -/
theorem ecda_gap_eq_half_iff {c : ℝ} {r k s δ : ℕ}
    (hg : 1 ≤ s + δ) (hsr : s ≤ r) (hsk : s ≤ k) (ha : 1 ≤ r - s)
    (hc0 : 0 ≤ c) (hc2 : c < 2) :
    (∀ t, t ≤ min r k →
      partnerACDE c r k δ t - ecda c s (r - s) (k - s) δ ≤ 1 / 2
        ∧ partnerDEAC c r k δ t - ecda c s (r - s) (k - s) δ ≤ 1 / 2
        ∧ partnerEACD c r k δ t - ecda c s (r - s) (k - s) δ ≤ 1 / 2)
      ↔ c = 0 ∧ r - s = 1 ∧ s + δ = 1 ∧ k - s = 0 ∧ s ≤ 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, r = s + a := ⟨r - s, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = s + d := ⟨k - s, by omega⟩
  have ha1 : 1 ≤ a := by
    have h : s + a - s = a := Nat.add_sub_cancel_left s a
    omega
  have hsub1 : s + a - s = a := Nat.add_sub_cancel_left s a
  have hsub2 : s + d - s = d := Nat.add_sub_cancel_left s d
  rw [hsub1, hsub2]
  constructor
  · intro hmax
    have hcore := gap_core_eq (c := c) (s := s) (a := a) (d := d) (δ := δ)
      hg ha1 hc0 hc2
    rcases hcore with h | h | ⟨had, h⟩ | ⟨ha1', hd1, h⟩ | ⟨hc0', ha1', hg1, hd0⟩
    · have hle := (hmax s (by omega)).2.2
      unfold partnerEACD at hle
      rw [hsub1, hsub2] at hle
      unfold eacd at h
      linarith
    · have hle := (hmax s (by omega)).2.1
      unfold partnerDEAC at hle
      rw [hsub1, hsub2] at hle
      unfold deac at h
      linarith
    · have hle := (hmax (s + a) (by omega)).1
      unfold partnerACDE at hle
      have h1 : s + a - (s + a) = 0 := Nat.sub_self _
      have h2 : s + d - (s + a) = d - a := by omega
      rw [h1, h2] at hle
      unfold acdeTop at h
      linarith
    · have hleA := (hmax (s + 1) (by omega)).1
      have hleD := (hmax (s + 1) (by omega)).2.1
      subst ha1'
      rcases h with h | h <;> linarith
    · exact ⟨hc0', ha1', hg1, hd0, by omega⟩
  · rintro ⟨rfl, ha1', hg1, hd0, -⟩
    subst ha1'; subst hd0
    have hsle : s ≤ 1 := by omega
    interval_cases s
    · have hδv : δ = 1 := by omega
      subst hδv
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      unfold partnerACDE partnerDEAC partnerEACD ecda blockA blockC blockD blockE
      norm_num
    · have hδv : δ = 0 := by omega
      subst hδv
      intro t ht
      have ht1 : t ≤ 1 := by omega
      interval_cases t
      · unfold partnerACDE partnerDEAC partnerEACD ecda blockA blockC blockD blockE
        norm_num
      · unfold partnerACDE partnerDEAC partnerEACD ecda blockA blockC blockD blockE
        norm_num

#print axioms gap_a1_s0_strict
#print axioms gap_a1_s1_strict
#print axioms gap_core_eq
#print axioms ecda_gap_eq_half_iff

end EcdaGapEquality
