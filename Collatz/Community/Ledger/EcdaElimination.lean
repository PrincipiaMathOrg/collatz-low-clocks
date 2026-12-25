import Mathlib

set_option maxHeartbeats 3200000

namespace EcdaElimination

/-- Block `A^a`: letter `A x = (x - 2) / 2`, applied `a` times. -/
noncomputable def blockA (a : ℕ) (x : ℝ) : ℝ := (1 / 2 : ℝ) ^ a * x - 2 * (1 - (1 / 2 : ℝ) ^ a)

/-- Block `C^n`: letter `C x = (x + c) / 2`, applied `n` times. -/
noncomputable def blockC (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ n * x + c * (1 - (1 / 2 : ℝ) ^ n)

/-- Block `D^d`: letter `D x = (3x + c) / 2`, applied `d` times. -/
noncomputable def blockD (c : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) ^ d * x + c * ((3 / 2 : ℝ) ^ d - 1)

/-- Block `E^s`: letter `E x = (3x - 2) / 2`, applied `s` times. -/
noncomputable def blockE (s : ℕ) (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) ^ s * x - 2 * ((3 / 2 : ℝ) ^ s - 1)

/-- `ECDA(s)`: counts `E = s, C = s + δ, D = d, A = a`, left to right from `0`. -/
noncomputable def ecda (c : ℝ) (s a d δ : ℕ) : ℝ :=
  blockA a (blockD c d (blockC c (s + δ) (blockE s 0)))

/-- `EACD(s)`, same counts. -/
noncomputable def eacd (c : ℝ) (s a d δ : ℕ) : ℝ :=
  blockD c d (blockC c (s + δ) (blockA a (blockE s 0)))

/-- `DEAC(s)`, same counts. -/
noncomputable def deac (c : ℝ) (s a d δ : ℕ) : ℝ :=
  blockC c (s + δ) (blockA a (blockE s (blockD c d 0)))

/-- `ACDE(s + a)`: the partner at `s' = s + a = r` when `r = s + a`, `k = s + d`,
so its counts are `A = 0, C = s + a + δ, D = d - a, E = s + a`. -/
noncomputable def acdeTop (c : ℝ) (s a d δ : ℕ) : ℝ :=
  blockE (s + a) (blockD c (d - a) (blockC c (s + a + δ) (blockA 0 0)))

/-- Partner `ACDE(s')` for general `r k δ s'`. -/
noncomputable def partnerACDE (c : ℝ) (r k δ sp : ℕ) : ℝ :=
  blockE sp (blockD c (k - sp) (blockC c (sp + δ) (blockA (r - sp) 0)))

/-- Partner `DEAC(s')` for general `r k δ s'`. -/
noncomputable def partnerDEAC (c : ℝ) (r k δ sp : ℕ) : ℝ :=
  blockC c (sp + δ) (blockA (r - sp) (blockE sp (blockD c (k - sp) 0)))

/-- Partner `EACD(s')` for general `r k δ s'`. -/
noncomputable def partnerEACD (c : ℝ) (r k δ sp : ℕ) : ℝ :=
  blockD c (k - sp) (blockC c (sp + δ) (blockA (r - sp) (blockE sp 0)))

theorem eacd_sub_ecda (c : ℝ) (s a d δ : ℕ) :
    eacd c s a d δ - ecda c s a d δ =
      (1 - (1 / 2 : ℝ) ^ a) *
        (2 - c + (3 / 2 : ℝ) ^ d * (2 * c - (1 / 2 : ℝ) ^ (s + δ) * (c + 2))) := by
  unfold eacd ecda blockA blockC blockD blockE
  ring

theorem deac_sub_ecda (c : ℝ) (s a d δ : ℕ) :
    deac c s a d δ - ecda c s a d δ =
      (c + 2) * (1 - (1 / 2 : ℝ) ^ a) * (1 - (1 / 2 : ℝ) ^ (s + δ))
        + ((3 / 2 : ℝ) ^ d - 1) *
          ((1 / 2 : ℝ) ^ a *
            (-2 * c + (1 / 2 : ℝ) ^ (s + δ) *
              ((c + 2) * (3 / 2 : ℝ) ^ s - 2 + c))) := by
  unfold deac ecda blockA blockC blockD blockE
  ring

theorem acdeTop_sub_ecda {c : ℝ} {s a d δ : ℕ} (had : a ≤ d) :
    acdeTop c s a d δ - ecda c s a d δ =
      (4 - (1 / 2 : ℝ) ^ a * (2 - c) - 2 * c * (1 / 2 : ℝ) ^ a
        - (c + 2) * (3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ s + 2 * c * (3 / 2 : ℝ) ^ s
        + (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s + δ) * (2 - c) * ((3 / 2 : ℝ) ^ s - 1))
      + ((3 / 2 : ℝ) ^ d - 1) *
          (-2 * c * (1 / 2 : ℝ) ^ a + 2 * c * (3 / 2 : ℝ) ^ s
            + (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s + δ) * (2 - c) *
              ((3 / 2 : ℝ) ^ s - 1)) := by
  have h1 : s + a + δ = (s + δ) + a := by ring
  have h2 : (3 / 2 : ℝ) ^ (s + a) = (3 / 2 : ℝ) ^ s * (3 / 2 : ℝ) ^ a := pow_add _ _ _
  have h3 : (1 / 2 : ℝ) ^ (s + a + δ) = (1 / 2 : ℝ) ^ (s + δ) * (1 / 2 : ℝ) ^ a := by
    rw [h1, pow_add]
  have h4 : (3 / 2 : ℝ) ^ d = (3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (d - a) := by
    rw [← pow_add, Nat.add_sub_cancel' had]
  unfold acdeTop ecda blockA blockC blockD blockE
  rw [h2, h3]
  linear_combination
    ((3 / 2 : ℝ) ^ s * c * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s + δ) - 2)) * h4

/-- Core elimination: `ECDA(s)` never strictly beats all of
`EACD(s)`, `DEAC(s)`, and (when `a ≤ d`) `ACDE(s + a)`, for `δ ≤ 1`, `0 ≤ c < 2`. -/
theorem ecda_le_core {c : ℝ} {s a d δ : ℕ}
    (hδ : δ ≤ 1) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    ecda c s a d δ ≤ eacd c s a d δ
      ∨ ecda c s a d δ ≤ deac c s a d δ
      ∨ (a ≤ d ∧ ecda c s a d δ ≤ acdeTop c s a d δ) := by
  set X : ℝ := (1 / 2 : ℝ) ^ a with hXdef
  set Y : ℝ := (1 / 2 : ℝ) ^ (s + δ) with hYdef
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set P : ℝ := (3 / 2 : ℝ) ^ a with hPdef
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hU1 : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hV1 : 1 ≤ V := one_le_pow₀ (by norm_num)
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hX1 : X ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hY1 : Y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hE1 := eacd_sub_ecda c s a d δ
  have hD := deac_sub_ecda c s a d δ
  simp only [← hXdef, ← hYdef, ← hUdef, ← hVdef] at hE1 hD
  -- abbreviations for the affine-in-U coefficients
  set D1 : ℝ := (c + 2) * (1 - X) * (1 - Y) with hD1def
  set eU : ℝ := (1 - X) * (2 * c - Y * (c + 2)) with heUdef
  set dU : ℝ := X * (-2 * c + Y * ((c + 2) * V - 2 + c)) with hdUdef
  have hD1nn : 0 ≤ D1 := by
    rw [hD1def]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hE1' : eacd c s a d δ - ecda c s a d δ = D1 + (U - 1) * eU := by
    rw [hE1, hD1def, heUdef]; ring
  have hD' : deac c s a d δ - ecda c s a d δ = D1 + (U - 1) * dU := by
    rw [hD, hD1def, hdUdef]
  have hXhalf : 1 ≤ a → X ≤ 1 / 2 := by
    intro ha
    rw [hXdef]
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 1 / 2 := by norm_num
  have hYhalf : 1 ≤ s + δ → Y ≤ 1 / 2 := by
    intro h
    rw [hYdef]
    calc (1 / 2 : ℝ) ^ (s + δ) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      _ = 1 / 2 := by norm_num
  -- s = δ = 0: DEAC = ECDA
  have hzero : s + δ = 0 → deac c s a d δ = ecda c s a d δ := by
    intro h
    have hs : s = 0 := by omega
    have hδ0 : δ = 0 := by omega
    subst hs; subst hδ0
    unfold deac ecda blockA blockC blockD blockE
    norm_num
  by_cases hc23 : 2 / 3 ≤ c
  · -- c ≥ 2/3: same-s EACD (or DEAC if s = δ = 0)
    by_cases hsd : s + δ = 0
    · exact Or.inr (Or.inl (le_of_eq (hzero hsd).symm))
    · left
      have hYle : Y ≤ 1 / 2 := hYhalf (by omega)
      have h1 : 0 ≤ 2 * c - Y * (c + 2) := by
        have h2 : Y * (c + 2) ≤ (1 / 2) * (c + 2) :=
          mul_le_mul_of_nonneg_right hYle (by linarith)
        linarith
      have h3 : 0 ≤ eacd c s a d δ - ecda c s a d δ := by
        rw [hE1]
        apply mul_nonneg (by linarith)
        have h4 : 0 ≤ U * (2 * c - Y * (c + 2)) :=
          mul_nonneg (by linarith) h1
        linarith
      linarith
  push_neg at hc23
  by_cases hdlt : d < a
  · -- d < a, c < 2/3
    have ha1 : 1 ≤ a := by omega
    have hXle : X ≤ 1 / 2 := hXhalf ha1
    have hXU : X * U ≤ 1 / 2 := by
      have hsplit : X * U = (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) := by
        rw [hXdef, hUdef]
        have haa : a = d + (a - d) := by omega
        conv_lhs => rw [haa, pow_add]
        rw [show (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) * (3 / 2 : ℝ) ^ d
            = ((1 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ (a - d) by ring,
          ← mul_pow]
        norm_num
      rw [hsplit]
      have h1 : (3 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ (a - d) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (a - d) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      calc (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)
          ≤ 1 * (1 / 2) :=
            mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
    by_cases hUY : U * Y ≤ 1 / 2
    · left
      have h3 : 0 ≤ eacd c s a d δ - ecda c s a d δ := by
        rw [hE1]
        apply mul_nonneg (by linarith)
        by_cases hsign : Y * (c + 2) ≤ 2 * c
        · have h4 : 0 ≤ U * (2 * c - Y * (c + 2)) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        · push_neg at hsign
          have h4 : U * (Y * (c + 2) - 2 * c) ≤ 2 - c := by
            have h5 : U * (Y * (c + 2) - 2 * c) ≤ U * (Y * (c + 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith : (0:ℝ) ≤ U)
              linarith
            have h6 : U * (Y * (c + 2)) = (U * Y) * (c + 2) := by ring
            have h7 : (U * Y) * (c + 2) ≤ (1 / 2) * (c + 2) :=
              mul_le_mul_of_nonneg_right hUY (by linarith)
            linarith
          linarith
      linarith
    push_neg at hUY
    -- DEAC partner via lower bound
    right; left
    have hlb : deac c s a d δ - ecda c s a d δ
        = ((c + 2) * (1 - Y) - X * (2 - c) - X * U * (2 * c + Y * (2 - c)))
          + X * Y * ((c + 2) * V * (U - 1) + 4) := by
      rw [hD]; ring
    have htail : 0 ≤ X * Y * ((c + 2) * V * (U - 1) + 4) := by
      apply mul_nonneg (mul_nonneg hXpos.le hYpos.le)
      have h1 : 0 ≤ (c + 2) * V * (U - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    by_cases hsd0 : s + δ = 0
    · exact le_of_eq (hzero hsd0).symm
    suffices hmain : 0 ≤ (c + 2) * (1 - Y) - X * (2 - c)
        - X * U * (2 * c + Y * (2 - c)) by linarith [hlb, htail]
    by_cases hsd2 : 2 ≤ s + δ
    · have hYle : Y ≤ 1 / 4 := by
        rw [hYdef]
        calc (1 / 2 : ℝ) ^ (s + δ) ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd2
          _ = 1 / 4 := by norm_num
      have h1 : (c + 2) * (3 / 4) ≤ (c + 2) * (1 - Y) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith : (0:ℝ) ≤ c + 2)
        linarith
      have h2 : X * (2 - c) ≤ (1 / 2) * (2 - c) :=
        mul_le_mul_of_nonneg_right hXle (by linarith)
      have h3 : X * U * (2 * c + Y * (2 - c))
          ≤ (1 / 2) * (2 * c + (1 / 4) * (2 - c)) := by
        apply mul_le_mul hXU _ (by have h := mul_nonneg hYpos.le (show (0:ℝ) ≤ 2 - c by linarith); linarith) (by norm_num)
        have h4 : Y * (2 - c) ≤ (1 / 4) * (2 - c) :=
          mul_le_mul_of_nonneg_right hYle (by linarith)
        linarith
      linarith
    · -- s + δ = 1
      have hsd1 : s + δ = 1 := by omega
      have hYv : Y = 1 / 2 := by rw [hYdef, hsd1]; norm_num
      by_cases hd3 : 3 ≤ d
      · have ha4 : 4 ≤ a := by omega
        have hXle16 : X ≤ 1 / 16 := by
          rw [hXdef]
          calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 4 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha4
            _ = 1 / 16 := by norm_num
        have hXUle : X * U ≤ 27 / 128 := by
          have hsplit : X * U = (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) := by
            rw [hXdef, hUdef]
            have haa : a = d + (a - d) := by omega
            conv_lhs => rw [haa, pow_add]
            rw [show (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) * (3 / 2 : ℝ) ^ d
                = ((1 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ (a - d) by ring,
              ← mul_pow]
            norm_num
          rw [hsplit]
          have h1 : (3 / 4 : ℝ) ^ d ≤ 27 / 64 := by
            calc (3 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ 3 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hd3
              _ = 27 / 64 := by norm_num
          have h2 : (1 / 2 : ℝ) ^ (a - d) ≤ 1 / 2 := by
            calc (1 / 2 : ℝ) ^ (a - d) ≤ (1 / 2 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              _ = 1 / 2 := by norm_num
          calc (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)
              ≤ (27 / 64) * (1 / 2) :=
                mul_le_mul h1 h2 (by positivity) (by norm_num)
            _ = 27 / 128 := by norm_num
        rw [hYv]
        have h2 : X * (2 - c) ≤ (1 / 16) * 2 := by
          calc X * (2 - c) ≤ (1 / 16) * (2 - c) :=
                mul_le_mul_of_nonneg_right hXle16 (by linarith)
            _ ≤ (1 / 16) * 2 := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                linarith
        have h3 : X * U * (2 * c + (1 / 2) * (2 - c)) ≤ (27 / 128) * 2 := by
          apply mul_le_mul hXUle _ (by linarith) (by norm_num)
          linarith
        linarith
      by_cases ha4 : 4 ≤ a
      · have hXle16 : X ≤ 1 / 16 := by
          rw [hXdef]
          calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 4 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha4
            _ = 1 / 16 := by norm_num
        have hUle : U ≤ 9 / 4 := by
          rw [hUdef]
          calc (3 / 2 : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ 2 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 9 / 4 := by norm_num
        have hXUle : X * U ≤ 9 / 64 := by
          calc X * U ≤ (1 / 16) * (9 / 4) :=
                mul_le_mul hXle16 hUle (by linarith) (by norm_num)
            _ = 9 / 64 := by norm_num
        rw [hYv]
        have h2 : X * (2 - c) ≤ (1 / 16) * 2 := by
          calc X * (2 - c) ≤ (1 / 16) * (2 - c) :=
                mul_le_mul_of_nonneg_right hXle16 (by linarith)
            _ ≤ (1 / 16) * 2 := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                linarith
        have h3 : X * U * (2 * c + (1 / 2) * (2 - c)) ≤ (9 / 64) * 2 := by
          apply mul_le_mul hXUle _ (by linarith) (by norm_num)
          linarith
        linarith
      · -- remaining: Y = 1/2 and U * Y > 1/2, so d ≥ 1, a ≥ 2, X ≤ 1/4
        have hd1 : 1 ≤ d := by
          by_contra hd0
          push_neg at hd0
          interval_cases d
          rw [hUdef, hYv] at hUY
          norm_num at hUY
        have ha2 : 2 ≤ a := by omega
        have hXle14 : X ≤ 1 / 4 := by
          rw [hXdef]
          calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
            _ = 1 / 4 := by norm_num
        rw [hYv]
        have h2 : X * (2 - c) ≤ (1 / 4) * (2 - c) :=
          mul_le_mul_of_nonneg_right hXle14 (by linarith)
        have h3 : X * U * (2 * c + (1 / 2) * (2 - c))
            ≤ (1 / 2) * (2 * c + (1 / 2) * (2 - c)) :=
          mul_le_mul_of_nonneg_right hXU (by linarith)
        linarith
  push_neg at hdlt
  -- a ≤ d, c < 2/3
  by_cases ha0 : a = 0
  · left
    have hXv : X = 1 := by rw [hXdef, ha0]; norm_num
    have hdiff : eacd c s a d δ - ecda c s a d δ = 0 := by
      rw [hE1, hXv]; norm_num
    linarith
  have ha1 : 1 ≤ a := by omega
  have hXle : X ≤ 1 / 2 := hXhalf ha1
  by_cases hc0' : c = 0
  · right; left
    subst hc0'
    have hdUnn : 0 ≤ dU := by
      rw [hdUdef]
      apply mul_nonneg hXpos.le
      have h1 : (0:ℝ) ≤ Y * ((0 + 2) * V - 2 + 0) := by
        apply mul_nonneg hYpos.le
        linarith [hV1]
      linarith
    have h3 : 0 ≤ deac 0 s a d δ - ecda 0 s a d δ := by
      rw [hD']
      have h4 : 0 ≤ (U - 1) * dU := mul_nonneg (by linarith) hdUnn
      linarith [hD1nn]
    linarith
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc0')
  by_cases heU : 0 ≤ eU
  · left
    have h3 : 0 ≤ eacd c s a d δ - ecda c s a d δ := by
      rw [hE1']
      have h4 : 0 ≤ (U - 1) * eU := mul_nonneg (by linarith) heU
      linarith [hD1nn]
    linarith
  by_cases hdU : 0 ≤ dU
  · right; left
    have h3 : 0 ≤ deac c s a d δ - ecda c s a d δ := by
      rw [hD']
      have h4 : 0 ≤ (U - 1) * dU := mul_nonneg (by linarith) hdU
      linarith [hD1nn]
    linarith
  push_neg at heU hdU
  -- remaining: YA > 2c and Y(AV - 2 + c) < 2c
  have hYA : 2 * c < Y * (c + 2) := by
    rw [heUdef] at heU
    have h1 : (0:ℝ) < 1 - X := by linarith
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
  -- weighted combo setup for (0,1) and (1,1)
  set M1 : ℝ := 4 - X * (2 - c) - 2 * c * X - (c + 2) * P * V + 2 * c * V
    + X * Y * (2 - c) * (V - 1) with hM1def
  set mU : ℝ := -2 * c * X + 2 * c * V + X * Y * (2 - c) * (V - 1) with hmUdef
  have hM : acdeTop c s a d δ - ecda c s a d δ = M1 + (U - 1) * mU := by
    have h := acdeTop_sub_ecda (c := c) (s := s) (a := a) (d := d) (δ := δ) hdlt
    simp only [← hXdef, ← hYdef, ← hUdef, ← hVdef, ← hPdef] at h
    rw [h, hM1def, hmUdef]
  have hXP : X * P = (3 / 4 : ℝ) ^ a := by
    rw [hXdef, hPdef, ← mul_pow]; norm_num
  have hXPle : X * P ≤ 3 / 4 := by
    rw [hXP]
    calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
      _ = 3 / 4 := by norm_num
  -- suffices: mU > 0 and mU * D1 + (-dU) * M1 ≥ 0, then max(D, M) ≥ 0
  have hweighted : 0 < mU → 0 ≤ mU * D1 + (-dU) * M1 →
      ecda c s a d δ ≤ deac c s a d δ
        ∨ (a ≤ d ∧ ecda c s a d δ ≤ acdeTop c s a d δ) := by
    intro hmUpos hN
    by_cases hDnn : 0 ≤ deac c s a d δ - ecda c s a d δ
    · exact Or.inl (by linarith)
    · right
      refine ⟨hdlt, ?_⟩
      by_contra hMneg
      push_neg at hMneg hDnn
      have hsum : mU * (deac c s a d δ - ecda c s a d δ)
          + (-dU) * (acdeTop c s a d δ - ecda c s a d δ)
          = mU * D1 + (-dU) * M1 := by
        rw [hD', hM]; ring
      have hneg1 : mU * (deac c s a d δ - ecda c s a d δ) < 0 :=
        mul_neg_of_pos_of_neg hmUpos (by linarith)
      have hneg2 : (-dU) * (acdeTop c s a d δ - ecda c s a d δ) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
  interval_cases s <;> interval_cases δ
  · -- (0,0): dU = 0, contradiction
    exfalso
    have hYv : Y = 1 := by rw [hYdef]; norm_num
    have hVv : V = 1 := by rw [hVdef]; norm_num
    rw [hYv, hVv] at hYAV
    nlinarith [hcpos]
  · -- (0,1)
    have hYv : Y = 1 / 2 := by rw [hYdef]; norm_num
    have hVv : V = 1 := by rw [hVdef]; norm_num
    have hdUv : dU = -c * X := by
      rw [hdUdef, hYv, hVv]; ring
    have hmUv : mU = 2 * c * (1 - X) := by
      rw [hmUdef, hYv, hVv]; ring
    have hD1v : D1 = (c + 2) * (1 - X) / 2 := by
      rw [hD1def, hYv]; ring
    have hM1v : M1 = 4 + 2 * c - X * (2 + c) - (c + 2) * P := by
      rw [hM1def, hYv, hVv]; ring
    have hmUpos : 0 < mU := by
      rw [hmUv]
      exact mul_pos (mul_pos (by norm_num) hcpos) (by linarith)
    have hN : 0 ≤ mU * D1 + (-dU) * M1 := by
      have heq : mU * D1 + (-dU) * M1
          = c * ((c + 2) * (1 - X) ^ 2 + X * (4 + 2 * c - X * (2 + c))
              - (c + 2) * (X * P)) := by
        rw [hmUv, hD1v, hdUv, hM1v]; ring
      rw [heq]
      apply mul_nonneg hcpos.le
      by_cases ha1' : a = 1
      · have hXv : X = 1 / 2 := by rw [hXdef, ha1']; norm_num
        have hPv : P = 3 / 2 := by rw [hPdef, ha1']; norm_num
        rw [hXv, hPv]; nlinarith [hcpos]
      · have ha2 : 2 ≤ a := by omega
        have hXle14 : X ≤ 1 / 4 := by
          rw [hXdef]
          calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
            _ = 1 / 4 := by norm_num
        have hXPle9 : X * P ≤ 9 / 16 := by
          rw [hXP]
          calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
            _ = 9 / 16 := by norm_num
        have hterm : 0 ≤ (c + 2) * ((1 - X) ^ 2 - X * P) := by
          apply mul_nonneg (by linarith)
          nlinarith [hXle14, hXPle9, hXpos]
        have hpos : 0 < X * (4 + 2 * c - X * (2 + c)) := by
          apply mul_pos hXpos
          nlinarith [hXle14, hcpos, hc23,
            mul_le_mul_of_nonneg_right hXle14 (show (0:ℝ) ≤ 2 + c by linarith)]
        nlinarith [hterm, hpos]
    rcases hweighted hmUpos hN with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · -- (1,0): contradiction c > 2/3
    exfalso
    have hYv : Y = 1 / 2 := by rw [hYdef]; norm_num
    have hVv : V = 3 / 2 := by rw [hVdef]; norm_num
    rw [hYv, hVv] at hYAV
    nlinarith [hc23]
  · -- (1,1)
    have hYv : Y = 1 / 4 := by rw [hYdef]; norm_num
    have hVv : V = 3 / 2 := by rw [hVdef]; norm_num
    have hc27 : c < 2 / 7 := by
      rw [hYv] at hYA; linarith
    have hc211 : 2 / 11 < c := by
      rw [hYv, hVv] at hYAV; nlinarith
    have hdUv : dU = X * (2 - 11 * c) / 8 := by
      rw [hdUdef, hYv, hVv]; ring
    have hmUv : mU = 3 * c - 2 * c * X + X * (2 - c) / 8 := by
      rw [hmUdef, hYv, hVv]; ring
    have hD1v : D1 = 3 * (c + 2) * (1 - X) / 4 := by
      rw [hD1def, hYv]; ring
    have hM1v : M1 = 4 + 3 * c - X * (14 + 9 * c) / 8 - 3 * (c + 2) * P / 2 := by
      rw [hM1def, hYv, hVv]; ring
    have hmUpos : 0 < mU := by
      rw [hmUv]
      nlinarith [hc211, hXle, hXpos,
        mul_le_mul_of_nonneg_right hXle (show (0:ℝ) ≤ 2 * c by linarith)]
    have hN : 0 ≤ mU * D1 + (-dU) * M1 := by
      have hmUge : (31 * c + 2) / 16 ≤ mU := by
        rw [hmUv]
        have h1 : X * (17 * c - 2) / 8 ≤ (17 * c - 2) / 16 := by
          have h2 : X * (17 * c - 2) ≤ (1 / 2) * (17 * c - 2) :=
            mul_le_mul_of_nonneg_right hXle (by linarith)
          linarith
        nlinarith [h1]
      have hD1ge : 3 * (c + 2) / 8 ≤ D1 := by
        rw [hD1v]
        nlinarith [hXle, hcpos,
          mul_le_mul_of_nonneg_left (show (1:ℝ) / 2 ≤ 1 - X by linarith)
            (show (0:ℝ) ≤ 3 * (c + 2) / 4 by linarith)]
      have hprod : ((31 * c + 2) / 16) * (3 * (c + 2) / 8) ≤ mU * D1 :=
        mul_le_mul hmUge hD1ge (by linarith) (by linarith [hmUpos])
      have hmid : 0 ≤ X * (11 * c - 2) / 8 * (4 + 3 * c - X * (14 + 9 * c) / 8) := by
        apply mul_nonneg _ _
        · apply div_nonneg _ (by norm_num)
          exact mul_nonneg hXpos.le (by linarith)
        · nlinarith [hXle, hc27, hc211,
            mul_le_mul_of_nonneg_right hXle
              (show (0:ℝ) ≤ 14 + 9 * c by linarith)]
      have hnegpart : (11 * c - 2) / 8 * (3 * (c + 2) * (X * P) / 2)
          ≤ 9 * (c + 2) * (11 * c - 2) / 64 := by
        have h1 : 3 * (c + 2) * (X * P) / 2 ≤ 3 * (c + 2) * (3 / 4) / 2 := by
          have h2 : (0:ℝ) ≤ (c + 2) * (3 / 4 - X * P) :=
            mul_nonneg (by linarith) (by linarith [hXPle])
          linarith
        calc (11 * c - 2) / 8 * (3 * (c + 2) * (X * P) / 2)
            ≤ (11 * c - 2) / 8 * (3 * (c + 2) * (3 / 4) / 2) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = 9 * (c + 2) * (11 * c - 2) / 64 := by ring
      have hdiff : 9 * (c + 2) * (11 * c - 2) / 64
          ≤ ((31 * c + 2) / 16) * (3 * (c + 2) / 8) := by
        have hfac : (0:ℝ) ≤ (c + 2) * (42 - 105 * c) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [hfac]
      have hle : (11 * c - 2) / 8 * (3 * (c + 2) * (X * P) / 2) ≤ mU * D1 :=
        le_trans hnegpart (le_trans hdiff hprod)
      have heq : mU * D1 + (-dU) * M1
          = (mU * D1 - (11 * c - 2) / 8 * (3 * (c + 2) * (X * P) / 2))
            + X * (11 * c - 2) / 8 * (4 + 3 * c - X * (14 + 9 * c) / 8) := by
        rw [hdUv, hM1v]; ring
      rw [heq]
      exact add_nonneg (sub_nonneg.mpr hle) hmid
    rcases hweighted hmUpos hN with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- ECDA elimination, `δ ∈ {0,1}`, `c ∈ [0,2)`: `ECDA(s)` is at most the
maximum over `s' ≤ min(r,k)` of the three partner orders `ACDE/DEAC/EACD`. -/
theorem ecda_le_max {c : ℝ} {r k s δ : ℕ}
    (hδ : δ ≤ 1) (hsr : s ≤ r) (hsk : s ≤ k) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    ∃ sp, sp ≤ min r k ∧
      (ecda c s (r - s) (k - s) δ ≤ partnerACDE c r k δ sp
        ∨ ecda c s (r - s) (k - s) δ ≤ partnerDEAC c r k δ sp
        ∨ ecda c s (r - s) (k - s) δ ≤ partnerEACD c r k δ sp) := by
  obtain ⟨a, rfl⟩ : ∃ a, r = s + a := ⟨r - s, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = s + d := ⟨k - s, by omega⟩
  have hcore := ecda_le_core (c := c) (s := s) (a := a) (d := d) (δ := δ) hδ hc0 hc2
  have hsub1 : s + a - s = a := Nat.add_sub_cancel_left s a
  have hsub2 : s + d - s = d := Nat.add_sub_cancel_left s d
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
    rw [hsub1, hsub2]
    unfold partnerACDE
    have h1 : s + a - (s + a) = 0 := Nat.sub_self _
    have h2 : s + d - (s + a) = d - a := by omega
    rw [h1, h2]
    exact h

#print axioms eacd_sub_ecda
#print axioms deac_sub_ecda
#print axioms acdeTop_sub_ecda
#print axioms ecda_le_core
#print axioms ecda_le_max

end EcdaElimination
