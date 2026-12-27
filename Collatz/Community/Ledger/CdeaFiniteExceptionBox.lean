import Mathlib

/-!
# General `delta = -m` CDEA finite-exception box

Formalizes note n-54b6ab34be (part lean-cdfd8c7981e7).
For `m ≥ 1`, `s ≥ m`, `a d ≥ 0`, `2/3 ≤ c < 2`, if the CDEA value
strictly exceeds every partner value ACDE/DEAC/EACD at every
`t ∈ [m, min (s+a) (s+d)]` (i.e. exceeds their maximum), then
`(s,a,d)` lies in the explicit finite box
`m+1 ≤ s ≤ m+8`, `1 ≤ a < A`, `d ≤ m+8-s`, for any `A` with
`4*(3/2)^(m+8) < 2^(A-1)` (the hypothesis form of
`A = floor((m+8)*log2(3/2))+4` allowed by the part).

Abstract exact algebra only; no census or instantiation is claimed.
-/

namespace CdeaFiniteExceptionBox

/-- ACDE value with block factors `X Y U V` and parameter `c`. -/
def acde (X Y U V c : ℝ) : ℝ :=
  (1 - X) * -2 * Y * U * V + (1 - Y) * c * U * V + (1 - U) * -c * V + (1 - V) * 2

/-- CDEA value. -/
def cdea (X Y U V c : ℝ) : ℝ :=
  (1 - Y) * c * U * V * X + (1 - U) * -c * V * X + (1 - V) * 2 * X + (1 - X) * -2

/-- DEAC value. -/
def deac (X Y U V c : ℝ) : ℝ :=
  (1 - U) * -c * V * X * Y + (1 - V) * 2 * X * Y + (1 - X) * -2 * Y + (1 - Y) * c

/-- EACD value. -/
def eacd (X Y U V c : ℝ) : ℝ :=
  (1 - V) * 2 * X * Y * U + (1 - X) * -2 * Y * U + (1 - Y) * c * U + (1 - U) * -c

theorem cdea_eq {X Y U V W c : ℝ} (h : U * V = W) :
    cdea X Y U V c = c * W * X * (2 - Y) - (c + 2) * X * V + 4 * X - 2 := by
  unfold cdea
  linear_combination c * X * (2 - Y) * h

theorem acde_eq {X Y U V W c : ℝ} (h : U * V = W) :
    acde X Y U V c = W * (2 * c - Y * ((c + 2) - 2 * X)) + 2 - (c + 2) * V := by
  unfold acde
  linear_combination (2 * c - Y * ((c + 2) - 2 * X)) * h

theorem deac_sub_cdea {X Y U V W c : ℝ} (h : U * V = W) :
    deac X Y U V c - cdea X Y U V c
      = (1 - Y) * ((c + 2) * (1 + V * X) - 2 * X * (2 + c * W)) := by
  unfold deac cdea
  linear_combination -2 * c * X * (1 - Y) * h

set_option maxHeartbeats 800000 in
/-- The finite-exception box theorem of n-54b6ab34be. -/
theorem box_of_cdea_gt {m s a d A : ℕ} {c : ℝ}
    (hm : 1 ≤ m) (hs : m ≤ s) (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (hA : 4 * (3 / 2 : ℝ) ^ (m + 8) < 2 ^ (A - 1))
    (hgt : ∀ t : ℕ, m ≤ t → t ≤ min (s + a) (s + d) →
      cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - m)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - m))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
      ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - m)) ((3 / 2 : ℝ) ^ d)
            ((3 / 2 : ℝ) ^ s) c
          > deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - m))
              ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
      ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - m)) ((3 / 2 : ℝ) ^ d)
            ((3 / 2 : ℝ) ^ s) c
          > eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - m))
              ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c) :
    m + 1 ≤ s ∧ s ≤ m + 8 ∧ 1 ≤ a ∧ a < A ∧ d ≤ m + 8 - s := by
  set X : ℝ := (1 / 2 : ℝ) ^ a with hXdef
  set Y : ℝ := (1 / 2 : ℝ) ^ (s - m) with hYdef
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set W : ℝ := (3 / 2 : ℝ) ^ (s + d) with hWdef
  have hUV : U * V = W := by
    rw [hUdef, hVdef, hWdef, ← pow_add]
    congr 1
    omega
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hVpos : 0 < V := by positivity
  have hWpos : 0 < W := by positivity
  have hcpos : 0 < c := by linarith
  have hs_mem : s ≤ min (s + a) (s + d) := by simp
  -- Partner values at `t = s` are the own-parameter values.
  have hgt_s := hgt s hs hs_mem
  simp only [Nat.add_sub_cancel_left] at hgt_s
  rw [← hXdef, ← hYdef, ← hUdef, ← hVdef] at hgt_s
  -- `a ≥ 1`: otherwise ACDE(s) = CDEA(s).
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with ha0 | ha1
    · exfalso
      have hX1 : X = 1 := by simp [hXdef, ha0]
      have h1 := hgt_s.1
      rw [acde_eq hUV, cdea_eq hUV, hX1] at h1
      simp at h1
      linarith
    · exact ha1
  -- `s ≥ m+1`: otherwise DEAC(s) = CDEA(s).
  have hs1 : m + 1 ≤ s := by
    rcases eq_or_lt_of_le hs with hsm | hsm
    · exfalso
      have hY1 : Y = 1 := by
        rw [hYdef, ← hsm]
        simp
      have h2 := hgt_s.2.1
      have hsub := deac_sub_cdea (X := X) (Y := Y) (U := U) (V := V) (W := W) (c := c) hUV
      rw [hY1] at hsub h2
      simp at hsub
      linarith
    · omega
  have hXle : X ≤ 1 / 2 := by
    rw [hXdef]
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 1 / 2 := by norm_num
  have hYle : Y ≤ 1 / 2 := by
    rw [hYdef]
    calc (1 / 2 : ℝ) ^ (s - m) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  -- `CDEA ≤ c * W`.
  have hcdea_le : cdea X Y U V c ≤ c * W := by
    rw [cdea_eq hUV]
    have hprod : X * (2 - Y) ≤ 1 := by nlinarith [hXpos, hYpos, hXle, hYle]
    have hterm1 : c * W * X * (2 - Y) ≤ c * W := by
      have h := mul_le_mul_of_nonneg_left hprod (mul_nonneg hcpos.le hWpos.le)
      calc c * W * X * (2 - Y) = c * W * (X * (2 - Y)) := by ring
        _ ≤ c * W * 1 := h
        _ = c * W := by ring
    have hterm2 : -(c + 2) * X * V + 4 * X - 2 ≤ 0 := by
      have hnonneg : 0 ≤ (c + 2) * X * V := by positivity
      linarith
    linarith
  -- `s + d ≤ m + 8`.
  have hk : s + d ≤ m + 8 := by
    by_contra hkcon
    push_neg at hkcon
    rcases (by omega : m + 3 ≤ s + a ∨ s + a < m + 3) with hr | hr
    · -- Case `r ≥ m+3`, `k ≥ m+9`: partner `t = m+3`.
      have ht := (hgt (m + 3) (by omega) (by simp; omega)).1
      have hYt : (1 / 2 : ℝ) ^ (m + 3 - m) = 1 / 8 := by
        rw [show m + 3 - m = 3 by omega]; norm_num
      rw [hYt] at ht
      set Xt : ℝ := (1 / 2 : ℝ) ^ (s + a - (m + 3)) with hXtdef
      set Vt : ℝ := (3 / 2 : ℝ) ^ (m + 3) with hVtdef
      have hXtpos : 0 < Xt := by positivity
      have hVtpos : 0 < Vt := by positivity
      have hUtVt : (3 / 2 : ℝ) ^ (s + d - (m + 3)) * Vt = W := by
        rw [hVtdef, hWdef, ← pow_add]
        congr 1
        omega
      rw [acde_eq hUtVt] at ht
      have hWge : 729 / 64 * Vt ≤ W := by
        have hWsplit : W = Vt * (3 / 2 : ℝ) ^ (s + d - (m + 3)) := by
          rw [hVtdef, hWdef, ← pow_add]
          congr 1
          omega
        have hpow : (3 / 2 : ℝ) ^ 6 ≤ (3 / 2 : ℝ) ^ (s + d - (m + 3)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hWsplit]
        nlinarith [mul_le_mul_of_nonneg_left hpow hVtpos.le]
      have hcoeff : (729 / 64 * Vt) * ((7 * c - 2) / 8) ≤ W * ((7 * c - 2) / 8) :=
        mul_le_mul_of_nonneg_right hWge (by linarith)
      nlinarith [ht, hcdea_le, hcoeff, mul_nonneg hWpos.le hXtpos.le,
        mul_nonneg hVtpos.le (sub_nonneg.mpr hc1), hVtpos]
    · -- Case `r ≤ m+2`, `k ≥ m+9`: forced `(s,a) = (m+1,1)`, partner `t = m+2`.
      have hs_eq : s = m + 1 := by omega
      have ha_eq : a = 1 := by omega
      have ht := (hgt (m + 2) (by omega) (by simp; omega)).1
      have hXt : (1 / 2 : ℝ) ^ (s + a - (m + 2)) = 1 := by
        rw [show s + a - (m + 2) = 0 by omega]; simp
      have hYt : (1 / 2 : ℝ) ^ (m + 2 - m) = 1 / 4 := by
        rw [show m + 2 - m = 2 by omega]; norm_num
      rw [hXt, hYt] at ht
      set Vt : ℝ := (3 / 2 : ℝ) ^ (m + 2) with hVtdef
      have hUtVt : (3 / 2 : ℝ) ^ (s + d - (m + 2)) * Vt = W := by
        rw [hVtdef, hWdef, ← pow_add]
        congr 1
        omega
      rw [acde_eq hUtVt, cdea_eq hUV] at ht
      have hXhalf : X = 1 / 2 := by simp [hXdef, ha_eq]
      have hYhalf : Y = 1 / 2 := by
        rw [hYdef, show s - m = 1 by omega]; norm_num
      have hVtV : Vt = 3 / 2 * V := by
        rw [hVtdef, hVdef, hs_eq, pow_succ]
        ring
      have hWge : 81 / 16 * V ≤ W := by
        have hWsplit : W = V * (3 / 2 : ℝ) ^ d := by
          rw [hVdef, hWdef, ← pow_add]
        have hd4 : 4 ≤ d := by omega
        have hpow : (3 / 2 : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ d :=
          pow_le_pow_right₀ (by norm_num) hd4
        rw [hWsplit]
        nlinarith [mul_le_mul_of_nonneg_left hpow hVpos.le]
      have hcoeff : (81 / 16 * V) * c ≤ W * c :=
        mul_le_mul_of_nonneg_right hWge hcpos.le
      rw [hXhalf, hYhalf, hVtV] at ht
      nlinarith [ht, hcoeff, mul_nonneg hVpos.le (sub_nonneg.mpr hc1), hVpos]
  -- `a < A`: otherwise the DEAC bracket is positive.
  have haA : a < A := by
    by_contra haAcon
    push_neg at haAcon
    have hWle : W ≤ (3 / 2 : ℝ) ^ (m + 8) := by
      show (3 / 2 : ℝ) ^ (s + d) ≤ (3 / 2 : ℝ) ^ (m + 8)
      exact pow_le_pow_right₀ (by norm_num) hk
    have h2le : (2 : ℝ) ^ (A - 1) ≤ (2 : ℝ) ^ (a - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2a : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega]
      rw [pow_succ']
    have h8W : 8 * W < (2 : ℝ) ^ a := by linarith
    have hX2 : X * (2 : ℝ) ^ a = 1 := by
      rw [hXdef, ← mul_pow]
      norm_num
    have hXW : X * W < 1 / 8 := by
      have h := mul_lt_mul_of_pos_left h8W hXpos
      rw [hX2] at h
      linarith
    have hXWpos : 0 < X * W := mul_pos hXpos hWpos
    have hcXW : c * (X * W) < 1 / 4 := by
      have h := mul_lt_mul_of_pos_right hc2 hXWpos
      linarith
    have hbracket : 0 < (c + 2) * (1 + V * X) - 2 * X * (2 + c * W) := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ c + 2 by linarith)
          (mul_nonneg hVpos.le hXpos.le), hcXW, hXle, hc1]
    have hsub := deac_sub_cdea (X := X) (Y := Y) (U := U) (V := V) (W := W) (c := c) hUV
    have hpos : 0 < deac X Y U V c - cdea X Y U V c := by
      rw [hsub]
      exact mul_pos (by linarith) hbracket
    have h2 := hgt_s.2.1
    linarith
  exact ⟨hs1, by omega, ha, haA, by omega⟩

#print axioms box_of_cdea_gt

end CdeaFiniteExceptionBox
