import Mathlib
import Collatz.Community.Ledger.CdeaFiniteExceptionBox

/-!
# CDEA elimination thresholds for `delta = 0, 1`

Formalizes note n-a374e2fd6f.  With counts `a = r - s`, `g = s + delta`,
`d = k - s`, `e = s` and order values from `CdeaFiniteExceptionBox`,
for `c >= 32/117` (`delta = 0`) resp. `c >= 4886/30501` (`delta = 1`),
`c < 2`, the CDEA value does not strictly beat every partner
ACDE/DEAC/EACD value at partners `t <= s + min a d`: some partner
value is at least the CDEA value.  Proof: the weighted identity
`X*DA/(1-X) + DD/(1-Y) = (c+2)(1-X*U*V*Y)` handles `X*U*V*Y <= 1`;
otherwise `d >= a`, the `t = s + a` ACDE partner (DM) handles the tail
`d - a >= 5` resp. `>= 6`, and the remaining finite box
(`s <= 4, a <= 5, d - a <= 4` resp. `s <= 3, a <= 4, d - a <= 5`)
is exact affine arithmetic in `c`.
Abstract exact algebra only; no census/instantiation claimed.
-/

namespace CdeaDelta01Thresholds

open CdeaFiniteExceptionBox

private theorem da_eq (X Y U V c : ℝ) :
    acde X Y U V c - cdea X Y U V c
      = (1 - X) * (-U * V * Y * (c + 2) + 2 * U * V * c - V * (c + 2) + 4) := by
  unfold acde cdea; ring

private theorem dd_eq (X Y U V c : ℝ) :
    deac X Y U V c - cdea X Y U V c
      = (1 - Y) * ((c + 2) * (1 + V * X) - 2 * X * (2 + c * U * V)) := by
  unfold deac cdea; ring

private theorem weighted_eq {X Y U V c : ℝ} (hX : X ≠ 1) (hY : Y ≠ 1) :
    X * (acde X Y U V c - cdea X Y U V c) / (1 - X)
      + (deac X Y U V c - cdea X Y U V c) / (1 - Y)
      = (c + 2) * (1 - X * U * V * Y) := by
  rw [da_eq, dd_eq]
  field_simp
  ring

/-- Generic elimination core, given the tail estimate, the finite-box
bound, and the finite-box affine check for the specific `delta, thr`. -/
private theorem eliminated_of {delta s a d tmin smax amax tmax : ℕ}
    {c thr : ℝ} (htmin : 1 ≤ tmin) (hthr : 0 ≤ thr) (hc : thr ≤ c) (hc2 : c < 2)
    (htail : ∀ a t : ℕ, 1 ≤ a → tmin ≤ t →
      2 * (3 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ a
        ≤ thr * ((3 / 2 : ℝ) ^ a
            * (2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1)
            + (1 / 2 : ℝ) ^ a))
    (hboxbound : 1 ≤ a →
      1 < (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ s
            * (1 / 2 : ℝ) ^ (s + delta) →
      d - a < tmin → a ≤ d ∧ s ≤ smax ∧ a ≤ amax ∧ d - a ≤ tmax)
    (hbox : ∀ s a t : ℕ, s ≤ smax → 1 ≤ a → a ≤ amax → t ≤ tmax →
      0 ≤ acde ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
            ((3 / 2 : ℝ) ^ (a + t)) ((3 / 2 : ℝ) ^ s) c
          - cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
            ((3 / 2 : ℝ) ^ (a + t)) ((3 / 2 : ℝ) ^ s) c
      ∨ 0 ≤ deac ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
            ((3 / 2 : ℝ) ^ (a + t)) ((3 / 2 : ℝ) ^ s) c
          - cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
            ((3 / 2 : ℝ) ^ (a + t)) ((3 / 2 : ℝ) ^ s) c
      ∨ 0 ≤ acde 1 ((1 / 2 : ℝ) ^ (s + a + delta)) ((3 / 2 : ℝ) ^ t)
            ((3 / 2 : ℝ) ^ (s + a)) c
          - cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
            ((3 / 2 : ℝ) ^ (a + t)) ((3 / 2 : ℝ) ^ s) c) :
    ∃ t : ℕ, t ≤ s + min a d ∧
      (cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        ≤ acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + delta))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
      ∨ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d)
            ((3 / 2 : ℝ) ^ s) c
          ≤ deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + delta))
              ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
      ∨ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d)
            ((3 / 2 : ℝ) ^ s) c
          ≤ eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + delta))
              ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c) := by
  set X : ℝ := (1 / 2 : ℝ) ^ a with hXdef
  set Y : ℝ := (1 / 2 : ℝ) ^ (s + delta) with hYdef
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hUpos : 0 < U := by positivity
  have hVpos : 0 < V := by positivity
  have hX1 : X ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hY1 : Y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- Partner `t = s` is the own-parameter partner.
  have hown_acde : acde ((1 / 2 : ℝ) ^ (s + a - s)) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ (s + d - s)) ((3 / 2 : ℝ) ^ s) c = acde X Y U V c := by
    simp [hXdef, hYdef, hUdef, hVdef]
  have hown_deac : deac ((1 / 2 : ℝ) ^ (s + a - s)) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ (s + d - s)) ((3 / 2 : ℝ) ^ s) c = deac X Y U V c := by
    simp [hXdef, hYdef, hUdef, hVdef]
  rcases Nat.eq_zero_or_pos a with ha0 | ha1
  · -- `a = 0`: DA = 0.
    refine ⟨s, by simp, Or.inl ?_⟩
    rw [hown_acde]
    have hXeq : X = 1 := by simp [hXdef, ha0]
    have h := da_eq X Y U V c
    rw [hXeq] at h ⊢
    simp at h
    linarith
  rcases Nat.eq_zero_or_pos (s + delta) with hsd0 | hsd1
  · -- `s + delta = 0`: DD = 0.
    refine ⟨s, by simp, Or.inr (Or.inl ?_)⟩
    rw [hown_deac]
    have hYeq : Y = 1 := by simp [hYdef, hsd0]
    have h := dd_eq X Y U V c
    rw [hYeq] at h ⊢
    simp at h
    linarith
  have hXlt : X < 1 := by
    rw [hXdef]
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
      _ < 1 := by norm_num
  have hYlt : Y < 1 := by
    rw [hYdef]
    calc (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd1
      _ < 1 := by norm_num
  by_cases hprod : X * U * V * Y ≤ 1
  · -- Weighted identity: DA and DD cannot both be negative.
    by_cases hDA : 0 ≤ acde X Y U V c - cdea X Y U V c
    · exact ⟨s, by simp, Or.inl (by rw [hown_acde]; linarith)⟩
    · push_neg at hDA
      have hw := weighted_eq (X := X) (Y := Y) (U := U) (V := V) (c := c)
        (ne_of_lt hXlt) (ne_of_lt hYlt)
      have hterm1 : X * (acde X Y U V c - cdea X Y U V c) / (1 - X) < 0 := by
        apply div_neg_of_neg_of_pos _ (by linarith)
        exact mul_neg_of_pos_of_neg hXpos hDA
      have hrhs : 0 ≤ (c + 2) * (1 - X * U * V * Y) := by
        apply mul_nonneg (by linarith [hthr]) (by linarith)
      have hterm2 : 0 < (deac X Y U V c - cdea X Y U V c) / (1 - Y) := by
        linarith
      have hDD : 0 < deac X Y U V c - cdea X Y U V c := by
        by_contra h
        push_neg at h
        have : (deac X Y U V c - cdea X Y U V c) / (1 - Y) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h (by linarith)
        linarith
      exact ⟨s, by simp, Or.inr (Or.inl (by rw [hown_deac]; linarith))⟩
  · push_neg at hprod
    by_cases ht : tmin ≤ d - a
    · -- Tail: DM partner `t = s + a`.
      have had : a ≤ d := by omega
      refine ⟨s + a, by omega, Or.inl ?_⟩
      -- Simplify partner parameters at `t = s + a`.
      have e1 : s + a - (s + a) = 0 := by omega
      have e2 : s + a + delta = s + a + delta := rfl
      have e3 : s + d - (s + a) = d - a := by omega
      rw [e1, e3]
      simp only [pow_zero]
      -- DM closed form.
      set P : ℝ := (3 / 2 : ℝ) ^ a with hPdef
      set Q : ℝ := (3 / 2 : ℝ) ^ (d - a) with hQdef
      have hYr : (1 / 2 : ℝ) ^ (s + a + delta) = X * Y := by
        rw [hXdef, hYdef, ← pow_add]
        congr 1
        omega
      have hVr : (3 / 2 : ℝ) ^ (s + a) = V * P := by
        rw [hVdef, hPdef, ← pow_add]
      have hUeq : U = P * Q := by
        rw [hUdef, hPdef, hQdef, ← pow_add]
        congr 1
        omega
      have hDM : acde 1 ((1 / 2 : ℝ) ^ (s + a + delta)) Q ((3 / 2 : ℝ) ^ (s + a)) c
            - cdea X Y U V c
          = 4 - 4 * X - 2 * P * V + 2 * V * X
            + c * (2 * P * V * Q * (1 - X) - P * V + V * X) := by
        rw [hYr, hVr, hUeq]
        unfold acde cdea
        ring
      have hPpos : 0 < P := by positivity
      have hQ1 : 1 ≤ Q := by
        rw [hQdef]
        exact one_le_pow₀ (by norm_num)
      have hXle : X ≤ 1 / 2 := by
        rw [hXdef]
        calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
          _ = 1 / 2 := by norm_num
      have hcoeff : 0 ≤ 2 * P * V * Q * (1 - X) - P * V + V * X := by
        have h1 : P * V ≤ 2 * P * V * Q * (1 - X) := by
          have h2 : (1 : ℝ) ≤ 2 * Q * (1 - X) := by nlinarith [hQ1, hXle, hXpos]
          calc P * V = P * V * 1 := by ring
            _ ≤ P * V * (2 * Q * (1 - X)) := by
                apply mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 2 * P * V * Q * (1 - X) := by ring
        have h3 : 0 ≤ V * X := by positivity
        linarith
      have htail' := htail a (d - a) ha1 ht
      rw [← hPdef, ← hQdef, ← hXdef] at htail'
      have hV1 : 1 ≤ V := by
        rw [hVdef]
        exact one_le_pow₀ (by norm_num)
      -- DM ≥ V * (thr * (P*(2Q(1-X)-1)+X) - (2P - 2X)) ≥ 0, using
      -- `4 - 4X ≥ 0` and `c ≥ thr` with nonnegative coefficient.
      have hge : 0 ≤ 4 - 4 * X - 2 * P * V + 2 * V * X
          + c * (2 * P * V * Q * (1 - X) - P * V + V * X) := by
        have hcc : thr * (2 * P * V * Q * (1 - X) - P * V + V * X)
            ≤ c * (2 * P * V * Q * (1 - X) - P * V + V * X) :=
          mul_le_mul_of_nonneg_right hc hcoeff
        have hscale : V * (2 * P - 2 * X)
            ≤ V * (thr * (P * (2 * Q * (1 - X) - 1) + X)) :=
          mul_le_mul_of_nonneg_left htail' (by positivity)
        nlinarith [hcc, hscale, hXle, hVpos]
      linarith [hDM, hge]
    · -- Finite box.
      push_neg at ht
      have hprod' : 1 < (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ s
          * (1 / 2 : ℝ) ^ (s + delta) := hprod
      obtain ⟨had, hsmax, hamax, htmax⟩ := hboxbound ha1 hprod' ht
      obtain h | h | h := hbox s a (d - a) hsmax ha1 hamax htmax
      · refine ⟨s, by simp, Or.inl ?_⟩
        rw [hown_acde]
        have hd : a + (d - a) = d := by omega
        rw [hd] at h
        linarith
      · refine ⟨s, by simp, Or.inr (Or.inl ?_)⟩
        rw [hown_deac]
        have hd : a + (d - a) = d := by omega
        rw [hd] at h
        linarith
      · refine ⟨s + a, by omega, Or.inl ?_⟩
        have e1 : s + a - (s + a) = 0 := by omega
        have e3 : s + d - (s + a) = d - a := by omega
        rw [e1, e3]
        simp only [pow_zero]
        have hd : a + (d - a) = d := by omega
        rw [hd] at h
        linarith

/-- Tail estimate for `delta = 0`, `t ≥ 5`, `thr = 32/117`. -/
private theorem tail_zero (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) :
    2 * (3 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ a
      ≤ 32 / 117 * ((3 / 2 : ℝ) ^ a
          * (2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1)
          + (1 / 2 : ℝ) ^ a) := by
  have hQ : (243 : ℝ) / 32 ≤ (3 / 2 : ℝ) ^ t := by
    calc (243 : ℝ) / 32 = (3 / 2 : ℝ) ^ 5 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  have hPpos : 0 < (3 / 2 : ℝ) ^ a := by positivity
  have hXpos : 0 < (1 / 2 : ℝ) ^ a := by positivity
  rcases eq_or_lt_of_le ha with ha1 | ha2
  · subst ha1
    norm_num at *
    nlinarith [hQ]
  · have hXle : (1 / 2 : ℝ) ^ a ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
        _ = 1 / 4 := by norm_num
    have hF : (665 : ℝ) / 64
        ≤ 2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1 := by
      have hmul := mul_le_mul_of_nonneg hQ
        (show (3:ℝ)/4 ≤ 1 - (1/2:ℝ)^a by linarith) (by norm_num) (by linarith [hXle])
      nlinarith [hmul]
    calc 2 * (3 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ a
        ≤ 2 * (3 / 2 : ℝ) ^ a := by linarith
      _ ≤ 32 / 117 * ((3 / 2 : ℝ) ^ a * (665 / 64)) := by
          nlinarith [hPpos]
      _ ≤ 32 / 117 * ((3 / 2 : ℝ) ^ a
            * (2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1)
            + (1 / 2 : ℝ) ^ a) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1 : (3 / 2 : ℝ) ^ a * (665 / 64)
              ≤ (3 / 2 : ℝ) ^ a
                * (2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1) :=
            mul_le_mul_of_nonneg_left hF (by positivity)
          linarith

/-- Tail estimate for `delta = 1`, `t ≥ 6`, `thr = 4886/30501`. -/
private theorem tail_one (a t : ℕ) (ha : 1 ≤ a) (ht : 6 ≤ t) :
    2 * (3 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ a
      ≤ 4886 / 30501 * ((3 / 2 : ℝ) ^ a
          * (2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1)
          + (1 / 2 : ℝ) ^ a) := by
  have hQ : (729 : ℝ) / 64 ≤ (3 / 2 : ℝ) ^ t := by
    calc (729 : ℝ) / 64 = (3 / 2 : ℝ) ^ 6 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  have hPpos : 0 < (3 / 2 : ℝ) ^ a := by positivity
  have hXpos : 0 < (1 / 2 : ℝ) ^ a := by positivity
  rcases eq_or_lt_of_le ha with ha1 | ha2
  · subst ha1
    norm_num at *
    nlinarith [hQ]
  · have hXle : (1 / 2 : ℝ) ^ a ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
        _ = 1 / 4 := by norm_num
    have hF : (2059 : ℝ) / 128
        ≤ 2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1 := by
      have hmul := mul_le_mul_of_nonneg hQ
        (show (3:ℝ)/4 ≤ 1 - (1/2:ℝ)^a by linarith) (by norm_num) (by linarith [hXle])
      nlinarith [hmul]
    calc 2 * (3 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ a
        ≤ 2 * (3 / 2 : ℝ) ^ a := by linarith
      _ ≤ 4886 / 30501 * ((3 / 2 : ℝ) ^ a * (2059 / 128)) := by
          nlinarith [hPpos]
      _ ≤ 4886 / 30501 * ((3 / 2 : ℝ) ^ a
            * (2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1)
            + (1 / 2 : ℝ) ^ a) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1 : (3 / 2 : ℝ) ^ a * (2059 / 128)
              ≤ (3 / 2 : ℝ) ^ a
                * (2 * (3 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ a) - 1) :=
            mul_le_mul_of_nonneg_left hF (by positivity)
          linarith

/-- If `d < a` then `X*U*V*Y ≤ 1/2`. -/
private theorem prod_le_of_lt {delta s a d : ℕ} (ha : 1 ≤ a) (hda : d < a) :
    (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ s
        * (1 / 2 : ℝ) ^ (s + delta) ≤ 1 / 2 := by
  have h1 : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d ≤ 1 / 2 := by
    have hint : 2 * 3 ^ d ≤ 2 ^ (a + d) := by
      have e : a + d = (a - d) + 2 * d := by omega
      calc 2 * 3 ^ d ≤ 2 * 4 ^ d := by
            apply Nat.mul_le_mul_left
            exact Nat.pow_le_pow_left (by norm_num) d
        _ ≤ 2 ^ (a - d) * 4 ^ d := by
            apply Nat.mul_le_mul_right
            calc (2 : ℕ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (a - d) :=
                  Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ (a + d) := by
            rw [e, pow_add]
            congr 1
            rw [pow_mul]
            norm_num
    have h2 : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d = 3 ^ d / 2 ^ (a + d) := by
      rw [div_pow, div_pow]
      field_simp
      rw [← pow_add]
      ring
    rw [h2]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ (a + d))]
    have hint' : (2 : ℝ) * 3 ^ d ≤ 2 ^ (a + d) := by exact_mod_cast hint
    linarith
  have h2 : (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + delta) ≤ 1 := by
    have e : (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + delta)
        = (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ delta := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    rw [e]
    calc (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ delta
        ≤ 1 * 1 := by
          apply mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
            (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num)
      _ = 1 := by norm_num
  calc (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ s
        * (1 / 2 : ℝ) ^ (s + delta)
      = ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d)
        * ((3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + delta)) := by ring
    _ ≤ (1 / 2) * 1 := by
        apply mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = 1 / 2 := by norm_num

/-- Product identity when `d = a + t`. -/
private theorem prod_eq {delta s a t : ℕ} :
    (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t) * (3 / 2 : ℝ) ^ s
        * (1 / 2 : ℝ) ^ (s + delta)
      = (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ delta := by
  have h1 : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a = (3 / 4 : ℝ) ^ a := by
    rw [← mul_pow]; norm_num
  have h2 : (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s = (3 / 4 : ℝ) ^ s := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t) * (3 / 2 : ℝ) ^ s
        * (1 / 2 : ℝ) ^ (s + delta)
      = ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a)
        * ((3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s)
        * (3 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ delta := by
        rw [pow_add, pow_add]; ring
    _ = (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ delta := by
        rw [h1, h2, pow_add]; ring

private theorem boxbound_zero {s a d : ℕ} (ha : 1 ≤ a)
    (hprod : 1 < (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ s
      * (1 / 2 : ℝ) ^ (s + 0))
    (ht : d - a < 5) : a ≤ d ∧ s ≤ 4 ∧ a ≤ 5 ∧ d - a ≤ 4 := by
  have had : a ≤ d := by
    by_contra h
    push_neg at h
    have := prod_le_of_lt (delta := 0) (s := s) ha h
    linarith
  have hd : d = a + (d - a) := by omega
  have hprod2 : 1 < (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ (d - a) := by
    have h := hprod
    rw [hd] at h
    have he := prod_eq (delta := 0) (s := s) (a := a) (t := d - a)
    rw [he] at h
    simpa using h
  have hR : (3 / 2 : ℝ) ^ (d - a) ≤ 81 / 16 := by
    calc (3 / 2 : ℝ) ^ (d - a) ≤ (3 / 2 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 81 / 16 := by norm_num
  have hsa : s + a ≤ 5 := by
    by_contra h
    push_neg at h
    have h1 : (4096 : ℝ) / 729 ≤ (4 / 3 : ℝ) ^ (s + a) := by
      calc (4096 : ℝ) / 729 = (4 / 3 : ℝ) ^ 6 := by norm_num
        _ ≤ (4 / 3 : ℝ) ^ (s + a) := pow_le_pow_right₀ (by norm_num) h
    have h2 : (4 / 3 : ℝ) ^ (s + a) < (3 / 2 : ℝ) ^ (d - a) := by
      have hpos : (0:ℝ) < (4 / 3 : ℝ) ^ (s + a) := by positivity
      have h3 := mul_lt_mul_of_pos_left hprod2 hpos
      rw [mul_one] at h3
      have h4 : (4 / 3 : ℝ) ^ (s + a) * ((3 / 4 : ℝ) ^ (s + a)
          * (3 / 2 : ℝ) ^ (d - a)) = (3 / 2 : ℝ) ^ (d - a) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      rw [h4] at h3
      exact h3
    linarith
  exact ⟨had, by omega, by omega, by omega⟩

private theorem boxbound_one {s a d : ℕ} (ha : 1 ≤ a)
    (hprod : 1 < (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ s
      * (1 / 2 : ℝ) ^ (s + 1))
    (ht : d - a < 6) : a ≤ d ∧ s ≤ 3 ∧ a ≤ 4 ∧ d - a ≤ 5 := by
  have had : a ≤ d := by
    by_contra h
    push_neg at h
    have := prod_le_of_lt (delta := 1) (s := s) ha h
    linarith
  have hd : d = a + (d - a) := by omega
  have hprod2 : 1 < (3 / 4 : ℝ) ^ (s + a) * ((3 / 2 : ℝ) ^ (d - a) * (1 / 2)) := by
    have h := hprod
    rw [hd] at h
    have he := prod_eq (delta := 1) (s := s) (a := a) (t := d - a)
    rw [he] at h
    have e1 : (1 / 2 : ℝ) ^ 1 = 1 / 2 := by norm_num
    rw [e1] at h
    convert h using 1
    ring
  have hR : (3 / 2 : ℝ) ^ (d - a) * (1 / 2) ≤ 243 / 64 := by
    have h1 : (3 / 2 : ℝ) ^ (d - a) ≤ (3 / 2 : ℝ) ^ 5 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h1 ⊢
    linarith
  have hsa : s + a ≤ 4 := by
    by_contra h
    push_neg at h
    have h1 : (1024 : ℝ) / 243 ≤ (4 / 3 : ℝ) ^ (s + a) := by
      calc (1024 : ℝ) / 243 = (4 / 3 : ℝ) ^ 5 := by norm_num
        _ ≤ (4 / 3 : ℝ) ^ (s + a) := pow_le_pow_right₀ (by norm_num) h
    have h2 : (4 / 3 : ℝ) ^ (s + a) < (3 / 2 : ℝ) ^ (d - a) * (1 / 2) := by
      have hpos : (0:ℝ) < (4 / 3 : ℝ) ^ (s + a) := by positivity
      have h3 := mul_lt_mul_of_pos_left hprod2 hpos
      rw [mul_one] at h3
      have h4 : (4 / 3 : ℝ) ^ (s + a) * ((3 / 4 : ℝ) ^ (s + a)
          * ((3 / 2 : ℝ) ^ (d - a) * (1 / 2)))
          = (3 / 2 : ℝ) ^ (d - a) * (1 / 2) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      rw [h4] at h3
      exact h3
    linarith
  exact ⟨had, by omega, by omega, by omega⟩

set_option maxHeartbeats 6400000 in
/-- `delta = 0`: CDEA is eliminated for `32/117 ≤ c < 2`. -/
theorem delta_zero_eliminated {s a d : ℕ} {c : ℝ}
    (hc : 32 / 117 ≤ c) (hc2 : c < 2) :
    ∃ t : ℕ, t ≤ s + min a d ∧
      (cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 0)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        ≤ acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + 0))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
      ∨ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 0)) ((3 / 2 : ℝ) ^ d)
            ((3 / 2 : ℝ) ^ s) c
          ≤ deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + 0))
              ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
      ∨ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 0)) ((3 / 2 : ℝ) ^ d)
            ((3 / 2 : ℝ) ^ s) c
          ≤ eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + 0))
              ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c) := by
  apply eliminated_of (delta := 0) (thr := 32 / 117) (tmin := 5)
    (smax := 4) (amax := 5) (tmax := 4) (by norm_num) (by norm_num) hc hc2 tail_zero
    (fun ha hprod ht => boxbound_zero ha hprod ht)
  intro s a t hs ha1 ha2 ht
  interval_cases s <;> interval_cases a <;> interval_cases t <;>
    by_contra h <;> push_neg at h <;>
    unfold acde cdea deac at h <;> norm_num at h <;> linarith

set_option maxHeartbeats 6400000 in
/-- `delta = 1`: CDEA is eliminated for `4886/30501 ≤ c < 2`. -/
theorem delta_one_eliminated {s a d : ℕ} {c : ℝ}
    (hc : 4886 / 30501 ≤ c) (hc2 : c < 2) :
    ∃ t : ℕ, t ≤ s + min a d ∧
      (cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        ≤ acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + 1))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
      ∨ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1)) ((3 / 2 : ℝ) ^ d)
            ((3 / 2 : ℝ) ^ s) c
          ≤ deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + 1))
              ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
      ∨ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1)) ((3 / 2 : ℝ) ^ d)
            ((3 / 2 : ℝ) ^ s) c
          ≤ eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t + 1))
              ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c) := by
  apply eliminated_of (delta := 1) (thr := 4886 / 30501) (tmin := 6)
    (smax := 3) (amax := 4) (tmax := 5) (by norm_num) (by norm_num) hc hc2 tail_one
    (fun ha hprod ht => boxbound_one ha hprod ht)
  intro s a t hs ha1 ha2 ht
  interval_cases s <;> interval_cases a <;> interval_cases t <;>
    by_contra h <;> push_neg at h <;>
    unfold acde cdea deac at h <;> norm_num at h <;> linarith

end CdeaDelta01Thresholds
