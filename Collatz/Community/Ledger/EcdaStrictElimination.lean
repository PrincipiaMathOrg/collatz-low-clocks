import Mathlib
import Collatz.Community.Ledger.EcdaAffineReduction
import Collatz.Community.Ledger.EcdaCaseClassification

/-!
ECDA strict elimination, delta = 0,1 (lean-63c50271f358).
Paper: n-ef524cc36d, assembly n-d93c6f735a, closed forms
n-e826857c3b.  Builds on landed EcdaAffineReduction (stage 1)
and EcdaCaseClassification.  Abstract closed-form order values:
counts a = r-s, g = s+delta, d = k-s, e = s;
X = 2^-a, Y = 2^-g, U = (3/2)^d, V = (3/2)^s, A = c+2.
The third partner is ACDE(s+a) (transformed parameters
X' = 1, Y' = X*Y, U' = U/P, V' = V*P, P = (3/2)^a), which is
ACDE(min(r,k)) in the a <= d branch where it is used; in the
other branches a same-s partner already wins strictly.
Degenerate identities: a = 0 gives EACD = ECDA;
s = delta = 0 gives DEAC = ECDA.
-/

namespace CollatzConjecture.EcdaStrict

open CollatzConjecture.EcdaAffineReduction
open CollatzConjecture.EcdaCaseClassification

/-- Closed form ACDE. -/
def acde (c X Y U V : ℝ) : ℝ :=
  2 * (X * Y * U * V) - (c + 2) * Y * U * V + 2 * c * U * V
    - (c + 2) * V + 2

/-- Closed form DEAC. -/
def deac (c X Y U V : ℝ) : ℝ :=
  c * (X * Y * U * V) - (c + 2) * X * Y * V + 4 * X * Y
    - (c + 2) * Y + c

/-- Closed form EACD. -/
def eacd (c X Y U V : ℝ) : ℝ :=
  -2 * (X * Y * U * V) + 4 * U * X * Y - (c + 2) * U * Y
    + 2 * c * U - c

/-- Closed form ECDA. -/
def ecda (c X Y U V : ℝ) : ℝ :=
  -2 * (X * Y * U * V) + (2 - c) * U * X * Y + 2 * c * U * X
    + (2 - c) * X - 2

theorem eacd_sub_ecda (c X Y U V : ℝ) :
    eacd c X Y U V - ecda c X Y U V
      = D1 (c + 2) X Y + (U - 1) * eU c (c + 2) X Y := by
  unfold eacd ecda D1 eU
  ring

theorem deac_sub_ecda (c X Y U V : ℝ) :
    deac c X Y U V - ecda c X Y U V
      = D1 (c + 2) X Y + (U - 1) * dU c (c + 2) X Y V := by
  unfold deac ecda D1 dU
  ring

theorem acde_shift_sub_ecda {c X Y U V P : ℝ} (hP : P ≠ 0) :
    acde c 1 (X * Y) (U / P) (V * P) - ecda c X Y U V
      = M1 c (c + 2) X Y V P + (U - 1) * mU c X Y V := by
  unfold acde ecda M1 mU
  field_simp
  ring

/-- Degenerate identity: a = 0 (X = 1) gives EACD = ECDA. -/
theorem eacd_eq_ecda_of_X_eq_one (c Y U V : ℝ) :
    eacd c 1 Y U V = ecda c 1 Y U V := by
  have h := eacd_sub_ecda c 1 Y U V
  unfold D1 eU at h
  linarith [h]

/-- Degenerate identity: s = delta = 0 (Y = V = 1) gives
DEAC = ECDA. -/
theorem deac_eq_ecda_of_YV_eq_one (c X U : ℝ) :
    deac c X 1 U 1 = ecda c X 1 U 1 := by
  have h := deac_sub_ecda c X 1 U 1
  unfold D1 dU at h
  linarith [h]

/-- Strict weighted combo: dU < 0 < mU and N > 0 force
max D M > 0 for every U. -/
theorem weighted_max_pos {d m D1v M1v U : ℝ}
    (hd : d < 0) (hm : 0 < m) (hN : 0 < m * D1v - d * M1v) :
    0 < max (D1v + (U - 1) * d) (M1v + (U - 1) * m) := by
  by_contra hcon
  push Not at hcon
  have hD : D1v + (U - 1) * d ≤ 0 := le_trans (le_max_left _ _) hcon
  have hM : M1v + (U - 1) * m ≤ 0 := le_trans (le_max_right _ _) hcon
  have h1 : m * (D1v + (U - 1) * d) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hm) hD
  have h2 : 0 ≤ d * (M1v + (U - 1) * m) :=
    mul_nonneg_of_nonpos_of_nonpos (le_of_lt hd) hM
  have heq : m * (D1v + (U - 1) * d) - d * (M1v + (U - 1) * m)
      = m * D1v - d * M1v := by ring
  linarith

/-- Lower bound for D = DEAC - ECDA used in the d < a branch:
drop XY * (A*V*(U-1) + 4) ≥ 0. -/
theorem deac_sub_ecda_ge {c X Y U V : ℝ}
    (hc0 : 0 ≤ c) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (c + 2) * (1 - Y) - X * (2 - c) - X * U * (2 * c + Y * (2 - c))
      ≤ deac c X Y U V - ecda c X Y U V := by
  have hdrop : 0 ≤ X * Y * ((c + 2) * V * (U - 1) + 4) := by
    apply mul_nonneg (mul_nonneg hX hY)
    have h1 : 0 ≤ (c + 2) * V * (U - 1) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
      linarith
    linarith
  have heq : deac c X Y U V - ecda c X Y U V
      = ((c + 2) * (1 - Y) - X * (2 - c)
          - X * U * (2 * c + Y * (2 - c)))
        + X * Y * ((c + 2) * V * (U - 1) + 4) := by
    unfold deac ecda
    ring
  linarith [hdrop, heq.le]

-- ECDA strict elimination, delta in {0,1}: if a >= 1 and
-- not (s = delta = 0), ECDA(s) is strictly below the max of
-- EACD(s), DEAC(s), ACDE(s+a) for every c in [0,2).
set_option maxHeartbeats 1600000 in
theorem ecda_lt_max {s delta a d : ℕ} {c : ℝ}
    (hdelta : delta ≤ 1) (ha : 1 ≤ a)
    (hnd : ¬ (s = 0 ∧ delta = 0))
    (hc0 : 0 ≤ c) (hc2 : c < 2) :
    ecda c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)
      < max (eacd c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
          ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
        (max (deac c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
            ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
          (acde c 1 ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s + delta))
            ((3 / 2 : ℝ) ^ d / (3 / 2 : ℝ) ^ a)
            ((3 / 2 : ℝ) ^ s * (3 / 2 : ℝ) ^ a))) := by
  set X : ℝ := (1 / 2 : ℝ) ^ a with hXdef
  set Y : ℝ := (1 / 2 : ℝ) ^ (s + delta) with hYdef
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set P : ℝ := (3 / 2 : ℝ) ^ a with hPdef
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hU1 : 1 ≤ U := u_ge_one d
  have hV1 : 1 ≤ V := u_ge_one s
  have hPpos : 0 < P := by positivity
  have hXhalf : X ≤ 1 / 2 := x_le_half_of_a_ge_one ha
  have hsd1 : 1 ≤ s + delta := by
    by_contra h
    push Not at h
    interval_cases hs : s + delta
    · apply hnd
      constructor <;> omega
  have hYhalf : Y ≤ 1 / 2 := by
    have h : (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd1
    nlinarith [h]
  have hD1pos : 0 < D1 (c + 2) X Y := by
    unfold D1
    apply mul_pos (mul_pos (by linarith) (by linarith))
    linarith
  have hE := eacd_sub_ecda c X Y U V
  have hD := deac_sub_ecda c X Y U V
  have hM := acde_shift_sub_ecda (c := c) (X := X) (Y := Y)
    (U := U) (V := V) (P := P) (ne_of_gt hPpos)
  -- It suffices that one partner diff is positive.
  suffices hwin : 0 < D1 (c + 2) X Y + (U - 1) * eU c (c + 2) X Y
      ∨ 0 < D1 (c + 2) X Y + (U - 1) * dU c (c + 2) X Y V
      ∨ 0 < M1 c (c + 2) X Y V P + (U - 1) * mU c X Y V by
    rcases hwin with h | h | h
    · have : ecda c X Y U V < eacd c X Y U V := by linarith [hE, h]
      exact lt_of_lt_of_le this (le_max_left _ _)
    · have : ecda c X Y U V < deac c X Y U V := by linarith [hD, h]
      exact lt_of_lt_of_le this
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · have : ecda c X Y U V
          < acde c 1 (X * Y) (U / P) (V * P) := by linarith [hM, h]
      exact lt_of_lt_of_le this
        (le_trans (le_max_right _ _) (le_max_right _ _))
  by_cases hc23 : 2 / 3 ≤ c
  · -- c ≥ 2/3: EACD wins strictly (I3).
    left
    have hYA : Y * (c + 2) ≤ (c + 2) / 2 := by
      have := mul_le_mul_of_nonneg_right hYhalf
        (by linarith : (0:ℝ) ≤ c + 2)
      linarith [this]
    have heUge : 0 ≤ eU c (c + 2) X Y := by
      unfold eU
      apply mul_nonneg (by linarith)
      linarith [hYA, hc23]
    have h2 : 0 ≤ (U - 1) * eU c (c + 2) X Y :=
      mul_nonneg (by linarith) heUge
    linarith [hD1pos, h2]
  push Not at hc23
  by_cases hda : d < a
  · -- d < a: DEAC wins strictly.
    right; left
    have hXUhalf : X * U ≤ 1 / 2 := by
      have hXle : X ≤ (1 / 2 : ℝ) ^ (d + 1) := by
        have h : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ (d + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by omega)
        exact h
      have hprod : X * U ≤ (1 / 2 : ℝ) ^ (d + 1) * (3 / 2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hXle (by positivity)
      have heq : (1 / 2 : ℝ) ^ (d + 1) * (3 / 2 : ℝ) ^ d
          = (1 / 2) * (3 / 4 : ℝ) ^ d := by
        rw [pow_succ]
        have hxp : (1 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d
            = (3 / 4 : ℝ) ^ d := xp_eq d
        linarith [hxp]
      have h34 : (3 / 4 : ℝ) ^ d ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [hprod, heq.le, h34]
    have hlb := deac_sub_ecda_ge hc0 (le_of_lt hXpos)
      (le_of_lt hYpos) hU1 hV1
    -- D diff equals the affine form; bound it below.
    rw [hD] at hlb
    by_cases hY14 : Y ≤ 1 / 4
    · -- Y ≤ 1/4 bound: ≥ 1/4 + 3c/8.
      have h1 : X * (2 - c) ≤ (2 - c) / 2 := by
        have := mul_le_mul_of_nonneg_right hXhalf
          (by linarith : (0:ℝ) ≤ 2 - c)
        linarith [this]
      have h2 : X * U * (2 * c + Y * (2 - c))
          ≤ (1 / 2) * (2 * c + (2 - c) / 4) := by
        apply mul_le_mul hXUhalf _ (by positivity) (by norm_num)
        have := mul_le_mul_of_nonneg_right hY14
          (by linarith : (0:ℝ) ≤ 2 - c)
        linarith [this]
      have h3 : (c + 2) * (3 / 4) ≤ (c + 2) * (1 - Y) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
      linarith [hlb, h1, h2, h3, hc0]
    push Not at hY14
    -- Then s + delta = 1 and Y = 1/2.
    have hsd : s + delta = 1 := by
      by_contra h
      have h2 : 2 ≤ s + delta := by omega
      have hle : Y ≤ 1 / 4 := by
        have hh : (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
        nlinarith [hh]
      linarith
    have hYeq : Y = 1 / 2 := by rw [hYdef, hsd]; norm_num
    by_cases hd3 : 3 ≤ d
    · -- Y = 1/2, d ≥ 3: X ≤ 1/16, XU ≤ 27/128.
      have ha4 : 4 ≤ a := by omega
      have hX16 : X ≤ 1 / 16 := by
        have h : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha4
        nlinarith [h]
      have hXU : X * U ≤ 27 / 128 := by
        have hXle : X ≤ (1 / 2 : ℝ) ^ (d + 1) := by
          have h : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ (d + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (by omega)
          exact h
        have hprod : X * U ≤ (1 / 2) * (3 / 4 : ℝ) ^ d := by
          have hp := mul_le_mul_of_nonneg_right hXle
            (by positivity : (0:ℝ) ≤ U)
          have heq : (1 / 2 : ℝ) ^ (d + 1) * (3 / 2 : ℝ) ^ d
              = (1 / 2) * (3 / 4 : ℝ) ^ d := by
            rw [pow_succ]
            have hxp : (1 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d
                = (3 / 4 : ℝ) ^ d := xp_eq d
            linarith [hxp]
          nlinarith [hp, heq.le]
        have h34 : (3 / 4 : ℝ) ^ d ≤ 27 / 64 := by
          have h : (3 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hd3
          nlinarith [h]
        nlinarith [hprod, h34]
      have h1 : X * (2 - c) ≤ (2 - c) / 16 := by
        have := mul_le_mul_of_nonneg_right hX16
          (by linarith : (0:ℝ) ≤ 2 - c)
        linarith [this]
      have h2 : X * U * (2 * c + Y * (2 - c))
          ≤ (27 / 128) * (2 * c + (2 - c) / 2) := by
        apply mul_le_mul hXU _ (by positivity) (by norm_num)
        rw [hYeq]; linarith [hc0]
      nlinarith [hlb, h1, h2, hc0, hc23, hYeq]
    push Not at hd3
    by_cases ha4 : 4 ≤ a
    · -- Y = 1/2, d ≤ 2, a ≥ 4: X ≤ 1/16, XU ≤ 9/64.
      have hX16 : X ≤ 1 / 16 := by
        have h : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha4
        nlinarith [h]
      have hU94 : U ≤ 9 / 4 := by
        have h : (3 / 2 : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ 2 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [h]
      have hXU : X * U ≤ 9 / 64 := by
        have := mul_le_mul hX16 hU94 (by positivity) (by norm_num)
        nlinarith [this]
      have h1 : X * (2 - c) ≤ (2 - c) / 16 := by
        have := mul_le_mul_of_nonneg_right hX16
          (by linarith : (0:ℝ) ≤ 2 - c)
        linarith [this]
      have h2 : X * U * (2 * c + Y * (2 - c))
          ≤ (9 / 64) * (2 * c + (2 - c) / 2) := by
        apply mul_le_mul hXU _ (by positivity) (by norm_num)
        rw [hYeq]; linarith [hc0]
      nlinarith [hlb, h1, h2, hc0, hc23, hYeq]
    push Not at ha4
    -- Finite box: s+delta=1, a ∈ [1,3], d < a.
    have hsle : s ≤ 1 := by omega
    interval_cases a <;> interval_cases d <;>
      interval_cases s <;> interval_cases delta <;>
      norm_num [hXdef, hYdef, hUdef, hVdef, D1, dU] <;>
      linarith [hc0, hc23, hsd]
  · -- a ≤ d: affine-in-U branches.
    push Not at hda
    by_cases heU : 0 ≤ eU c (c + 2) X Y
    · left
      have h2 : 0 ≤ (U - 1) * eU c (c + 2) X Y :=
        mul_nonneg (by linarith) heU
      linarith [hD1pos, h2]
    push Not at heU
    by_cases hdU : 0 ≤ dU c (c + 2) X Y V
    · right; left
      have h2 : 0 ≤ (U - 1) * dU c (c + 2) X Y V :=
        mul_nonneg (by linarith) hdU
      linarith [hD1pos, h2]
    push Not at hdU
    -- Remaining: (s,delta) ∈ {(0,1),(1,1)}, weighted combo.
    have hcpos : 0 < c := by
      by_contra h
      push Not at h
      have hc0' : c = 0 := le_antisymm h hc0
      subst hc0'
      have := dU_nonneg_of_c_eq_zero (A := (0:ℝ) + 2)
        (by norm_num) (le_of_lt hXpos) (le_of_lt hYpos) hV1
      linarith [hdU, this]
    have h1 : 2 * c < Y * (c + 2) :=
      two_c_lt_of_eU_neg (by linarith) heU
    have h2 : Y * ((c + 2) * V - 2 + c) < 2 * c :=
      (dU_neg_iff hXpos).mp hdU
    have hXP34 : X * P ≤ 3 / 4 := by
      have heq : X * P = (3 / 4 : ℝ) ^ a := xp_eq a
      have h : (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      nlinarith [heq.le, h]
    have hcase : (s = 0 ∧ delta = 1) ∨ (s = 1 ∧ delta = 1) := by
      by_cases hs0 : s = 0
      · left
        refine ⟨hs0, ?_⟩
        interval_cases delta
        · exact absurd ⟨hs0, rfl⟩ hnd
        · rfl
      · have hVgt : 1 < V := by
          have h : (3 / 2 : ℝ) ^ 1 ≤ (3 / 2 : ℝ) ^ s :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [h]
        have hVY : V + Y < 2 :=
          v_add_y_lt_two (X := X) hcpos rfl hVgt h1 h2
        have hclass := classification hdelta hVY
        rcases hclass with ⟨rfl, rfl⟩ | h | h
        · exact absurd ⟨rfl, rfl⟩ hnd
        · exact Or.inl h
        · exact Or.inr h
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- (0,1): Y = 1/2, V = 1.
      have hYeq : Y = 1 / 2 := by rw [hYdef]; norm_num
      have hVeq : V = 1 := by rw [hVdef]; norm_num
      rw [hYeq, hVeq]
      have hmUpos : 0 < mU c X (1 / 2) 1 := by
        unfold mU
        nlinarith [hcpos, hXhalf]
      have hdU' : dU c (c + 2) X (1 / 2) 1 < 0 := by
        rwa [hYeq, hVeq] at hdU
      have hN : 0 < mU c X (1 / 2) 1 * D1 (c + 2) X (1 / 2)
          - dU c (c + 2) X (1 / 2) 1
            * M1 c (c + 2) X (1 / 2) 1 P := by
        apply case01_N_pos hcpos (le_of_lt hc23) rfl hXpos hXhalf
        by_cases ha1 : a = 1
        · left
          subst ha1
          constructor
          · rw [hXdef]; norm_num
          · rw [hPdef]; norm_num
        · right
          refine ⟨x_le_of_a_ge_two (by omega), ?_⟩
          have heq : X * P = (3 / 4 : ℝ) ^ a := xp_eq a
          have := xp_le_of_a_ge_two (a := a) (by omega)
          -- xp_le is about (1/2)^a * (3/2)^a = X * P
          exact this
      have hw := weighted_max_pos hdU' hmUpos hN
        (U := U) (D1v := D1 (c + 2) X (1 / 2))
        (M1v := M1 c (c + 2) X (1 / 2) 1 P)
      rcases lt_max_iff.mp hw with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · -- (1,1): Y = 1/4, V = 3/2.
      have hYeq : Y = 1 / 4 := by rw [hYdef]; norm_num
      have hVeq : V = 3 / 2 := by rw [hVdef]; norm_num
      rw [hYeq, hVeq]
      have hc27 : c < 2 / 7 := by
        rw [hYeq] at h1
        linarith [h1]
      have hc211 : 2 / 11 < c := by
        have hdU' : dU c (c + 2) X (1 / 4) (3 / 2) < 0 := by
          rwa [hYeq, hVeq] at hdU
        have hfactor : dU c (c + 2) X (1 / 4) (3 / 2)
            = X * (2 - 11 * c) / 8 := by
          unfold dU; ring
        rw [hfactor] at hdU'
        by_contra h
        push Not at h
        have : 0 ≤ X * (2 - 11 * c) / 8 := by
          apply div_nonneg _ (by norm_num)
          exact mul_nonneg (le_of_lt hXpos) (by linarith)
        linarith [hdU', this]
      have hmUpos : 0 < mU c X (1 / 4) (3 / 2) := by
        rw [case11_mU_eq]
        have hprod : (0:ℝ) ≤ (1 / 2 - X) * (17 * c - 2) := by
          by_cases h17 : 2 ≤ 17 * c
          · exact mul_nonneg (by linarith) (by linarith)
          · push Not at h17
            nlinarith [hcpos, hXpos, hXhalf, h17]
        nlinarith [hprod, hc211, hcpos, hXpos]
      have hdU' : dU c (c + 2) X (1 / 4) (3 / 2) < 0 := by
        rwa [hYeq, hVeq] at hdU
      have hN : 0 < mU c X (1 / 4) (3 / 2) * D1 (c + 2) X (1 / 4)
          - dU c (c + 2) X (1 / 4) (3 / 2)
            * M1 c (c + 2) X (1 / 4) (3 / 2) P :=
        case11_N_pos hc211 hc27 rfl hXpos hXhalf
          (le_of_lt hPpos) hXP34
      have hw := weighted_max_pos hdU' hmUpos hN
        (U := U) (D1v := D1 (c + 2) X (1 / 4))
        (M1v := M1 c (c + 2) X (1 / 4) (3 / 2) P)
      rcases lt_max_iff.mp hw with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

end CollatzConjecture.EcdaStrict
