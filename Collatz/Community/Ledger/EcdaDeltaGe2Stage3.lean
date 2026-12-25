import Mathlib

/-!
ECDA elimination for delta >= 2 (lean-fafe15e0e595 stage 3), from
n-f5a30c28f6 case (3), subcase t = a < d, s = 0 and s = 1.  Abstract
exact arithmetic only: block orders are the affine steps
A v=(v-2)/2, C v=(v+c)/2, D v=(3v+c)/2, E v=(3v-2)/2 iterated from 0 in
the written chronological order (same definitions as Stages 1 and 2).

With d = a + m, ECDA at s (counts a, g, a+m, s) is compared with the
partner s + a (counts 0, g+a, m, s+a) in the orders DEAC and ACDE.
Writing X=(1/2)^a, Q=(3/2)^a, Y=(1/2)^g, U=(3/2)^m, both gaps are affine
in U, with U-free crossing combinations:
* s = 0: 2Qc(1-X)*Gd + 2QXc(1-Y)*Ga = 2Qc(c+2)(1-QX)(1-XY);
* s = 1: sa*Gd - sd*Ga = Q(1-XY)N/4 with N > 0 termwise.
Main results: `ecda_le_max_partner_s0` (a >= 1, c in [0,2), any g, m)
and `ecda_le_max_partner_s1` (a >= 1, g >= 2, c in [0,2), any m).

NOT established in this file: the assembly of all cases into the full
max-over-s' statement, ChartAsk/flip realisation, any Q(B) consumer.
-/

namespace EcdaDeltaGe2Stage3

noncomputable def stepA (v : ℝ) : ℝ := (v - 2) / 2
noncomputable def stepC (c v : ℝ) : ℝ := (v + c) / 2
noncomputable def stepD (c v : ℝ) : ℝ := (3 * v + c) / 2
noncomputable def stepE (v : ℝ) : ℝ := (3 * v - 2) / 2

noncomputable def betaECDA (a g d e : ℕ) (c : ℝ) : ℝ :=
  stepA^[a] ((stepD c)^[d] ((stepC c)^[g] (stepE^[e] 0)))
noncomputable def betaDEAC (a g d e : ℕ) (c : ℝ) : ℝ :=
  (stepC c)^[g] (stepA^[a] (stepE^[e] ((stepD c)^[d] 0)))
noncomputable def betaACDE (a g d e : ℕ) (c : ℝ) : ℝ :=
  stepE^[e] ((stepD c)^[d] ((stepC c)^[g] (stepA^[a] 0)))

theorem iterA (a : ℕ) (v : ℝ) :
    stepA^[a] v = (1 / 2 : ℝ) ^ a * v - 2 + 2 * (1 / 2 : ℝ) ^ a := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepA, pow_succ]
      ring

theorem iterC (g : ℕ) (c v : ℝ) :
    (stepC c)^[g] v = (1 / 2 : ℝ) ^ g * v + c * (1 - (1 / 2 : ℝ) ^ g) := by
  induction g generalizing v with
  | zero => simp
  | succ g ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepC, pow_succ]
      ring

theorem iterD (d : ℕ) (c v : ℝ) :
    (stepD c)^[d] v = (3 / 2 : ℝ) ^ d * v + c * ((3 / 2 : ℝ) ^ d - 1) := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepD, pow_succ]
      ring

theorem iterE (e : ℕ) (v : ℝ) :
    stepE^[e] v = (3 / 2 : ℝ) ^ e * v - 2 * (3 / 2 : ℝ) ^ e + 2 := by
  induction e generalizing v with
  | zero => simp
  | succ e ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepE, pow_succ]
      ring

/-! ### Exact gap identities, s = 0 -/

theorem deac_gap_s0 (a g m : ℕ) (c : ℝ) :
    betaDEAC 0 (g + a) m a c - betaECDA a g (a + m) 0 c
      = -2 * (3 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a * c * (1 - (1 / 2 : ℝ) ^ g)
          * (3 / 2 : ℝ) ^ m
        + (-(3 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g * c
          - 2 * (3 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g
          - (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g * c
          + 2 * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g
          + (1 / 2 : ℝ) ^ a * c - 2 * (1 / 2 : ℝ) ^ a + c + 2) := by
  unfold betaDEAC betaECDA
  simp only [iterA, iterC, iterD, iterE, pow_add, pow_zero]
  ring

theorem acde_gap_s0 (a g m : ℕ) (c : ℝ) :
    betaACDE 0 (g + a) m a c - betaECDA a g (a + m) 0 c
      = 2 * (3 / 2 : ℝ) ^ a * c * (1 - (1 / 2 : ℝ) ^ a) * (3 / 2 : ℝ) ^ m
        + (-(3 / 2 : ℝ) ^ a * c - 2 * (3 / 2 : ℝ) ^ a
          + (1 / 2 : ℝ) ^ a * c - 2 * (1 / 2 : ℝ) ^ a + 4) := by
  unfold betaACDE betaECDA
  simp only [iterA, iterC, iterD, iterE, pow_add, pow_zero]
  ring

/-! ### Exact gap identities, s = 1 -/

theorem deac_gap_s1 (a g m : ℕ) (c : ℝ) :
    betaDEAC 0 (g + a) m (a + 1) c - betaECDA a g (a + m) 1 c
      = (3 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a
          * (5 * (1 / 2 : ℝ) ^ g * c + 2 * (1 / 2 : ℝ) ^ g - 4 * c) / 2
          * (3 / 2 : ℝ) ^ m
        + (-3 * (3 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g * c / 2
          - 3 * (3 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g
          - (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g * c
          + 2 * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g
          + (1 / 2 : ℝ) ^ a * c - 2 * (1 / 2 : ℝ) ^ a + c + 2) := by
  unfold betaDEAC betaECDA
  simp only [iterA, iterC, iterD, iterE, pow_add, pow_zero, pow_one]
  ring

theorem acde_gap_s1 (a g m : ℕ) (c : ℝ) :
    betaACDE 0 (g + a) m (a + 1) c - betaECDA a g (a + m) 1 c
      = (3 / 2 : ℝ) ^ a
          * (6 * c - 4 * (1 / 2 : ℝ) ^ a * c + 2 * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g
            - (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ g * c) / 2
          * (3 / 2 : ℝ) ^ m
        + (-3 * (3 / 2 : ℝ) ^ a * c / 2 - 3 * (3 / 2 : ℝ) ^ a
          + (1 / 2 : ℝ) ^ a * c - 2 * (1 / 2 : ℝ) ^ a + 4) := by
  unfold betaACDE betaECDA
  simp only [iterA, iterC, iterD, iterE, pow_add, pow_zero, pow_one]
  ring

/-! ### Abstract positivity -/

/-- s = 0: one of the two affine gaps is nonnegative. -/
theorem max_gap_nonneg_s0 (X Q Y U c : ℝ)
    (hX0 : 0 < X) (hX : X ≤ 1 / 2) (hQ : 0 < Q) (hq : X * Q ≤ 3 / 4)
    (hY0 : 0 < Y) (hY : Y ≤ 1) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    0 ≤ -2 * Q * X * c * (1 - Y) * U
        + (-Q * X * Y * c - 2 * Q * X * Y - X * Y * c + 2 * X * Y
          + X * c - 2 * X + c + 2)
      ∨ 0 ≤ 2 * Q * c * (1 - X) * U
        + (-Q * c - 2 * Q + X * c - 2 * X + 4) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hd, ha⟩ := hcon
  rcases hc0.lt_or_eq with hcpos | hczero
  · -- crossing combination
    have hkey : 2 * Q * c * (1 - X)
          * (-2 * Q * X * c * (1 - Y) * U
            + (-Q * X * Y * c - 2 * Q * X * Y - X * Y * c + 2 * X * Y
              + X * c - 2 * X + c + 2))
        + 2 * Q * X * c * (1 - Y)
          * (2 * Q * c * (1 - X) * U
            + (-Q * c - 2 * Q + X * c - 2 * X + 4))
        = 2 * Q * c * (c + 2) * (1 - Q * X) * (1 - X * Y) := by ring
    have hw1 : 0 < 2 * Q * c * (1 - X) := by
      have : 0 < 1 - X := by linarith
      positivity
    have hw2 : 0 ≤ 2 * Q * X * c * (1 - Y) := by
      have : 0 ≤ 1 - Y := by linarith
      positivity
    have hl1 := mul_neg_of_pos_of_neg hw1 hd
    have hl2 := mul_nonpos_of_nonneg_of_nonpos hw2 ha.le
    have hXY : X * Y ≤ 1 / 2 := by nlinarith
    have hr : 0 < 2 * Q * c * (c + 2) * (1 - Q * X) * (1 - X * Y) := by
      have h1 : 0 < 1 - Q * X := by nlinarith
      have h2 : 0 < 1 - X * Y := by linarith
      have h3 : 0 < c + 2 := by linarith
      positivity
    linarith
  · -- c = 0: the DEAC gap is the positive constant 2(1-X) - 2Y(XQ - X)
    subst hczero
    have hXY : 0 ≤ X * Y := by positivity
    have hqY : X * Q * Y ≤ 3 / 4 := by nlinarith
    nlinarith

/-- s = 1, g >= 2: one of the two affine gaps is nonnegative. -/
theorem max_gap_nonneg_s1 (X Q Y U c : ℝ)
    (hX0 : 0 < X) (hX : X ≤ 1 / 2) (hQ : 3 / 2 ≤ Q) (hq : X * Q ≤ 3 / 4)
    (hY0 : 0 < Y) (hY : Y ≤ 1 / 4) (hc0 : 0 ≤ c) (hc2 : c < 2)
    (hU : 0 ≤ U) :
    0 ≤ Q * X * (5 * Y * c + 2 * Y - 4 * c) / 2 * U
        + (-3 * Q * X * Y * c / 2 - 3 * Q * X * Y - X * Y * c + 2 * X * Y
          + X * c - 2 * X + c + 2)
      ∨ 0 ≤ Q * (6 * c - 4 * X * c + 2 * X * Y - X * Y * c) / 2 * U
        + (-3 * Q * c / 2 - 3 * Q + X * c - 2 * X + 4) := by
  set q : ℝ := X * Q with hqdef
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < q := by positivity
  have hq32 : 3 * X / 2 ≤ q := by
    rw [hqdef]; nlinarith
  have hXY0 : 0 < X * Y := by positivity
  have hXY : X * Y ≤ 1 / 8 := by nlinarith
  have hqY : q * Y ≤ 3 / 16 := by nlinarith
  by_cases hsd : 0 ≤ Q * X * (5 * Y * c + 2 * Y - 4 * c) / 2
  · left
    -- constant term d0 = (c+2)(1 - 3qY/2) - X(2-c)(1-Y) >= 7/16
    have hd0 : -3 * Q * X * Y * c / 2 - 3 * Q * X * Y - X * Y * c + 2 * X * Y
          + X * c - 2 * X + c + 2
        = (c + 2) * (1 - 3 / 2 * (q * Y)) - X * (2 - c) * (1 - Y) := by
      rw [hqdef]; ring
    have h1 : 23 / 16 ≤ (c + 2) * (1 - 3 / 2 * (q * Y)) := by
      have ha : (23 / 32 : ℝ) ≤ 1 - 3 / 2 * (q * Y) := by linarith
      have hb : (2 : ℝ) ≤ c + 2 := by linarith
      nlinarith
    have h2 : X * (2 - c) * (1 - Y) ≤ 1 := by
      have ha : 0 ≤ 2 - c := by linarith
      have hb : X * (2 - c) ≤ 1 := by nlinarith
      have hc' : 0 ≤ X * (2 - c) := by positivity
      nlinarith
    have hslopeU : 0 ≤ Q * X * (5 * Y * c + 2 * Y - 4 * c) / 2 * U :=
      mul_nonneg hsd hU
    rw [hd0]
    linarith
  · push_neg at hsd
    by_contra hcon
    push_neg at hcon
    obtain ⟨hd, ha⟩ := hcon
    set sd : ℝ := Q * X * (5 * Y * c + 2 * Y - 4 * c) / 2 with hsddef
    set sa : ℝ := Q * (6 * c - 4 * X * c + 2 * X * Y - X * Y * c) / 2 with hsadef
    have hsa : 0 < sa := by
      have h1 : 0 ≤ c * (6 - 4 * X - X * Y) := by
        apply mul_nonneg hc0; nlinarith
      have h2 : 0 < 6 * c - 4 * X * c + 2 * X * Y - X * Y * c := by
        nlinarith
      rw [hsadef]; positivity
    -- N = 4Y(3q-2X) + 8c(3-3q-X) + c^2(12+4X-12q-3qY-2XY) + 8XYc > 0
    have hN : 0 < 4 * Y * (3 * q - 2 * X) + 8 * c * (3 - 3 * q - X)
        + c ^ 2 * (12 + 4 * X - 12 * q - 3 * (q * Y) - 2 * (X * Y))
        + 8 * (X * Y) * c := by
      have t1 : 0 < 4 * Y * (3 * q - 2 * X) := by
        have : 0 < 3 * q - 2 * X := by linarith
        positivity
      have t2 : 0 ≤ 8 * c * (3 - 3 * q - X) := by
        have : 0 ≤ 3 - 3 * q - X := by linarith
        positivity
      have t3 : 0 ≤ c ^ 2 * (12 + 4 * X - 12 * q - 3 * (q * Y) - 2 * (X * Y)) := by
        have : 0 ≤ 12 + 4 * X - 12 * q - 3 * (q * Y) - 2 * (X * Y) := by linarith
        positivity
      have t4 : 0 ≤ 8 * (X * Y) * c := by positivity
      linarith
    have hkey : sa
          * (sd * U + (-3 * Q * X * Y * c / 2 - 3 * Q * X * Y - X * Y * c
            + 2 * X * Y + X * c - 2 * X + c + 2))
        - sd * (sa * U + (-3 * Q * c / 2 - 3 * Q + X * c - 2 * X + 4))
        = Q * (1 - X * Y)
          * (4 * Y * (3 * q - 2 * X) + 8 * c * (3 - 3 * q - X)
            + c ^ 2 * (12 + 4 * X - 12 * q - 3 * (q * Y) - 2 * (X * Y))
            + 8 * (X * Y) * c) / 4 := by
      rw [hsadef, hsddef, hqdef]; ring
    have hl1 := mul_neg_of_pos_of_neg hsa hd
    have hl3 : sd * (sa * U + (-3 * Q * c / 2 - 3 * Q + X * c - 2 * X + 4)) > 0 :=
      mul_pos_of_neg_of_neg hsd ha
    have hr : 0 < Q * (1 - X * Y)
          * (4 * Y * (3 * q - 2 * X) + 8 * c * (3 - 3 * q - X)
            + c ^ 2 * (12 + 4 * X - 12 * q - 3 * (q * Y) - 2 * (X * Y))
            + 8 * (X * Y) * c) / 4 := by
      have : 0 < 1 - X * Y := by linarith
      positivity
    linarith

/-! ### Bounds on the powers -/

theorem half_pow_le (a : ℕ) (ha : 1 ≤ a) : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by
  calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    _ = 1 / 2 := by norm_num

theorem three_half_pow_ge (a : ℕ) (ha : 1 ≤ a) : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ a := by
  calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := by norm_num
    _ ≤ (3 / 2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha

theorem prod_pow_le (a : ℕ) (ha : 1 ≤ a) :
    (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a ≤ 3 / 4 := by
  rw [← mul_pow]
  calc ((1 / 2 : ℝ) * (3 / 2)) ^ a ≤ ((1 / 2 : ℝ) * (3 / 2)) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    _ = 3 / 4 := by norm_num

/-! ### Main statements -/

/-- Case (3), t = a < d, s = 0: ECDA at s = 0 (counts a, g, a+m, 0) is at
most the larger of DEAC and ACDE at the partner s' = a
(counts 0, g+a, m, a). -/
theorem ecda_le_max_partner_s0 (a g m : ℕ) (c : ℝ) (ha : 1 ≤ a)
    (hc0 : 0 ≤ c) (hc2 : c < 2) :
    betaECDA a g (a + m) 0 c
      ≤ max (betaDEAC 0 (g + a) m a c) (betaACDE 0 (g + a) m a c) := by
  have hX0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  have hY0 : (0 : ℝ) < (1 / 2 : ℝ) ^ g := by positivity
  have hY1 : (1 / 2 : ℝ) ^ g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hQ0 : (0 : ℝ) < (3 / 2 : ℝ) ^ a := by positivity
  have hq := prod_pow_le a ha
  rcases max_gap_nonneg_s0 ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ g)
      ((3 / 2 : ℝ) ^ m) c hX0 (half_pow_le a ha) hQ0 hq hY0 hY1 hc0 hc2 with h | h
  · have hid := deac_gap_s0 a g m c
    have : betaECDA a g (a + m) 0 c ≤ betaDEAC 0 (g + a) m a c := by
      have : 0 ≤ betaDEAC 0 (g + a) m a c - betaECDA a g (a + m) 0 c := by
        rw [hid]; linarith
      linarith
    exact le_max_of_le_left this
  · have hid := acde_gap_s0 a g m c
    have : betaECDA a g (a + m) 0 c ≤ betaACDE 0 (g + a) m a c := by
      have : 0 ≤ betaACDE 0 (g + a) m a c - betaECDA a g (a + m) 0 c := by
        rw [hid]; linarith
      linarith
    exact le_max_of_le_right this

/-- Case (3), t = a < d, s = 1 (so g >= 2 when delta >= 1): ECDA at
s = 1 (counts a, g, a+m, 1) is at most the larger of DEAC and ACDE at
the partner s' = a + 1 (counts 0, g+a, m, a+1). -/
theorem ecda_le_max_partner_s1 (a g m : ℕ) (c : ℝ) (ha : 1 ≤ a) (hg : 2 ≤ g)
    (hc0 : 0 ≤ c) (hc2 : c < 2) :
    betaECDA a g (a + m) 1 c
      ≤ max (betaDEAC 0 (g + a) m (a + 1) c) (betaACDE 0 (g + a) m (a + 1) c) := by
  have hX0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  have hY0 : (0 : ℝ) < (1 / 2 : ℝ) ^ g := by positivity
  have hY : (1 / 2 : ℝ) ^ g ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ g ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
      _ = 1 / 4 := by norm_num
  have hU : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ m := by positivity
  have hq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a ≤ 3 / 4 := prod_pow_le a ha
  rcases max_gap_nonneg_s1 ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ g)
      ((3 / 2 : ℝ) ^ m) c hX0 (half_pow_le a ha) (three_half_pow_ge a ha) hq
      hY0 hY hc0 hc2 hU with h | h
  · have hid := deac_gap_s1 a g m c
    have : betaECDA a g (a + m) 1 c ≤ betaDEAC 0 (g + a) m (a + 1) c := by
      have : 0 ≤ betaDEAC 0 (g + a) m (a + 1) c - betaECDA a g (a + m) 1 c := by
        rw [hid]; linarith
      linarith
    exact le_max_of_le_left this
  · have hid := acde_gap_s1 a g m c
    have : betaECDA a g (a + m) 1 c ≤ betaACDE 0 (g + a) m (a + 1) c := by
      have : 0 ≤ betaACDE 0 (g + a) m (a + 1) c - betaECDA a g (a + m) 1 c := by
        rw [hid]; linarith
      linarith
    exact le_max_of_le_right this

end EcdaDeltaGe2Stage3
