import Mathlib

/-!
One-level log identity and Jensen gap for the energy recursion
(part lean-c9abf7c2e3b2, note n-6b963ab8b1).

For positive `P : ZMod h → ℝ`, `smooth P i = (P (i-1) + 2 P i + P (i+1)) / 4`,
and positive `T : ZMod (2*h) → ℝ` with `T e + T (e + h) = 2 * smooth P (red e)`:
(a) `|ratio| < 1` and `T (lift i) * T (lift i + h) = smooth P i ^ 2 * (1 - ratio^2)`;
(b) the sum of `log T` over `ZMod (2*h)` splits as twice the sum of
    `log (smooth P)` plus the sum of `log (1 - ratio^2)`;
(c) `∑ log P ≤ ∑ log (smooth P)` (Jensen / weighted AM-GM).
-/

namespace EnergyLogJensen

noncomputable section

/-- The `(1/4, 1/2, 1/4)` smoothing of `P`. -/
def smooth {h : ℕ} (P : ZMod h → ℝ) (i : ZMod h) : ℝ :=
  (P (i - 1) + 2 * P i + P (i + 1)) / 4

/-- Lift `i : ZMod h` to `ZMod (2*h)` via its representative in `[0, h)`. -/
def lift {h : ℕ} (i : ZMod h) : ZMod (2 * h) :=
  (i.val : ZMod (2 * h))

/-- Reduce `e : ZMod (2*h)` modulo `h`. -/
def red {h : ℕ} (e : ZMod (2 * h)) : ZMod h :=
  (e.val : ZMod h)

/-- The relative deviation of `T` from the smoothed value at `lift i`. -/
def ratio {h : ℕ} (P : ZMod h → ℝ) (T : ZMod (2 * h) → ℝ) (i : ZMod h) : ℝ :=
  (T (lift i) - smooth P i) / smooth P i

theorem smooth_pos {h : ℕ} {P : ZMod h → ℝ} (hP : ∀ i, 0 < P i) (i : ZMod h) :
    0 < smooth P i := by
  unfold smooth
  have h1 := hP (i - 1)
  have h2 := hP i
  have h3 := hP (i + 1)
  linarith

/-- Abstract pair facts: positive `x, y` with `x + y = 2L`, `L > 0`. -/
theorem pair_abs_lt {x y L : ℝ} (hx : 0 < x) (hy : 0 < y) (hL : 0 < L)
    (hxy : x + y = 2 * L) : |(x - L) / L| < 1 := by
  rw [abs_div, abs_of_pos hL, div_lt_one hL]
  rw [abs_lt]
  constructor <;> linarith

theorem pair_mul {x y L : ℝ} (hL : L ≠ 0) (hxy : x + y = 2 * L) :
    x * y = L ^ 2 * (1 - ((x - L) / L) ^ 2) := by
  rw [show y = 2 * L - x by linarith]
  field_simp
  ring

/-- Pointwise weighted AM-GM: `smooth P i ^ 4 ≥ P (i-1) * P i ^ 2 * P (i+1)`. -/
theorem smooth_pow_four_ge {h : ℕ} {P : ZMod h → ℝ} (hP : ∀ i, 0 < P i)
    (i : ZMod h) :
    P (i - 1) * P i ^ 2 * P (i + 1) ≤ smooth P i ^ 4 := by
  set a := P (i - 1) with ha
  set b := P i with hb
  set c := P (i + 1) with hc
  have ha' : 0 < a := hP _
  have hb' : 0 < b := hP _
  have hc' : 0 < c := hP _
  have hu : a * c ≤ ((a + c) / 2) ^ 2 := by
    nlinarith [sq_nonneg (a - c)]
  have hL2 : (a + c) / 2 * b ≤ smooth P i ^ 2 := by
    unfold smooth
    rw [← ha, ← hb, ← hc]
    nlinarith [sq_nonneg ((a + c) / 2 - b)]
  have h1 : ((a + c) / 2 * b) ^ 2 ≤ (smooth P i ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL2)
      (add_nonneg (sq_nonneg (smooth P i))
        (mul_nonneg (by linarith : (0:ℝ) ≤ (a + c) / 2) hb'.le))]
  have h2 : a * c * b ^ 2 ≤ ((a + c) / 2) ^ 2 * b ^ 2 :=
    mul_le_mul_of_nonneg_right hu (sq_nonneg b)
  have h3 : ((a + c) / 2) ^ 2 * b ^ 2 = ((a + c) / 2 * b) ^ 2 := by ring
  have h4 : (smooth P i ^ 2) ^ 2 = smooth P i ^ 4 := by ring
  nlinarith [h1, h2, h3, h4]

/-- Pointwise Jensen gap for `log` at the smoothing weights. -/
theorem log_smooth_ge {h : ℕ} {P : ZMod h → ℝ} (hP : ∀ i, 0 < P i)
    (i : ZMod h) :
    Real.log (P (i - 1)) + 2 * Real.log (P i) + Real.log (P (i + 1))
      ≤ 4 * Real.log (smooth P i) := by
  have hprod : 0 < P (i - 1) * P i ^ 2 * P (i + 1) :=
    mul_pos (mul_pos (hP _) (pow_pos (hP _) 2)) (hP _)
  have hle := Real.log_le_log hprod (smooth_pow_four_ge hP i)
  rw [Real.log_mul (mul_pos (hP _) (pow_pos (hP _) 2)).ne' (hP _).ne',
    Real.log_mul (hP _).ne' (pow_pos (hP _) 2).ne',
    Real.log_pow, Real.log_pow] at hle
  push_cast at hle
  linarith

/-- (c) Jensen: smoothing does not decrease the sum of logs. -/
theorem sum_log_le_sum_log_smooth {h : ℕ} [NeZero h] {P : ZMod h → ℝ} (hP : ∀ i, 0 < P i) :
    ∑ i, Real.log (P i) ≤ ∑ i, Real.log (smooth P i) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => log_smooth_ge hP i)
  have hshift1 : ∑ i, Real.log (P (i - 1)) = ∑ i, Real.log (P i) :=
    (Equiv.subRight (1 : ZMod h)).sum_comp (fun i => Real.log (P i))
  have hshift2 : ∑ i, Real.log (P (i + 1)) = ∑ i, Real.log (P i) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod h))
      (fun i => Real.log (P (i + 1))) (fun i => Real.log (P i)) (fun i => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hshift1, hshift2, ← Finset.mul_sum] at hsum
  linarith

theorem val_lift {h : ℕ} [NeZero h] (hh : 0 < h) (i : ZMod h) : (lift i).val = i.val := by
  unfold lift
  exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt i; omega)

theorem red_lift {h : ℕ} [NeZero h] (hh : 0 < h) (i : ZMod h) : red (lift i) = i := by
  unfold red
  rw [val_lift hh]
  exact ZMod.natCast_zmod_val i

theorem lift_add_h {h : ℕ} (i : ZMod h) :
    lift i + (h : ZMod (2 * h)) = ((i.val + h : ℕ) : ZMod (2 * h)) := by
  unfold lift
  push_cast
  ring

theorem val_lift_add_h {h : ℕ} [NeZero h] (hh : 0 < h) (i : ZMod h) :
    (lift i + (h : ZMod (2 * h))).val = i.val + h := by
  rw [lift_add_h]
  exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt i; omega)

theorem red_lift_add_h {h : ℕ} [NeZero h] (hh : 0 < h) (i : ZMod h) :
    red (lift i + (h : ZMod (2 * h))) = i := by
  unfold red
  rw [val_lift_add_h hh]
  push_cast
  rw [ZMod.natCast_self, add_zero]
  exact ZMod.natCast_zmod_val i

/-- Pairing equivalence `ZMod h × Bool ≃ ZMod (2*h)`. -/
def pairEquiv {h : ℕ} [NeZero h] (hh : 0 < h) : ZMod h × Bool ≃ ZMod (2 * h) where
  toFun p := lift p.1 + if p.2 then (h : ZMod (2 * h)) else 0
  invFun e := (red e, decide (h ≤ e.val))
  left_inv p := by
    obtain ⟨i, b⟩ := p
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false, add_zero]
      have hval : ¬ h ≤ (lift i).val := by
        rw [val_lift hh]; exact not_le.mpr (ZMod.val_lt i)
      simp [red_lift hh, hval]
    | true =>
      simp only [if_true]
      have hval : h ≤ (lift i + (h : ZMod (2 * h))).val := by
        rw [val_lift_add_h hh]; omega
      simp [red_lift_add_h hh, hval]
  right_inv e := by
    haveI : NeZero (2 * h) := ⟨by omega⟩
    have he : e.val < 2 * h := ZMod.val_lt e
    have hredval : (red e).val = e.val % h := by
      unfold red
      exact ZMod.val_natCast h e.val
    by_cases hcase : h ≤ e.val
    · have hmod : e.val % h = e.val - h := by
        have h1 : e.val = (e.val - h) + h := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hcase, decide_true, if_true]
      rw [lift_add_h, hredval, hmod]
      have h2 : e.val - h + h = e.val := by omega
      rw [h2]
      exact ZMod.natCast_zmod_val e
    · have hmod : e.val % h = e.val := Nat.mod_eq_of_lt (by omega)
      simp only [hcase, decide_false, Bool.false_eq_true, ite_false, add_zero]
      unfold lift
      rw [hredval, hmod]
      exact ZMod.natCast_zmod_val e

/-- (a) `|ratio| < 1`. -/
theorem abs_ratio_lt_one {h : ℕ} [NeZero h] (hh : 0 < h) {P : ZMod h → ℝ}
    {T : ZMod (2 * h) → ℝ} (hP : ∀ i, 0 < P i) (hT : ∀ e, 0 < T e)
    (hpair : ∀ e, T e + T (e + (h : ZMod (2 * h))) = 2 * smooth P (red e))
    (i : ZMod h) : |ratio P T i| < 1 := by
  unfold ratio
  apply pair_abs_lt (hT _) (hT _) (smooth_pos hP i)
  have := hpair (lift i)
  rwa [red_lift hh] at this

/-- (a) `T (lift i) * T (lift i + h) = smooth P i ^ 2 * (1 - ratio^2)`. -/
theorem mul_pair_eq {h : ℕ} [NeZero h] (hh : 0 < h) {P : ZMod h → ℝ}
    {T : ZMod (2 * h) → ℝ} (hP : ∀ i, 0 < P i)
    (hpair : ∀ e, T e + T (e + (h : ZMod (2 * h))) = 2 * smooth P (red e))
    (i : ZMod h) :
    T (lift i) * T (lift i + (h : ZMod (2 * h)))
      = smooth P i ^ 2 * (1 - ratio P T i ^ 2) := by
  unfold ratio
  apply pair_mul (smooth_pos hP i).ne'
  have := hpair (lift i)
  rwa [red_lift hh] at this

/-- (b) One-level log identity over `ZMod (2*h)`. -/
theorem sum_log_identity {h : ℕ} [NeZero h] (hh : 0 < h) {P : ZMod h → ℝ}
    {T : ZMod (2 * h) → ℝ} (hP : ∀ i, 0 < P i) (hT : ∀ e, 0 < T e)
    (hpair : ∀ e, T e + T (e + (h : ZMod (2 * h))) = 2 * smooth P (red e)) :
    ∑ e, Real.log (T e)
      = 2 * ∑ i, Real.log (smooth P i)
        + ∑ i, Real.log (1 - ratio P T i ^ 2) := by
  have hpairlog : ∀ i, Real.log (T (lift i))
        + Real.log (T (lift i + (h : ZMod (2 * h))))
      = 2 * Real.log (smooth P i) + Real.log (1 - ratio P T i ^ 2) := by
    intro i
    have habs := abs_ratio_lt_one hh hP hT hpair i
    have hpos : 0 < 1 - ratio P T i ^ 2 := by
      have : ratio P T i ^ 2 < 1 := by
        rw [sq_lt_one_iff_abs_lt_one]; exact habs
      linarith
    rw [← Real.log_mul (hT _).ne' (hT _).ne', mul_pair_eq hh hP hpair i,
      Real.log_mul (pow_pos (smooth_pos hP i) 2).ne' hpos.ne', Real.log_pow]
    push_cast
    ring
  calc ∑ e, Real.log (T e)
      = ∑ p : ZMod h × Bool, Real.log (T (pairEquiv hh p)) :=
        ((pairEquiv hh).sum_comp (fun e => Real.log (T e))).symm
    _ = ∑ i, (Real.log (T (lift i))
          + Real.log (T (lift i + (h : ZMod (2 * h))))) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_bool]
        simp [pairEquiv]
        ring
    _ = ∑ i, (2 * Real.log (smooth P i) + Real.log (1 - ratio P T i ^ 2)) :=
        Finset.sum_congr rfl (fun i _ => hpairlog i)
    _ = 2 * ∑ i, Real.log (smooth P i)
          + ∑ i, Real.log (1 - ratio P T i ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]

end

end EnergyLogJensen
