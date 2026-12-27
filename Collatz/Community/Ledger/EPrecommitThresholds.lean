import Mathlib

/-!
Abstract E precommit thresholds, joint robustness, and overshoot ordering
(thinking-g slices 188-190, freeze v29, notes n-f8f3aa055b, n-5844847716,
n-5566c46ff1).  Abstract reals only: no census identification and no
persistence is established here.

Correction to the delegated overshoot statement: for a finite equal
T-progress step `p`, the exact sign of the da-only minus db-only difference
is the sign of `(1-b)*(E-T)-p`, not purely the sign of `E-T`.  The pure
sign rule is the infinitesimal limit; see `overshoot_counterexample`.
-/

namespace EPrecommitThresholds

/-- The abstract frontier function. -/
noncomputable def E (a b : ℝ) : ℝ := (10 + 10 * a) / (1 - b)

/-- Frozen instance parameters (slice 188). -/
noncomputable def a0 : ℝ := 637784 / 1000000
noncomputable def b0 : ℝ := 288366 / 1000000

/-- The db-only cut reaching `E = 20` from `(a0, b0)`. -/
noncomputable def xcap : ℝ := 107258 / 1000000

/-- Gain from a db precommit cut `x`. -/
noncomputable def gain (x : ℝ) : ℝ := E a0 b0 - E a0 (b0 - x)

/-- Regret model: quadratic on `[0.03, 0.08]`, slope `1` above `0.08`. -/
noncomputable def R (x : ℝ) : ℝ :=
  if x ≤ 8 / 100 then (x - 3 / 100) ^ 2 / (1 / 10)
  else 25 / 1000 + (x - 8 / 100)

/-- Objective maximised over the precommit cut: `gain x - w * R x`. -/
noncomputable def obj (w x : ℝ) : ℝ := gain x - w * R x

/-- Progress needed for `E ≤ T`: `P(T) = 10*a0 + T*b0 - T + 10`. -/
noncomputable def P (T : ℝ) : ℝ := 10 * a0 + T * b0 - T + 10

theorem instance_values :
    10 + 10 * a0 = 204723 / 12500 ∧ 1 - b0 = 355817 / 500000 ∧
    1 - b0 + xcap = 204723 / 250000 ∧ E a0 (b0 - xcap) = 20 ∧
    R xcap = 26129 / 500000 := by
  refine ⟨by norm_num [a0], by norm_num [b0], by norm_num [b0, xcap],
    by norm_num [E, a0, b0, xcap], ?_⟩
  unfold R xcap
  norm_num

/-- Finite-difference identity for the gain. -/
theorem gain_eq {x : ℝ} (hx : 1 - b0 + x ≠ 0) :
    gain x = (10 + 10 * a0) * x / ((1 - b0) * (1 - b0 + x)) := by
  have h1 : (1 : ℝ) - b0 ≠ 0 := by norm_num [b0]
  unfold gain E
  rw [show (1 : ℝ) - (b0 - x) = 1 - b0 + x by ring]
  field_simp
  ring

/-- Increment identity: the discrete marginal gain. -/
theorem gain_increment {x y : ℝ} (hx : 1 - b0 + x ≠ 0)
    (hy : 1 - b0 + y ≠ 0) :
    gain y - gain x =
      (10 + 10 * a0) * (y - x) / ((1 - b0 + x) * (1 - b0 + y)) := by
  unfold gain E
  rw [show (1 : ℝ) - (b0 - y) = 1 - b0 + y by ring,
    show (1 : ℝ) - (b0 - x) = 1 - b0 + x by ring]
  field_simp
  ring

/-- Marginal gain `m(x) = (10+10*a0)/(1-b0+x)^2` is antitone where the
denominator is positive. -/
theorem marginal_antitone {x y : ℝ} (hxy : x ≤ y) (hx : 0 < 1 - b0 + x) :
    (10 + 10 * a0) / (1 - b0 + y) ^ 2 ≤ (10 + 10 * a0) / (1 - b0 + x) ^ 2 := by
  have hN : (0 : ℝ) ≤ 10 + 10 * a0 := by norm_num [a0]
  have hy : 0 < 1 - b0 + y := by linarith
  gcongr

/-- Exact marginal thresholds at `x = 0.08` and at the db-only cap. -/
theorem marginal_values :
    (10 + 10 * a0) / (1 - b0 + 8 / 100) ^ 2 =
      454940000000 / 17407899721 ∧
    (10 + 10 * a0) / (1 - b0 + xcap) ^ 2 = 5000000 / 204723 := by
  constructor <;> norm_num [a0, b0, xcap]

/-- The regret function has slope at most `1` on `[0.03, xcap]`. -/
theorem R_slope_le_one {x y : ℝ} (hx : 3 / 100 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ xcap) : R y - R x ≤ y - x := by
  unfold R
  split_ifs with hy8 hx8 hx8
  · -- both in the quadratic region
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
      (show (0 : ℝ) ≤ 10 / 100 - (x + y - 6 / 100) by linarith)]
  · -- y quadratic, x linear is impossible since x ≤ y
    linarith
  · -- x quadratic, y linear: equality case is x = 0.08
    have hsq : (x - 3 / 100) ^ 2 / (1 / 10) =
        10 * (x - 8 / 100) ^ 2 + (x - 55 / 1000) := by ring
    rw [hsq]
    nlinarith [sq_nonneg (x - 8 / 100)]
  · -- both linear
    linarith

/-- The regret function is monotone on `[0.03, xcap]`. -/
theorem R_mono {x y : ℝ} (hx : 3 / 100 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ xcap) : R x ≤ R y := by
  unfold R
  split_ifs with hy8 hx8 hx8
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
      (show (0 : ℝ) ≤ x + y - 6 / 100 by linarith)]
  · -- x quadratic, y linear (split_ifs order is x-branch first here)
    have hkey : (x - 3 / 100) ^ 2 / (1 / 10 : ℝ) =
        10 * (x - 3 / 100) ^ 2 := by ring
    rw [hkey]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 8 / 100 - x by linarith)
      (show (0 : ℝ) ≤ x + 2 / 100 by linarith)]
  · -- x linear, y quadratic is impossible since x ≤ y
    linarith
  · linarith

/-- Linear form of `R` at and above `0.08` (both branches agree at `0.08`). -/
theorem R_linear {x : ℝ} (hx : 8 / 100 ≤ x) :
    R x = 25 / 1000 + (x - 8 / 100) := by
  unfold R
  split_ifs with h
  · have : x = 8 / 100 := le_antisymm h hx
    subst this
    norm_num
  · rfl

/-- Full db-only precommit is optimal iff `w` is at most the marginal gain
at the cap, `5000000/204723 ≈ 24.423245` (sufficiency direction, algebraic). -/
theorem obj_cap_optimal {w x : ℝ} (hw : w ≤ 5000000 / 204723)
    (hx : 3 / 100 ≤ x) (hxcap : x ≤ xcap) :
    obj w x ≤ obj w xcap := by
  have hN : (0 : ℝ) < 10 + 10 * a0 := by norm_num [a0]
  have hdx : (0 : ℝ) ≤ xcap - x := by linarith
  have hdenx : (0 : ℝ) < 1 - b0 + x := by
    have : (0 : ℝ) < 1 - b0 := by norm_num [b0]
    linarith
  have hdencap : (0 : ℝ) < 1 - b0 + xcap := by norm_num [b0, xcap]
  have hinc := gain_increment (x := x) (y := xcap)
    (ne_of_gt hdenx) (ne_of_gt hdencap)
  have hgain : (5000000 / 204723) * (xcap - x) ≤ gain xcap - gain x := by
    rw [hinc]
    have hform : (5000000 / 204723 : ℝ) * (xcap - x) =
        (10 + 10 * a0) * (xcap - x) / (1 - b0 + xcap) ^ 2 := by
      norm_num [a0, b0, xcap]
      ring
    rw [hform]
    gcongr
    · nlinarith [hdenx, hdencap, hxcap]
  have hR : R xcap - R x ≤ xcap - x := R_slope_le_one hx hxcap le_rfl
  have hRnn : (0 : ℝ) ≤ R xcap - R x := by
    have := R_mono hx hxcap le_rfl
    linarith
  have hwR : w * (R xcap - R x) ≤ (5000000 / 204723) * (xcap - x) :=
    le_trans (mul_le_mul_of_nonneg_right hw hRnn)
      (mul_le_mul_of_nonneg_left hR (by norm_num))
  unfold obj
  linarith [hgain, hwR]

/-- If `w` is at most the marginal gain at `0.08`
(`454940000000/17407899721 ≈ 26.134112`), the objective at `0.08` beats
every smaller cut: the optimiser is at least `0.08`. -/
theorem obj_eight_ge_below {w x : ℝ}
    (hw : w ≤ 454940000000 / 17407899721)
    (hx : 3 / 100 ≤ x) (hx8 : x ≤ 8 / 100) :
    obj w x ≤ obj w (8 / 100) := by
  have hN : (0 : ℝ) < 10 + 10 * a0 := by norm_num [a0]
  have hdx : (0 : ℝ) ≤ 8 / 100 - x := by linarith
  have hdenx : (0 : ℝ) < 1 - b0 + x := by
    have : (0 : ℝ) < 1 - b0 := by norm_num [b0]
    linarith
  have hden8 : (0 : ℝ) < 1 - b0 + 8 / 100 := by norm_num [b0]
  have hinc := gain_increment (x := x) (y := 8 / 100)
    (ne_of_gt hdenx) (ne_of_gt hden8)
  have hgain : (454940000000 / 17407899721) * (8 / 100 - x) ≤
      gain (8 / 100) - gain x := by
    rw [hinc]
    have hform : (454940000000 / 17407899721 : ℝ) * (8 / 100 - x) =
        (10 + 10 * a0) * (8 / 100 - x) / (1 - b0 + 8 / 100) ^ 2 := by
      norm_num [a0, b0]
      ring
    rw [hform]
    gcongr
    · nlinarith [hdenx, hden8, hx8]
  have hR : R (8 / 100) - R x ≤ 8 / 100 - x :=
    R_slope_le_one hx hx8 (by norm_num [xcap])
  have hRnn : (0 : ℝ) ≤ R (8 / 100) - R x := by
    have := R_mono hx hx8 (by norm_num [xcap])
    linarith
  have hwR : w * (R (8 / 100) - R x) ≤
      (454940000000 / 17407899721) * (8 / 100 - x) :=
    le_trans (mul_le_mul_of_nonneg_right hw hRnn)
      (mul_le_mul_of_nonneg_left hR (by norm_num))
  unfold obj
  linarith [hgain, hwR]

/-- If `w` exceeds the marginal gain at `0.08`, the objective is strictly
decreasing above `0.08`: the optimiser is interior, below `0.08`. -/
theorem obj_decreasing_above_eight {w x y : ℝ}
    (hw : 454940000000 / 17407899721 < w)
    (hx : 8 / 100 ≤ x) (hxy : x < y) (hy : y ≤ xcap) :
    obj w y < obj w x := by
  have hN : (0 : ℝ) < 10 + 10 * a0 := by norm_num [a0]
  have hdy : (0 : ℝ) < y - x := by linarith
  have hdenx : (0 : ℝ) < 1 - b0 + x := by
    have : (0 : ℝ) < 1 - b0 := by norm_num [b0]
    linarith
  have hdeny : (0 : ℝ) < 1 - b0 + y := by linarith
  have hden8 : (0 : ℝ) < 1 - b0 + 8 / 100 := by norm_num [b0]
  have hinc := gain_increment (x := x) (y := y)
    (ne_of_gt hdenx) (ne_of_gt hdeny)
  have hgain : gain y - gain x ≤
      (454940000000 / 17407899721) * (y - x) := by
    rw [hinc]
    have hform : (454940000000 / 17407899721 : ℝ) * (y - x) =
        (10 + 10 * a0) * (y - x) / (1 - b0 + 8 / 100) ^ 2 := by
      norm_num [a0, b0]
      ring
    rw [hform]
    gcongr
    · nlinarith [hdenx, hdeny, hden8, hx, hxy]
  have hR : R y - R x = y - x := by
    rw [R_linear (by linarith), R_linear hx]
    ring
  have hwR : (454940000000 / 17407899721 : ℝ) * (y - x) < w * (y - x) :=
    mul_lt_mul_of_pos_right hw hdy
  have hwR2 : w * R y - w * R x = w * (y - x) := by
    rw [← mul_sub, hR]
  unfold obj
  linarith [hgain, hwR, hwR2]

/-- `E a0 b0 ≤ T` iff the progress deficit `P T` is nonpositive. -/
theorem E_le_iff_P_nonpos {T : ℝ} : E a0 b0 ≤ T ↔ P T ≤ 0 := by
  have h1 : (0 : ℝ) < 1 - b0 := by norm_num [b0]
  unfold E P
  rw [div_le_iff₀ h1]
  constructor <;> intro h <;> linarith

/-- Joint robustness identity (slice 189): guaranteeing `Tlo` against a db
shortfall `s`, relative to target `20`, costs extra progress
`(1-b0)*(20-Tlo) + Tlo*s`, priced at `Tlo`, not at `20`. -/
theorem extraD_identity (Tlo s : ℝ) :
    (P Tlo - P 20) + Tlo * s = (1 - b0) * (20 - Tlo) + Tlo * s := by
  unfold P
  ring

theorem extraD_instance :
    P 20 = 53629 / 25000 ∧ P (39 / 2) = 2500977 / 1000000 ∧
    (P (39 / 2) - P 20) + (39 / 2) * (1 / 100) = 550817 / 1000000 := by
  refine ⟨by norm_num [P, a0, b0], by norm_num [P, a0, b0],
    by norm_num [P, a0, b0]⟩

/-- Exact finite-step overshoot difference: equal T-progress `p`, da-only
cut `p/10` versus db-only cut `p/T`. -/
theorem overshoot_diff {a b T p : ℝ} (hT : T ≠ 0) (hb : 1 - b ≠ 0)
    (hdb : 1 - b + p / T ≠ 0) :
    E (a - p / 10) b - E a (b - p / T) =
      p * ((1 - b) * (E a b - T) - p) / (T * (1 - b) * (1 - b + p / T)) := by
  have hne : p - b * T + T ≠ 0 := by
    intro h
    apply hdb
    have hform : (1 : ℝ) - b + p / T = (p - b * T + T) / T := by
      field_simp
      ring
    rw [hform, h]
    simp
  unfold E
  rw [show (1 : ℝ) - (b - p / T) = 1 - b + p / T by ring]
  field_simp [hT, hb, hdb, hne]
  linear_combination (-10 * a + p - 10) * inv_mul_cancel₀ hne

/-- Exact sign rule: da-only wins iff `(1-b)*(E-T) < p`.  In particular
`E ≤ T` always makes da win, and db can win only when
`E > T + p/(1-b)`. -/
theorem overshoot_da_wins_iff {a b T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hb : b < 1) (hdb : 0 < 1 - b + p / T) :
    E (a - p / 10) b < E a (b - p / T) ↔ (1 - b) * (E a b - T) < p := by
  have hdiff := overshoot_diff (a := a) (b := b) (T := T) (p := p)
    (ne_of_gt hT) (by linarith) (ne_of_gt hdb)
  have hden : (0 : ℝ) < T * (1 - b) * (1 - b + p / T) := by positivity
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hnum : (0 : ℝ) ≤ p * ((1 - b) * (E a b - T) - p) := by
      nlinarith [hp, hc]
    have : (0 : ℝ) ≤ E (a - p / 10) b - E a (b - p / T) := by
      rw [hdiff]
      positivity
    linarith
  · intro h
    have hnum : p * ((1 - b) * (E a b - T) - p) < 0 := by
      nlinarith [hp, h]
    have : E (a - p / 10) b - E a (b - p / T) < 0 := by
      rw [hdiff]
      exact div_neg_of_neg_of_pos hnum hden
    linarith

/-- Slice 190 instances: at `E = 18 < T = 20` da wins; at `E = 22 > 20`
db wins, for progress `p = 0.2`. -/
theorem overshoot_instances :
    E (44 / 100 - (2 / 10) / 10) (20 / 100) = 71 / 4 ∧
    E (44 / 100) (20 / 100 - (2 / 10) / 20) = 160 / 9 ∧
    E (76 / 100 - (2 / 10) / 10) (20 / 100) = 87 / 4 ∧
    E (76 / 100) (20 / 100 - (2 / 10) / 20) = 1760 / 81 := by
  refine ⟨by norm_num [E], by norm_num [E], by norm_num [E],
    by norm_num [E]⟩

/-- Correction witness: the pure sign rule `da wins iff E < T` is false for
finite steps.  Here `E = 20.1 > T = 20`, yet with progress `p = 1` the
da-only cut still wins, as `(1-b)*(E-T) = 0.08 < 1 = p`. -/
theorem overshoot_counterexample :
    E (608 / 1000) (20 / 100) = 201 / 10 ∧
    E (608 / 1000 - 1 / 10) (20 / 100) <
      E (608 / 1000) (20 / 100 - 1 / 20) := by
  constructor <;> norm_num [E]

#print axioms obj_cap_optimal
#print axioms overshoot_da_wins_iff

end EPrecommitThresholds
