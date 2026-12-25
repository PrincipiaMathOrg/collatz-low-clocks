import Mathlib

/-! [lean-c] Stage 4 draft for lean-18a4a177c455: partner diffs
D_A, D_D, D_M from paper notes n-e0caf66a60 / n-e59015c04f, abstract
reals.  Beta identification (these diffs equal partner minus CDEA)
is a caller hypothesis / later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDDiffs

noncomputable def DA (X Y V W c : ℝ) : ℝ :=
  (1 - X) * (W * (2 * c - Y * (c + 2)) - V * (c + 2) + 4)

noncomputable def DD (X Y V U c : ℝ) : ℝ :=
  (1 - Y) * ((c + 2) - 4 * X + V * X * ((c + 2) - 2 * c * U))

noncomputable def DM (X V W P c : ℝ) : ℝ :=
  (1 - X) * (2 * c * W + 4) - (c + 2) * V * (P - X)

/-- Weighted identity: `X*D_A/(1-X) + D_D/(1-Y) = (c+2)(1-XUVY)`
when `W = V*U`. -/
theorem weighted_identity {X Y V U W c : ℝ} (hW : W = V * U)
    (hX : X ≠ 1) (hY : Y ≠ 1) :
    X * DA X Y V W c / (1 - X) + DD X Y V U c / (1 - Y)
      = (c + 2) * (1 - X * U * V * Y) := by
  have hX' : (1 - X) ≠ 0 := sub_ne_zero.mpr (fun h => hX h.symm)
  have hY' : (1 - Y) ≠ 0 := sub_ne_zero.mpr (fun h => hY h.symm)
  unfold DA DD
  rw [hW, div_add_div _ _ hX' hY', div_eq_iff (mul_ne_zero hX' hY')]
  ring

/-- If `X*U*V*Y ≤ 1`, `c + 2 ≥ 0`, `0 < X < 1`, `0 < Y < 1`, then
at least one of D_A, D_D is nonnegative. -/
theorem max_DA_DD_nonneg {X Y V U W c : ℝ} (hW : W = V * U)
    (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hc : 0 ≤ c + 2) (hprod : X * U * V * Y ≤ 1) :
    0 ≤ DA X Y V W c ∨ 0 ≤ DD X Y V U c := by
  by_contra h
  push_neg at h
  have hid := weighted_identity (c := c) hW (ne_of_lt hX1) (ne_of_lt hY1)
  have h1 : X * DA X Y V W c / (1 - X) < 0 := by
    apply div_neg_of_neg_of_pos _ (by linarith)
    exact mul_neg_of_pos_of_neg hX0 h.1
  have h2 : DD X Y V U c / (1 - Y) < 0 :=
    div_neg_of_neg_of_pos h.2 (by linarith)
  have h3 : (0:ℝ) ≤ (c + 2) * (1 - X * U * V * Y) := by
    apply mul_nonneg hc
    linarith
  linarith [hid, h1, h2, h3]

/-- D_A is affine in c with the stated slope. -/
theorem DA_affine {X Y V W c c0 : ℝ} :
    DA X Y V W c = DA X Y V W c0
      + (c - c0) * ((1 - X) * (W * (2 - Y) - V)) := by
  unfold DA; ring

/-- D_D is affine in c with the stated slope. -/
theorem DD_affine {X Y V U c c0 : ℝ} :
    DD X Y V U c = DD X Y V U c0
      + (c - c0) * ((1 - Y) * (1 + V * X * (1 - 2 * U))) := by
  unfold DD; ring

/-- D_M is affine in c with the stated slope. -/
theorem DM_affine {X V W P c c0 : ℝ} :
    DM X V W P c = DM X V W P c0
      + (c - c0) * ((1 - X) * (2 * W) - V * (P - X)) := by
  unfold DM; ring

/-- a = 0 case: X = 1 gives D_A = 0. -/
theorem DA_X_eq_one {Y V W c : ℝ} : DA 1 Y V W c = 0 := by
  unfold DA; ring

/-- D_A root factorization, given `z = W * Y`:
`D_A = (1-X) * ((2W-z-V) * c - (2z+2V-4))`. -/
theorem DA_root_factor {X Y V W z c : ℝ} (hz : z = W * Y) :
    DA X Y V W c = (1 - X) * ((2 * W - z - V) * c - (2 * z + 2 * V - 4)) := by
  unfold DA; rw [hz]; ring

/-- D_D root factorization:
`D_D = (1-Y) * ((2-4X+2VX) - (2VXU-VX-1) * c)`. -/
theorem DD_root_factor {X Y V U c : ℝ} :
    DD X Y V U c
      = (1 - Y) * ((2 - 4 * X + 2 * V * X) - (2 * V * X * U - V * X - 1) * c) := by
  unfold DD; ring

/-- D_M root factorization:
`D_M = (2W(1-X)-V(P-X)) * c - (2V(P-X)-4(1-X))`. -/
theorem DM_root_factor {X V W P c : ℝ} :
    DM X V W P c
      = (2 * W * (1 - X) - V * (P - X)) * c
        - (2 * V * (P - X) - 4 * (1 - X)) := by
  unfold DM; ring

end CollatzConjecture.ThrDDiffs
