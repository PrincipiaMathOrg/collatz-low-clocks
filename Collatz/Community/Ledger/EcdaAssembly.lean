import Mathlib

/- ECDA assembly, abstract stage (lean-9e47f97d88b8). Self-contained
algebra combining EcdaIdentification / EcdaRemainderBounds /
EcdaFiniteBox stage expressions. Closed forms n-e826857c3b, diffs
E1 = EACD-ECDA, D_E = DEAC-ECDA from n-9fc4bca807/n-48dfd4bad1.
Proves ecda <= max eacd deac in three regimes:
(1) c >= 2/3, Y <= 1/2, X <= 1, U >= 0 (same-s, via E1 >= 0);
(2) c in [0,2/3], X <= 1, U >= 0, UY <= 1/2 (via E1 >= 0);
(3) c in [0,2/3], Y <= 1/4, X <= 1/2, XU <= 1/2, X,Y,V >= 0,
    U >= 1 (d<a, via D_E >= 1/4+3c/8 > 0, including the dropped
    term XY[(c+2)V(U-1)+4] >= 0).
NOT established: closed forms equal beta_k order values, remaining
regimes (a<=d tail, Y=1/2 finite box is EcdaFiniteBox stage),
ECDA elimination for all c, Q(B), persistence. -/

namespace EcdaAssembly

noncomputable def deac (c X Y U V : ℝ) : ℝ :=
  c * (X * Y * U * V) - (c + 2) * X * Y * V + 4 * X * Y
    - (c + 2) * Y + c

noncomputable def eacd (c X Y U V : ℝ) : ℝ :=
  -2 * (X * Y * U * V) + 4 * U * X * Y - (c + 2) * U * Y
    + 2 * c * U - c

noncomputable def ecda (c X Y U V : ℝ) : ℝ :=
  -2 * (X * Y * U * V) + (2 - c) * U * X * Y + 2 * c * U * X
    + (2 - c) * X - 2

theorem ecda_le_max_of_c_ge (c X Y U V : ℝ)
    (hc0 : 2 / 3 ≤ c) (hc1 : c ≤ 2)
    (hX1 : X ≤ 1) (hU : 0 ≤ U) (hY : Y ≤ 1 / 2) :
    ecda c X Y U V ≤ max (eacd c X Y U V) (deac c X Y U V) := by
  have hYA : Y * (c + 2) ≤ (c + 2) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hY
      (by linarith : (0 : ℝ) ≤ c + 2)]
  have hE1 : 0 ≤ eacd c X Y U V - ecda c X Y U V := by
    have hpos : 0 ≤ 2 * c - Y * (c + 2) := by linarith
    have hkey : 0 ≤ (1 - X)
        * (U * (2 * c - Y * (c + 2)) + 2 - c) :=
      mul_nonneg (by linarith)
        (by nlinarith [mul_nonneg hU hpos])
    have hid : eacd c X Y U V - ecda c X Y U V
        = (1 - X) * (2 - c + U * (2 * c - Y * (c + 2))) := by
      simp only [eacd, ecda]; ring
    rw [hid]; nlinarith [hkey]
  exact le_trans (by linarith : ecda c X Y U V ≤ eacd c X Y U V)
    (le_max_left _ _)

theorem ecda_le_max_of_UY_le_half (c X Y U V : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3)
    (hX1 : X ≤ 1) (hU : 0 ≤ U) (hUY : U * Y ≤ 1 / 2) :
    ecda c X Y U V ≤ max (eacd c X Y U V) (deac c X Y U V) := by
  have hE1 : 0 ≤ eacd c X Y U V - ecda c X Y U V := by
    have hkey : 0 ≤ (1 - X)
        * (2 - c + U * (2 * c - Y * (c + 2))) :=
      mul_nonneg (by linarith) (by
        nlinarith [mul_le_mul_of_nonneg_right hUY
            (by linarith : (0 : ℝ) ≤ c + 2),
          mul_nonneg hU hc0])
    have hid : eacd c X Y U V - ecda c X Y U V
        = (1 - X) * (2 - c + U * (2 * c - Y * (c + 2))) := by
      simp only [eacd, ecda]; ring
    rw [hid]; exact hkey
  exact le_trans (by linarith : ecda c X Y U V ≤ eacd c X Y U V)
    (le_max_left _ _)

theorem ecda_le_max_of_d_lt_a (c X Y U V : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3)
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 1 / 4)
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hXU : X * U ≤ 1 / 2) :
    ecda c X Y U V ≤ max (eacd c X Y U V) (deac c X Y U V) := by
  have hDE : 0 ≤ deac c X Y U V - ecda c X Y U V := by
    have hid : deac c X Y U V - ecda c X Y U V
        = (c + 2) * (1 - Y) - X * (2 - c) - 2 * c * X * U
          + X * Y * ((c + 2) * V * (U - 1) - (2 - c) * U + 4) := by
      simp only [deac, ecda]; ring
    rw [hid]
    have hdrop : 0 ≤ X * Y * ((c + 2) * V * (U - 1) + 4) := by
      apply mul_nonneg (mul_nonneg hX0 hY0)
      nlinarith [mul_nonneg (mul_nonneg
        (by linarith : (0 : ℝ) ≤ c + 2) hV)
        (by linarith : (0 : ℝ) ≤ U - 1)]
    have hXU0 : 0 ≤ X * U := mul_nonneg hX0 (by linarith)
    nlinarith [hdrop,
      mul_nonneg (by linarith : (0 : ℝ) ≤ c + 2)
        (by linarith : (0 : ℝ) ≤ 1 / 4 - Y),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - X)
        (by linarith : (0 : ℝ) ≤ 2 - c),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - X * U)
        (by linarith : (0 : ℝ) ≤ 2 * c + (2 - c) / 4),
      mul_nonneg hXU0 (mul_nonneg
        (by linarith : (0 : ℝ) ≤ 1 / 4 - Y)
        (by linarith : (0 : ℝ) ≤ 2 - c)),
      mul_nonneg hX0 hY0]
  exact le_trans (by linarith : ecda c X Y U V ≤ deac c X Y U V)
    (le_max_right _ _)

end EcdaAssembly
