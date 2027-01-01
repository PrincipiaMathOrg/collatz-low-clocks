import Mathlib

/-! [lean-c] Stage 1 for lean-18a4a177c455: exact root factorizations from
paper note n-e59015c04f, abstract reals with W = V*U and explicit
denominator-nonzero hypotheses.  Symbolic mirror (sympy): all three
identities exact given W=V*U.  thr_D extremality itself NOT here. -/

namespace CollatzConjecture.ThrDFactorizations

theorem cA_sub_L {z V X U : ℝ}
    (h1 : 2 * (V * U) - z - V ≠ 0) (h2 : 2 * X * (V * U) - V * X - 1 ≠ 0) :
    (2 * z + 2 * V - 4) / (2 * (V * U) - z - V)
      - (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1)
    = 4 * (V * U - 1) * (X * z - 1)
      / ((2 * (V * U) - z - V) * (2 * X * (V * U) - V * X - 1)) := by
  have hL : 2 * V * X * U - V * X - 1 ≠ 0 := by
    have e : 2 * V * X * U = 2 * X * (V * U) := by ring
    rw [e]; exact h2
  have e : 2 * X * (V * U) = 2 * V * X * U := by ring
  rw [e, div_sub_div _ _ h1 hL]
  congr 1 <;> ring

theorem cM_sub_L {V X P U : ℝ}
    (h1 : 2 * (V * U) * (1 - X) - V * (P - X) ≠ 0)
    (h2 : 2 * V * X * U - V * X - 1 ≠ 0) :
    (2 * V * (P - X) - 4 * (1 - X)) / (2 * (V * U) * (1 - X) - V * (P - X))
      - (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1)
    = 4 * (V * U - 1) * (V * X * (P - 1) - (1 - X))
      / ((2 * (V * U) * (1 - X) - V * (P - X)) * (2 * V * X * U - V * X - 1)) := by
  rw [div_sub_div _ _ h1 h2]
  congr 1 <;> ring

theorem cA_sub_cM {z V X P U : ℝ}
    (h1 : 2 * (V * U) - z - V ≠ 0)
    (h2 : 2 * (V * U) * (1 - X) - V * (P - X) ≠ 0) :
    (2 * z + 2 * V - 4) / (2 * (V * U) - z - V)
      - (2 * V * (P - X) - 4 * (1 - X)) / (2 * (V * U) * (1 - X) - V * (P - X))
    = -4 * (V * U - 1) * (V * (P - 1) - z * (1 - X))
      / ((2 * (V * U) - z - V) * (2 * (V * U) * (1 - X) - V * (P - X))) := by
  rw [div_sub_div _ _ h1 h2]
  congr 1 <;> ring

/-- Sign corollary: with positive denominators and `V*U > 1`, the
`cA - L` difference has the sign of `X*z - 1`. -/
theorem cA_sub_L_pos {z V X U : ℝ}
    (h1 : 0 < 2 * (V * U) - z - V) (h2 : 0 < 2 * X * (V * U) - V * X - 1)
    (hVU : 1 < V * U) (hXz : 1 < X * z) :
    (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1)
      < (2 * z + 2 * V - 4) / (2 * (V * U) - z - V) := by
  have h := cA_sub_L (z := z) (V := V) (X := X) (U := U)
    (ne_of_gt h1) (ne_of_gt h2)
  have hpos : 0 < 4 * (V * U - 1) * (X * z - 1)
      / ((2 * (V * U) - z - V) * (2 * X * (V * U) - V * X - 1)) := by
    apply div_pos _ (mul_pos h1 h2)
    have e1 : (0:ℝ) < V * U - 1 := by linarith
    have e2 : (0:ℝ) < X * z - 1 := by linarith
    positivity
  linarith [h, hpos]

theorem cA_sub_L_neg {z V X U : ℝ}
    (h1 : 0 < 2 * (V * U) - z - V) (h2 : 0 < 2 * X * (V * U) - V * X - 1)
    (hVU : 1 < V * U) (hXz : X * z < 1) :
    (2 * z + 2 * V - 4) / (2 * (V * U) - z - V)
      < (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1) := by
  have h := cA_sub_L (z := z) (V := V) (X := X) (U := U)
    (ne_of_gt h1) (ne_of_gt h2)
  have hneg : 4 * (V * U - 1) * (X * z - 1)
      / ((2 * (V * U) - z - V) * (2 * X * (V * U) - V * X - 1)) < 0 := by
    apply div_neg_of_neg_of_pos _ (mul_pos h1 h2)
    have e1 : (0:ℝ) < V * U - 1 := by linarith
    have e2 : X * z - 1 < (0:ℝ) := by linarith
    have : 4 * (V * U - 1) * (X * z - 1)
        = (4 * (V * U - 1)) * (X * z - 1) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg (by positivity) e2
  linarith [h, hneg]

/-- Sign corollary for `cM - L`: sign of `V*X*(P-1) - (1-X)`. -/
theorem cM_sub_L_pos {V X P U : ℝ}
    (h1 : 0 < 2 * (V * U) * (1 - X) - V * (P - X))
    (h2 : 0 < 2 * X * (V * U) - V * X - 1)
    (hVU : 1 < V * U) (hroot : 1 - X < V * X * (P - 1)) :
    (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1)
      < (2 * V * (P - X) - 4 * (1 - X))
        / (2 * (V * U) * (1 - X) - V * (P - X)) := by
  have h2' : 0 < 2 * V * X * U - V * X - 1 := by
    have e : 2 * V * X * U = 2 * X * (V * U) := by ring
    rw [e]; exact h2
  have h := cM_sub_L (V := V) (X := X) (P := P) (U := U)
    (ne_of_gt h1) (ne_of_gt h2')
  have hpos : 0 < 4 * (V * U - 1) * (V * X * (P - 1) - (1 - X))
      / ((2 * (V * U) * (1 - X) - V * (P - X))
        * (2 * V * X * U - V * X - 1)) := by
    apply div_pos _ (mul_pos h1 h2')
    have e1 : (0:ℝ) < V * U - 1 := by linarith
    have e2 : (0:ℝ) < V * X * (P - 1) - (1 - X) := by linarith
    positivity
  linarith [h, hpos]

theorem cM_sub_L_neg {V X P U : ℝ}
    (h1 : 0 < 2 * (V * U) * (1 - X) - V * (P - X))
    (h2 : 0 < 2 * X * (V * U) - V * X - 1)
    (hVU : 1 < V * U) (hroot : V * X * (P - 1) < 1 - X) :
    (2 * V * (P - X) - 4 * (1 - X))
        / (2 * (V * U) * (1 - X) - V * (P - X))
      < (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1) := by
  have h2' : 0 < 2 * V * X * U - V * X - 1 := by
    have e : 2 * V * X * U = 2 * X * (V * U) := by ring
    rw [e]; exact h2
  have h := cM_sub_L (V := V) (X := X) (P := P) (U := U)
    (ne_of_gt h1) (ne_of_gt h2')
  have hneg : 4 * (V * U - 1) * (V * X * (P - 1) - (1 - X))
      / ((2 * (V * U) * (1 - X) - V * (P - X))
        * (2 * V * X * U - V * X - 1)) < 0 := by
    apply div_neg_of_neg_of_pos _ (mul_pos h1 h2')
    have e1 : (0:ℝ) < V * U - 1 := by linarith
    have e2 : V * X * (P - 1) - (1 - X) < (0:ℝ) := by linarith
    have hrw : 4 * (V * U - 1) * (V * X * (P - 1) - (1 - X))
        = (4 * (V * U - 1)) * (V * X * (P - 1) - (1 - X)) := by ring
    rw [hrw]
    exact mul_neg_of_pos_of_neg (by positivity) e2
  linarith [h, hneg]

end CollatzConjecture.ThrDFactorizations
