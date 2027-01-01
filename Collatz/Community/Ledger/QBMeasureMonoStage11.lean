import Collatz.Community.Ledger.QBMeasurePiecesStage10

/- [lean-e] Q(B) stage 11 (draft, do-not-submit until stage 10
lands): monotonicity sign of an A + B/theta piece on positive theta
by the sign of B, for the M = qbM identification consumer
(identification an explicit hypothesis, NOT established here).
Window enumeration and Collatz dynamics are NOT established.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem strictAntiOn_affine_inv_of_pos {A B : ℝ} (hB : 0 < B) :
    StrictAntiOn (fun θ : ℝ => A + B / θ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have h : B / y < B / x := div_lt_div_of_pos_left hB hx hxy
  linarith

theorem strictMonoOn_affine_inv_of_neg {A B : ℝ} (hB : B < 0) :
    StrictMonoOn (fun θ : ℝ => A + B / θ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have h : B / x < B / y := by
    have h' : (-B) / y < (-B) / x :=
      div_lt_div_of_pos_left (by linarith) hx hxy
    rw [neg_div, neg_div] at h'
    linarith
  linarith

end CollatzConjecture.QBMeasure
