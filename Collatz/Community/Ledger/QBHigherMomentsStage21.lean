import Mathlib

/-! [lean-i] lean-deee864d6161 stage21 BACKUP do-not-submit:
continuity discharge for Q(B) piece integrands on intervals
with lo >= 1 (theta nonvanishing) and for inverse pieces given
A*th+B > 0. Supplies the hcont hypotheses of stages18/19/20
with no consumer input. Q(B) moments NOT established by this
file alone. Suspect: ContinuousOn.pow/div exact forms and
fun-form vs Pi.div defeq. -/

namespace CollatzConjecture.QBHigherMomentsStage21

theorem cont_piece_pow {A B lo hi : ℝ} (hlo : 1 ≤ lo)
    (hhi : lo ≤ hi) (k : ℕ) :
    ContinuousOn (fun th => (A + B / th) ^ k / th)
      (Set.uIcc lo hi) := by
  have hne : ∀ th ∈ Set.uIcc lo hi, th ≠ 0 := by
    intro th hth
    rw [Set.uIcc_of_le hhi] at hth
    exact ne_of_gt (by linarith [hth.1])
  exact ((continuousOn_const.add
    (continuousOn_const.div continuousOn_id hne)).pow k).div
    continuousOn_id hne

theorem cont_piece_inv {A B lo hi : ℝ}
    (hpos : ∀ th ∈ Set.uIcc lo hi, 0 < A * th + B) :
    ContinuousOn (fun th => 1 / (A * th + B))
      (Set.uIcc lo hi) :=
  continuousOn_const.div
    ((continuousOn_const.mul continuousOn_id).add
      continuousOn_const)
    (fun th hth => ne_of_gt (hpos th hth))

end CollatzConjecture.QBHigherMomentsStage21
