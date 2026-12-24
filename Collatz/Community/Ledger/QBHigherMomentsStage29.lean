import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage17
import Collatz.Community.Ledger.QBHigherMomentsStage22
import Collatz.Community.Ledger.QBHigherMomentsStage28

/-! [lean-i] lean-deee864d6161 stage29 BACKUP do-not-submit until
stages17,22,28 landed: final-assembly corollaries for the
part_done / persistence consumer. Positivity and interval-width
bounds for the unconditional normalized E3/E4 expressions
(stage17), packaged with the stage22 integral-sum intervals and
exact inverse form. Widths exact-verified: E3 width
1.7827530144390722e-06 < 9/5000000, E4 width
8.793950940219627e-07 < 9/10000000. Numeric kurtosis is NOT
proved (stage28 sensitivity: needs E1..E4 ~1e-12); Q(B)
moments/Gamma are NOT established by this file alone: the
6-piece M hypothesis and theta density identification remain
consumer inputs. -/

namespace CollatzConjecture.QBHigherMomentsStage29

open CollatzConjecture.QBHigherMomentsStage17
open CollatzConjecture.QBHigherMomentsStage22

theorem pos_of_interval {x lo hi : ℝ} (hlo : 0 < lo)
    (h : lo < x ∧ x < hi) : 0 < x :=
  hlo.trans h.1

theorem width_lt_of_interval {x lo hi w : ℝ}
    (h : lo < x ∧ x < hi) (hw : hi - lo < w) :
    x - lo < w ∧ hi - x < w :=
  ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

def moment3_pos_uncond :=
  pos_of_interval (by norm_num) moment3_interval_uncond

def moment4_pos_uncond :=
  pos_of_interval (by norm_num) moment4_interval_uncond

def moment3_width_uncond :=
  @width_lt_of_interval _ _ _ (9 / 5000000 : ℝ) moment3_interval_uncond (by norm_num)

def moment4_width_uncond :=
  @width_lt_of_interval _ _ _ (9 / 10000000 : ℝ) moment4_interval_uncond (by norm_num)

def final_summary :=
  And.intro moment3_integral_interval
    (And.intro moment4_integral_interval
      (And.intro inv_integral_eq
        (And.intro moment3_pos_uncond moment4_pos_uncond)))

end CollatzConjecture.QBHigherMomentsStage29
