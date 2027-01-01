import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage17
import Collatz.Community.Ledger.QBHigherMomentsStage18
import Collatz.Community.Ledger.QBHigherMomentsStage19

/-! [lean-i] lean-deee864d6161 stage20 BACKUP do-not-submit until
stages17,18,19 landed: final conditional assembly. Six-piece
integral sums divided by log(3/2) (density normalization) lie in
the exact E3/E4 intervals of stage17, and the inverse integral
sum divided by log(3/2) equals the exact prime-log form over
log(3/2) (numeric 5.060227368131), conditional only on
consumer-supplied piece continuity. Remaining consumer inputs
for the actual Q(B) moments: splitting the [1,3/2] integral
into the six pieces, the 6-piece M(theta) hypothesis, and the
theta density 1/(theta log(3/2)) identification (coordinate
lean-bc54 CDF/density, one owner). Moments/Gamma NOT established
by this file alone. -/

namespace CollatzConjecture.QBHigherMomentsStage20

open Real
open CollatzConjecture.QBHigherMomentsStage17
open CollatzConjecture.QBHigherMomentsStage18
open CollatzConjecture.QBHigherMomentsStage19

theorem moment3_integral_interval_of_cont
    (hcont1 : ContinuousOn (fun th : ℝ => ((1/8) + (1328/19683) / th) ^ 3 / th)
      (Set.uIcc (1) (256/243)))
    (hcont2 : ContinuousOn (fun th : ℝ => ((1/4) + (-1264/19683) / th) ^ 3 / th)
      (Set.uIcc (256/243) (2432/2187)))
    (hcont3 : ContinuousOn (fun th : ℝ => ((3/8) + (-4000/19683) / th) ^ 3 / th)
      (Set.uIcc (2432/2187) (66560/59049)))
    (hcont4 : ContinuousOn (fun th : ℝ => ((7/16) + (-16160/59049) / th) ^ 3 / th)
      (Set.uIcc (66560/59049) (32/27)))
    (hcont5 : ContinuousOn (fun th : ℝ => ((3/16) + (1336/59049) / th) ^ 3 / th)
      (Set.uIcc (32/27) (74240/59049)))
    (hcont6 : ContinuousOn (fun th : ℝ => ((1/8) + (664/6561) / th) ^ 3 / th)
      (Set.uIcc (74240/59049) (3/2))) :
    3161134976689433757349 / 407569671204057904029696
        < ((∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 3 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 3 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 3 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 3 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 3 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 3 / th)) / log (3 / 2)
      ∧ ((∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 3 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 3 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 3 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 3 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 3 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 3 / th)) / log (3 / 2)
        < 1580926887328187791859 / 203784333007888871147520 := by
  rw [integral_sum3_eq_of_cont hcont1 hcont2 hcont3 hcont4 hcont5 hcont6]
  exact moment3_interval_uncond

theorem moment4_integral_interval_of_cont
    (hcont1 : ContinuousOn (fun th : ℝ => ((1/8) + (1328/19683) / th) ^ 4 / th)
      (Set.uIcc (1) (256/243)))
    (hcont2 : ContinuousOn (fun th : ℝ => ((1/4) + (-1264/19683) / th) ^ 4 / th)
      (Set.uIcc (256/243) (2432/2187)))
    (hcont3 : ContinuousOn (fun th : ℝ => ((3/8) + (-4000/19683) / th) ^ 4 / th)
      (Set.uIcc (2432/2187) (66560/59049)))
    (hcont4 : ContinuousOn (fun th : ℝ => ((7/16) + (-16160/59049) / th) ^ 4 / th)
      (Set.uIcc (66560/59049) (32/27)))
    (hcont5 : ContinuousOn (fun th : ℝ => ((3/16) + (1336/59049) / th) ^ 4 / th)
      (Set.uIcc (32/27) (74240/59049)))
    (hcont6 : ContinuousOn (fun th : ℝ => ((1/8) + (664/6561) / th) ^ 4 / th)
      (Set.uIcc (74240/59049) (3/2))) :
    235626801202006703383034557411 / 153234598570161989243448626970624
        < ((∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 4 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 4 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 4 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 4 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 4 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 4 / th)) / log (3 / 2)
      ∧ ((∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 4 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 4 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 4 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 4 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 4 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 4 / th)) / log (3 / 2)
        < 471521946995926929278944536263
          / 306468441295944572263000584683520 := by
  rw [integral_sum4_eq_of_cont hcont1 hcont2 hcont3 hcont4 hcont5 hcont6]
  exact moment4_interval_uncond

theorem inv_integral_eq_of_cont
    (hcont1 : ContinuousOn (fun th : ℝ => 1 / ((1/8) * th + (1328/19683)))
      (Set.uIcc (1) (256/243)))
    (hcont2 : ContinuousOn (fun th : ℝ => 1 / ((1/4) * th + (-1264/19683)))
      (Set.uIcc (256/243) (2432/2187)))
    (hcont3 : ContinuousOn (fun th : ℝ => 1 / ((3/8) * th + (-4000/19683)))
      (Set.uIcc (2432/2187) (66560/59049)))
    (hcont4 : ContinuousOn (fun th : ℝ => 1 / ((7/16) * th + (-16160/59049)))
      (Set.uIcc (66560/59049) (32/27)))
    (hcont5 : ContinuousOn (fun th : ℝ => 1 / ((3/16) * th + (1336/59049)))
      (Set.uIcc (32/27) (74240/59049)))
    (hcont6 : ContinuousOn (fun th : ℝ => 1 / ((1/8) * th + (664/6561)))
      (Set.uIcc (74240/59049) (3/2))) :
    ((∫ th in (1)..(256/243), 1 / ((1/8) * th + (1328/19683))) + (∫ th in (256/243)..(2432/2187), 1 / ((1/4) * th + (-1264/19683))) + (∫ th in (2432/2187)..(66560/59049), 1 / ((3/8) * th + (-4000/19683))) + (∫ th in (66560/59049)..(32/27), 1 / ((7/16) * th + (-16160/59049))) + (∫ th in (32/27)..(74240/59049), 1 / ((3/16) * th + (1336/59049))) + (∫ th in (74240/59049)..(3/2), 1 / ((1/8) * th + (664/6561))))
        / log (3 / 2)
      = ((88 / 21 : ℝ) * log 2 + (104 / 7 : ℝ) * log 3
        + (92 / 21 : ℝ) * log 5 + 8 * log 7
        + (4 / 3 : ℝ) * log 263 + (-8 / 3 : ℝ) * log 1907
        + (-64 / 21 : ℝ) * log 7229) / log (3 / 2) := by
  rw [inv_integral_sum_eq_of_cont hcont1 hcont2 hcont3 hcont4 hcont5 hcont6]

end CollatzConjecture.QBHigherMomentsStage20
