import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1
import Collatz.Community.Ledger.QBHigherMomentsStage13
import Collatz.Community.Ledger.QBHigherMomentsStage14

/-! [lean-i] lean-deee864d6161 stage18 BACKUP do-not-submit until
stages13,14 landed: six-piece integral sums equal the exact
unnorm log-prime expressions, conditional only on consumer-
supplied continuity of each piece integrand on its interval
(nonvanishing of theta is discharged from theta >= 1).
Splitting the [1,3/2] moment integral into these six pieces and
the density factor 1/log(3/2) remain the final consumer
assembly; Q(B) moments NOT established by this file alone.
Suspect: piece_integral3/4 implicit A B c1 c2 unification from
hcont types, Set.uIcc_of_le form. -/

namespace CollatzConjecture.QBHigherMomentsStage18

open Real
open CollatzConjecture.QBHigherMomentsStage1
open CollatzConjecture.QBHigherMomentsStage13
open CollatzConjecture.QBHigherMomentsStage14

theorem integral_sum3_eq_of_cont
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
    (∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 3 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 3 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 3 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 3 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 3 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 3 / th)
    = (ratPart3 : ℝ)
      + ((-1039 / 4096 : ℝ) * log 2 + (371 / 1024 : ℝ) * log 3
        + (-27 / 1024 : ℝ) * log 5 + (-127 / 4096 : ℝ) * log 13
        + (-19 / 512 : ℝ) * log 19 + (19 / 4096 : ℝ) * log 29) :=
  piece_sum3_eq
    (piece_integral3 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont1) (piece_integral3 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont2) (piece_integral3 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont3) (piece_integral3 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont4) (piece_integral3 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont5) (piece_integral3 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont6)

theorem integral_sum4_eq_of_cont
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
    (∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 4 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 4 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 4 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 4 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 4 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 4 / th)
    = (ratPart4 : ℝ)
      + ((-8081 / 65536 : ℝ) * log 2 + (373 / 2048 : ℝ) * log 3
        + (-65 / 4096 : ℝ) * log 5 + (-1105 / 65536 : ℝ) * log 13
        + (-65 / 4096 : ℝ) * log 19 + (65 / 65536 : ℝ) * log 29) :=
  piece_sum4_eq
    (piece_integral4 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont1) (piece_integral4 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont2) (piece_integral4 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont3) (piece_integral4 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont4) (piece_integral4 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont5) (piece_integral4 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1]) ) hcont6)

end CollatzConjecture.QBHigherMomentsStage18
