import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage6
import Collatz.Community.Ledger.QBHigherMomentsStage13
import Collatz.Community.Ledger.QBHigherMomentsStage15

/-! [lean-i] lean-deee864d6161 stage19 BACKUP do-not-submit until
stages6,13,15 landed: six-piece inverse integral sum equals the
exact prime-log form (88/21 log2 + 104/7 log3 + 92/21 log5
+ 8 log7 + 4/3 log263 - 8/3 log1907 - 64/21 log7229),
conditional only on consumer-supplied continuity of each
1/(A th+B) piece (positivity A th+B>0 discharged by linarith
from interval bounds; exact endpoint values positive).
Density factor 1/log(3/2) and piece splitting of [1,3/2] remain
final consumer assembly; E[1/M] NOT established by this file
alone. Suspect: piece_integral_inv implicit unification,
linarith endpoint positivity. -/

namespace CollatzConjecture.QBHigherMomentsStage19

open Real
open CollatzConjecture.QBHigherMomentsStage6
open CollatzConjecture.QBHigherMomentsStage13
open CollatzConjecture.QBHigherMomentsStage15

theorem inv_integral_sum_eq_of_cont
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
    (∫ th in (1)..(256/243), 1 / ((1/8) * th + (1328/19683))) + (∫ th in (256/243)..(2432/2187), 1 / ((1/4) * th + (-1264/19683))) + (∫ th in (2432/2187)..(66560/59049), 1 / ((3/8) * th + (-4000/19683))) + (∫ th in (66560/59049)..(32/27), 1 / ((7/16) * th + (-16160/59049))) + (∫ th in (32/27)..(74240/59049), 1 / ((3/16) * th + (1336/59049))) + (∫ th in (74240/59049)..(3/2), 1 / ((1/8) * th + (664/6561)))
    = (88 / 21 : ℝ) * log 2 + (104 / 7 : ℝ) * log 3
      + (92 / 21 : ℝ) * log 5 + 8 * log 7
      + (4 / 3 : ℝ) * log 263 + (-8 / 3 : ℝ) * log 1907
      + (-64 / 21 : ℝ) * log 7229 := by
  have h1 := piece_integral_inv (A := (1/8 : ℝ)) (B := (1328/19683 : ℝ))
    (c1 := (1 : ℝ)) (c2 := (256/243 : ℝ)) (by norm_num) (by norm_num)
    (fun th hth => by
      rw [Set.uIcc_of_le (by norm_num)] at hth
      linarith [hth.1, hth.2]) hcont1
  have h2 := piece_integral_inv (A := (1/4 : ℝ)) (B := (-1264/19683 : ℝ))
    (c1 := (256/243 : ℝ)) (c2 := (2432/2187 : ℝ)) (by norm_num) (by norm_num)
    (fun th hth => by
      rw [Set.uIcc_of_le (by norm_num)] at hth
      linarith [hth.1, hth.2]) hcont2
  have h3 := piece_integral_inv (A := (3/8 : ℝ)) (B := (-4000/19683 : ℝ))
    (c1 := (2432/2187 : ℝ)) (c2 := (66560/59049 : ℝ)) (by norm_num) (by norm_num)
    (fun th hth => by
      rw [Set.uIcc_of_le (by norm_num)] at hth
      linarith [hth.1, hth.2]) hcont3
  have h4 := piece_integral_inv (A := (7/16 : ℝ)) (B := (-16160/59049 : ℝ))
    (c1 := (66560/59049 : ℝ)) (c2 := (32/27 : ℝ)) (by norm_num) (by norm_num)
    (fun th hth => by
      rw [Set.uIcc_of_le (by norm_num)] at hth
      linarith [hth.1, hth.2]) hcont4
  have h5 := piece_integral_inv (A := (3/16 : ℝ)) (B := (1336/59049 : ℝ))
    (c1 := (32/27 : ℝ)) (c2 := (74240/59049 : ℝ)) (by norm_num) (by norm_num)
    (fun th hth => by
      rw [Set.uIcc_of_le (by norm_num)] at hth
      linarith [hth.1, hth.2]) hcont5
  have h6 := piece_integral_inv (A := (1/8 : ℝ)) (B := (664/6561 : ℝ))
    (c1 := (74240/59049 : ℝ)) (c2 := (3/2 : ℝ)) (by norm_num) (by norm_num)
    (fun th hth => by
      rw [Set.uIcc_of_le (by norm_num)] at hth
      linarith [hth.1, hth.2]) hcont6
  rw [h1, h2, h3, h4, h5, h6, inv_unnorm_eq, inv_unnorm_prime_eq]

end CollatzConjecture.QBHigherMomentsStage19
