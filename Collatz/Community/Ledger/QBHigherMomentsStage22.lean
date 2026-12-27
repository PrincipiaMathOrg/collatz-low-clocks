import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage20
import Collatz.Community.Ledger.QBHigherMomentsStage21

/-! [lean-i] lean-deee864d6161 stage22 BACKUP do-not-submit until
stages20,21 landed: UNCONDITIONAL six-piece integral-sum
moment intervals / exact inverse form, divided by log(3/2).
E3 sum/log(3/2) in (0.00775606037453839, 0.007757843127552829),
E4 in (0.0015376866804275898, 0.0015385660755216119),
inverse sum/log(3/2) = prime-log form/log(3/2)
(numeric 5.060227368131). Remaining consumer inputs for the
actual Q(B) moments: splitting [1,3/2] integral into six
pieces, 6-piece M(theta) hypothesis, theta density
identification. Moments/Gamma NOT established by this file
alone. -/

namespace CollatzConjecture.QBHigherMomentsStage22

open Real
open CollatzConjecture.QBHigherMomentsStage20
open CollatzConjecture.QBHigherMomentsStage21

theorem moment3_integral_interval :
    3161134976689433757349 / 407569671204057904029696
        < ((∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 3 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 3 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 3 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 3 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 3 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 3 / th)) / log (3 / 2)
      ∧ ((∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 3 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 3 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 3 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 3 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 3 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 3 / th)) / log (3 / 2)
        < 1580926887328187791859 / 203784333007888871147520 :=
  moment3_integral_interval_of_cont (cont_piece_pow (by norm_num) (by norm_num) 3) (cont_piece_pow (by norm_num) (by norm_num) 3) (cont_piece_pow (by norm_num) (by norm_num) 3) (cont_piece_pow (by norm_num) (by norm_num) 3) (cont_piece_pow (by norm_num) (by norm_num) 3) (cont_piece_pow (by norm_num) (by norm_num) 3)

theorem moment4_integral_interval :
    235626801202006703383034557411 / 153234598570161989243448626970624
        < ((∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 4 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 4 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 4 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 4 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 4 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 4 / th)) / log (3 / 2)
      ∧ ((∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 4 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 4 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 4 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 4 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 4 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 4 / th)) / log (3 / 2)
        < 471521946995926929278944536263
          / 306468441295944572263000584683520 :=
  moment4_integral_interval_of_cont (cont_piece_pow (by norm_num) (by norm_num) 4) (cont_piece_pow (by norm_num) (by norm_num) 4) (cont_piece_pow (by norm_num) (by norm_num) 4) (cont_piece_pow (by norm_num) (by norm_num) 4) (cont_piece_pow (by norm_num) (by norm_num) 4) (cont_piece_pow (by norm_num) (by norm_num) 4)

theorem inv_integral_eq :
    ((∫ th in (1)..(256/243), 1 / ((1/8) * th + (1328/19683))) + (∫ th in (256/243)..(2432/2187), 1 / ((1/4) * th + (-1264/19683))) + (∫ th in (2432/2187)..(66560/59049), 1 / ((3/8) * th + (-4000/19683))) + (∫ th in (66560/59049)..(32/27), 1 / ((7/16) * th + (-16160/59049))) + (∫ th in (32/27)..(74240/59049), 1 / ((3/16) * th + (1336/59049))) + (∫ th in (74240/59049)..(3/2), 1 / ((1/8) * th + (664/6561))))
        / log (3 / 2)
      = ((88 / 21 : ℝ) * log 2 + (104 / 7 : ℝ) * log 3
        + (92 / 21 : ℝ) * log 5 + 8 * log 7
        + (4 / 3 : ℝ) * log 263 + (-8 / 3 : ℝ) * log 1907
        + (-64 / 21 : ℝ) * log 7229) / log (3 / 2) :=
  inv_integral_eq_of_cont (cont_piece_inv (fun th hth => by
        rw [Set.uIcc_of_le (by norm_num)] at hth
        linarith [hth.1, hth.2])) (cont_piece_inv (fun th hth => by
        rw [Set.uIcc_of_le (by norm_num)] at hth
        linarith [hth.1, hth.2])) (cont_piece_inv (fun th hth => by
        rw [Set.uIcc_of_le (by norm_num)] at hth
        linarith [hth.1, hth.2])) (cont_piece_inv (fun th hth => by
        rw [Set.uIcc_of_le (by norm_num)] at hth
        linarith [hth.1, hth.2])) (cont_piece_inv (fun th hth => by
        rw [Set.uIcc_of_le (by norm_num)] at hth
        linarith [hth.1, hth.2])) (cont_piece_inv (fun th hth => by
        rw [Set.uIcc_of_le (by norm_num)] at hth
        linarith [hth.1, hth.2]))

end CollatzConjecture.QBHigherMomentsStage22
