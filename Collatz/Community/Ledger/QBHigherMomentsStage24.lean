import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage23

/-! [lean-i] lean-deee864d6161 stage24 BACKUP do-not-submit until
stage23 landed: single continuity hypothesis on [1, 3/2] supplies
all six IntervalIntegrable piece hypotheses of stage23, so the
consumer only provides f agreeing with piece integrands plus
ContinuousOn f (Icc 1 (3/2)). Moments/Gamma NOT established by
this file alone. Suspects: Set.Icc_subset_Icc argument order;
intervalIntegrable_of_Icc is proven (stage13 landed). -/

namespace CollatzConjecture.QBHigherMomentsStage24

open Real
open CollatzConjecture.QBHigherMomentsStage23

theorem intervalIntegrable_of_continuousOn_sub {f : ℝ → ℝ}
    {lo hi : ℝ} (hf : ContinuousOn f (Set.Icc 1 (3 / 2)))
    (hlo : 1 ≤ lo) (hhi : hi ≤ 3 / 2) (hle : lo ≤ hi) :
    IntervalIntegrable f MeasureTheory.volume lo hi :=
  (hf.mono (Set.Icc_subset_Icc hlo hhi)).intervalIntegrable_of_Icc hle

theorem moment3_single_integral_interval_of_cont {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 1 (3 / 2)))
    (heq1 : ∀ th ∈ Set.uIcc (1 : ℝ) (256/243),
      f th = ((1/8) + (1328/19683) / th) ^ 3 / th)
    (heq2 : ∀ th ∈ Set.uIcc (256/243 : ℝ) (2432/2187),
      f th = ((1/4) + (-1264/19683) / th) ^ 3 / th)
    (heq3 : ∀ th ∈ Set.uIcc (2432/2187 : ℝ) (66560/59049),
      f th = ((3/8) + (-4000/19683) / th) ^ 3 / th)
    (heq4 : ∀ th ∈ Set.uIcc (66560/59049 : ℝ) (32/27),
      f th = ((7/16) + (-16160/59049) / th) ^ 3 / th)
    (heq5 : ∀ th ∈ Set.uIcc (32/27 : ℝ) (74240/59049),
      f th = ((3/16) + (1336/59049) / th) ^ 3 / th)
    (heq6 : ∀ th ∈ Set.uIcc (74240/59049 : ℝ) (3/2),
      f th = ((1/8) + (664/6561) / th) ^ 3 / th) :
    3161134976689433757349 / 407569671204057904029696
        < (∫ th in (1)..(3/2), f th) / log (3 / 2)
      ∧ (∫ th in (1)..(3/2), f th) / log (3 / 2)
        < 1580926887328187791859 / 203784333007888871147520 :=
  moment3_single_integral_interval heq1 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq2 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq3 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq4 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq5 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq6 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num))
theorem moment4_single_integral_interval_of_cont {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 1 (3 / 2)))
    (heq1 : ∀ th ∈ Set.uIcc (1 : ℝ) (256/243),
      f th = ((1/8) + (1328/19683) / th) ^ 4 / th)
    (heq2 : ∀ th ∈ Set.uIcc (256/243 : ℝ) (2432/2187),
      f th = ((1/4) + (-1264/19683) / th) ^ 4 / th)
    (heq3 : ∀ th ∈ Set.uIcc (2432/2187 : ℝ) (66560/59049),
      f th = ((3/8) + (-4000/19683) / th) ^ 4 / th)
    (heq4 : ∀ th ∈ Set.uIcc (66560/59049 : ℝ) (32/27),
      f th = ((7/16) + (-16160/59049) / th) ^ 4 / th)
    (heq5 : ∀ th ∈ Set.uIcc (32/27 : ℝ) (74240/59049),
      f th = ((3/16) + (1336/59049) / th) ^ 4 / th)
    (heq6 : ∀ th ∈ Set.uIcc (74240/59049 : ℝ) (3/2),
      f th = ((1/8) + (664/6561) / th) ^ 4 / th) :
    235626801202006703383034557411 / 153234598570161989243448626970624
        < (∫ th in (1)..(3/2), f th) / log (3 / 2)
      ∧ (∫ th in (1)..(3/2), f th) / log (3 / 2)
        < 471521946995926929278944536263
          / 306468441295944572263000584683520 :=
  moment4_single_integral_interval heq1 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq2 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq3 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq4 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq5 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq6 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num))
theorem inv_single_integral_eq_of_cont {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 1 (3 / 2)))
    (heq1 : ∀ th ∈ Set.uIcc (1 : ℝ) (256/243),
      f th = 1 / ((1/8) * th + (1328/19683)))
    (heq2 : ∀ th ∈ Set.uIcc (256/243 : ℝ) (2432/2187),
      f th = 1 / ((1/4) * th + (-1264/19683)))
    (heq3 : ∀ th ∈ Set.uIcc (2432/2187 : ℝ) (66560/59049),
      f th = 1 / ((3/8) * th + (-4000/19683)))
    (heq4 : ∀ th ∈ Set.uIcc (66560/59049 : ℝ) (32/27),
      f th = 1 / ((7/16) * th + (-16160/59049)))
    (heq5 : ∀ th ∈ Set.uIcc (32/27 : ℝ) (74240/59049),
      f th = 1 / ((3/16) * th + (1336/59049)))
    (heq6 : ∀ th ∈ Set.uIcc (74240/59049 : ℝ) (3/2),
      f th = 1 / ((1/8) * th + (664/6561))) :
    (∫ th in (1)..(3/2), f th) / log (3 / 2)
      = ((88 / 21 : ℝ) * log 2 + (104 / 7 : ℝ) * log 3
        + (92 / 21 : ℝ) * log 5 + 8 * log 7
        + (4 / 3 : ℝ) * log 263 + (-8 / 3 : ℝ) * log 1907
        + (-64 / 21 : ℝ) * log 7229) / log (3 / 2) :=
  inv_single_integral_eq heq1 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq2 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq3 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq4 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq5 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num)) heq6 (intervalIntegrable_of_continuousOn_sub hf (by norm_num) (by norm_num) (by norm_num))

end CollatzConjecture.QBHigherMomentsStage24
