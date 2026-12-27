import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage22

/-! [lean-i] lean-deee864d6161 stage23 BACKUP do-not-submit until
stage22 landed: six-piece integral sum = single integral over
[1, 3/2] for any f agreeing with the piece integrands on each
subinterval and interval-integrable on each piece, combined with
stage22 to give single-integral E3/E4 intervals and inverse exact
form. Remaining consumer inputs: f = M^k/th (resp. 1/M) from the
6-piece M(theta) hypothesis and theta density identification.
Moments/Gamma NOT established by this file alone.
Suspects: intervalIntegral.integral_congr /
integral_add_adjacent_intervals exact names and argument order,
sum association matching stage22 (left-associated +). -/

namespace CollatzConjecture.QBHigherMomentsStage23

open Real
open CollatzConjecture.QBHigherMomentsStage22

theorem six_piece_integral_eq {f g1 g2 g3 g4 g5 g6 : ℝ → ℝ}
    (heq1 : ∀ th ∈ Set.uIcc (1 : ℝ) (256 / 243), f th = g1 th)
    (heq2 : ∀ th ∈ Set.uIcc (256 / 243 : ℝ) (2432 / 2187), f th = g2 th)
    (heq3 : ∀ th ∈ Set.uIcc (2432 / 2187 : ℝ) (66560 / 59049), f th = g3 th)
    (heq4 : ∀ th ∈ Set.uIcc (66560 / 59049 : ℝ) (32 / 27), f th = g4 th)
    (heq5 : ∀ th ∈ Set.uIcc (32 / 27 : ℝ) (74240 / 59049), f th = g5 th)
    (heq6 : ∀ th ∈ Set.uIcc (74240 / 59049 : ℝ) (3 / 2), f th = g6 th)
    (hint1 : IntervalIntegrable f MeasureTheory.volume 1 (256 / 243))
    (hint2 : IntervalIntegrable f MeasureTheory.volume (256 / 243) (2432 / 2187))
    (hint3 : IntervalIntegrable f MeasureTheory.volume (2432 / 2187) (66560 / 59049))
    (hint4 : IntervalIntegrable f MeasureTheory.volume (66560 / 59049) (32 / 27))
    (hint5 : IntervalIntegrable f MeasureTheory.volume (32 / 27) (74240 / 59049))
    (hint6 : IntervalIntegrable f MeasureTheory.volume (74240 / 59049) (3 / 2)) :
    (∫ th in (1)..(256/243), g1 th) + (∫ th in (256/243)..(2432/2187), g2 th)
      + (∫ th in (2432/2187)..(66560/59049), g3 th)
      + (∫ th in (66560/59049)..(32/27), g4 th)
      + (∫ th in (32/27)..(74240/59049), g5 th)
      + (∫ th in (74240/59049)..(3/2), g6 th)
    = ∫ th in (1)..(3/2), f th := by
  have adj : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
      IntervalIntegrable f MeasureTheory.volume a b →
      IntervalIntegrable f MeasureTheory.volume b c →
      IntervalIntegrable f MeasureTheory.volume a c := by
    intro a b c hab hbc h1 h2
    constructor
    · have h := h1.1.union h2.1
      rwa [Set.Ioc_union_Ioc_eq_Ioc hab hbc] at h
    · apply h1.2.mono_set
      intro x hx
      simp only [Set.mem_Ioc] at hx ⊢
      constructor <;> linarith
  have h12 := adj (by norm_num) (by norm_num) hint1 hint2
  have h13 := adj (by norm_num) (by norm_num) h12 hint3
  have h14 := adj (by norm_num) (by norm_num) h13 hint4
  have h15 := adj (by norm_num) (by norm_num) h14 hint5
  rw [← intervalIntegral.integral_congr heq1,
    ← intervalIntegral.integral_congr heq2,
    ← intervalIntegral.integral_congr heq3,
    ← intervalIntegral.integral_congr heq4,
    ← intervalIntegral.integral_congr heq5,
    ← intervalIntegral.integral_congr heq6,
    intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_add_adjacent_intervals
      h12 hint3,
    intervalIntegral.integral_add_adjacent_intervals
      h13 hint4,
    intervalIntegral.integral_add_adjacent_intervals
      h14 hint5,
    intervalIntegral.integral_add_adjacent_intervals
      h15 hint6]

theorem moment3_single_integral_interval {f : ℝ → ℝ}
    (heq1 : ∀ th ∈ Set.uIcc (1 : ℝ) (256/243),
      f th = ((1/8) + (1328/19683) / th) ^ 3 / th)
    (hint1 : IntervalIntegrable f MeasureTheory.volume (1 : ℝ) (256/243))
    (heq2 : ∀ th ∈ Set.uIcc (256/243 : ℝ) (2432/2187),
      f th = ((1/4) + (-1264/19683) / th) ^ 3 / th)
    (hint2 : IntervalIntegrable f MeasureTheory.volume (256/243 : ℝ) (2432/2187))
    (heq3 : ∀ th ∈ Set.uIcc (2432/2187 : ℝ) (66560/59049),
      f th = ((3/8) + (-4000/19683) / th) ^ 3 / th)
    (hint3 : IntervalIntegrable f MeasureTheory.volume (2432/2187 : ℝ) (66560/59049))
    (heq4 : ∀ th ∈ Set.uIcc (66560/59049 : ℝ) (32/27),
      f th = ((7/16) + (-16160/59049) / th) ^ 3 / th)
    (hint4 : IntervalIntegrable f MeasureTheory.volume (66560/59049 : ℝ) (32/27))
    (heq5 : ∀ th ∈ Set.uIcc (32/27 : ℝ) (74240/59049),
      f th = ((3/16) + (1336/59049) / th) ^ 3 / th)
    (hint5 : IntervalIntegrable f MeasureTheory.volume (32/27 : ℝ) (74240/59049))
    (heq6 : ∀ th ∈ Set.uIcc (74240/59049 : ℝ) (3/2),
      f th = ((1/8) + (664/6561) / th) ^ 3 / th)
    (hint6 : IntervalIntegrable f MeasureTheory.volume (74240/59049 : ℝ) (3/2)) :
    3161134976689433757349 / 407569671204057904029696
        < (∫ th in (1)..(3/2), f th) / log (3 / 2)
      ∧ (∫ th in (1)..(3/2), f th) / log (3 / 2)
        < 1580926887328187791859 / 203784333007888871147520 := by
  rw [← six_piece_integral_eq heq1 heq2 heq3 heq4 heq5 heq6 hint1 hint2 hint3 hint4 hint5 hint6]
  exact moment3_integral_interval

theorem moment4_single_integral_interval {f : ℝ → ℝ}
    (heq1 : ∀ th ∈ Set.uIcc (1 : ℝ) (256/243),
      f th = ((1/8) + (1328/19683) / th) ^ 4 / th)
    (hint1 : IntervalIntegrable f MeasureTheory.volume (1 : ℝ) (256/243))
    (heq2 : ∀ th ∈ Set.uIcc (256/243 : ℝ) (2432/2187),
      f th = ((1/4) + (-1264/19683) / th) ^ 4 / th)
    (hint2 : IntervalIntegrable f MeasureTheory.volume (256/243 : ℝ) (2432/2187))
    (heq3 : ∀ th ∈ Set.uIcc (2432/2187 : ℝ) (66560/59049),
      f th = ((3/8) + (-4000/19683) / th) ^ 4 / th)
    (hint3 : IntervalIntegrable f MeasureTheory.volume (2432/2187 : ℝ) (66560/59049))
    (heq4 : ∀ th ∈ Set.uIcc (66560/59049 : ℝ) (32/27),
      f th = ((7/16) + (-16160/59049) / th) ^ 4 / th)
    (hint4 : IntervalIntegrable f MeasureTheory.volume (66560/59049 : ℝ) (32/27))
    (heq5 : ∀ th ∈ Set.uIcc (32/27 : ℝ) (74240/59049),
      f th = ((3/16) + (1336/59049) / th) ^ 4 / th)
    (hint5 : IntervalIntegrable f MeasureTheory.volume (32/27 : ℝ) (74240/59049))
    (heq6 : ∀ th ∈ Set.uIcc (74240/59049 : ℝ) (3/2),
      f th = ((1/8) + (664/6561) / th) ^ 4 / th)
    (hint6 : IntervalIntegrable f MeasureTheory.volume (74240/59049 : ℝ) (3/2)) :
    235626801202006703383034557411 / 153234598570161989243448626970624
        < (∫ th in (1)..(3/2), f th) / log (3 / 2)
      ∧ (∫ th in (1)..(3/2), f th) / log (3 / 2)
        < 471521946995926929278944536263
          / 306468441295944572263000584683520 := by
  rw [← six_piece_integral_eq heq1 heq2 heq3 heq4 heq5 heq6 hint1 hint2 hint3 hint4 hint5 hint6]
  exact moment4_integral_interval

theorem inv_single_integral_eq {f : ℝ → ℝ}
    (heq1 : ∀ th ∈ Set.uIcc (1 : ℝ) (256/243),
      f th = 1 / ((1/8) * th + (1328/19683)))
    (hint1 : IntervalIntegrable f MeasureTheory.volume (1 : ℝ) (256/243))
    (heq2 : ∀ th ∈ Set.uIcc (256/243 : ℝ) (2432/2187),
      f th = 1 / ((1/4) * th + (-1264/19683)))
    (hint2 : IntervalIntegrable f MeasureTheory.volume (256/243 : ℝ) (2432/2187))
    (heq3 : ∀ th ∈ Set.uIcc (2432/2187 : ℝ) (66560/59049),
      f th = 1 / ((3/8) * th + (-4000/19683)))
    (hint3 : IntervalIntegrable f MeasureTheory.volume (2432/2187 : ℝ) (66560/59049))
    (heq4 : ∀ th ∈ Set.uIcc (66560/59049 : ℝ) (32/27),
      f th = 1 / ((7/16) * th + (-16160/59049)))
    (hint4 : IntervalIntegrable f MeasureTheory.volume (66560/59049 : ℝ) (32/27))
    (heq5 : ∀ th ∈ Set.uIcc (32/27 : ℝ) (74240/59049),
      f th = 1 / ((3/16) * th + (1336/59049)))
    (hint5 : IntervalIntegrable f MeasureTheory.volume (32/27 : ℝ) (74240/59049))
    (heq6 : ∀ th ∈ Set.uIcc (74240/59049 : ℝ) (3/2),
      f th = 1 / ((1/8) * th + (664/6561)))
    (hint6 : IntervalIntegrable f MeasureTheory.volume (74240/59049 : ℝ) (3/2)) :
    (∫ th in (1)..(3/2), f th) / log (3 / 2)
      = ((88 / 21 : ℝ) * log 2 + (104 / 7 : ℝ) * log 3
        + (92 / 21 : ℝ) * log 5 + 8 * log 7
        + (4 / 3 : ℝ) * log 263 + (-8 / 3 : ℝ) * log 1907
        + (-64 / 21 : ℝ) * log 7229) / log (3 / 2) := by
  rw [← six_piece_integral_eq heq1 heq2 heq3 heq4 heq5 heq6 hint1 hint2 hint3 hint4 hint5 hint6]
  exact inv_integral_eq

end CollatzConjecture.QBHigherMomentsStage23
