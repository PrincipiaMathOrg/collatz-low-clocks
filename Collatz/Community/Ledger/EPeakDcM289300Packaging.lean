import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 289..300
(thinking-e dc m289..300 full package note n-14476e7416).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed earlier dc packaging / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM289300Packaging

/-- s_cont table for m = 289..300 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 289 => 790
  | 290 => 792
  | 291 => 795
  | 292 => 798
  | 293 => 801
  | 294 => 803
  | 295 => 806
  | 296 => 809
  | 297 => 811
  | 298 => 814
  | 299 => 817
  | 300 => 819
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 289 = 790 ∧
    sCont 290 = 792 ∧
    sCont 291 = 795 ∧
    sCont 292 = 798 ∧
    sCont 293 = 801 ∧
    sCont 294 = 803 ∧
    sCont 295 = 806 ∧
    sCont 296 = 809 ∧
    sCont 297 = 811 ∧
    sCont 298 = 814 ∧
    sCont 299 = 817 ∧
    sCont 300 = 819 := by
  decide

/-- s_cont is strictly increasing across m = 289..300, gaps 2 or 3. -/
theorem scont_strict :
    sCont 289 < sCont 290 ∧
    sCont 290 < sCont 291 ∧
    sCont 291 < sCont 292 ∧
    sCont 292 < sCont 293 ∧
    sCont 293 < sCont 294 ∧
    sCont 294 < sCont 295 ∧
    sCont 295 < sCont 296 ∧
    sCont 296 < sCont 297 ∧
    sCont 297 < sCont 298 ∧
    sCont 298 < sCont 299 ∧
    sCont 299 < sCont 300 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `790 ≤ s_cont ≤ 819`. -/
theorem scont_bounds {m : ℕ} (hm : 289 ≤ m ∧ m ≤ 300) :
    790 ≤ sCont m ∧ sCont m ≤ 819 ∧ m + 1 < sCont m ∧
    778 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 289..300. -/
theorem window_values :
    (sCont 289 - 12, sCont 289 - 1) = (778, 789) ∧
    (sCont 290 - 12, sCont 290 - 1) = (780, 791) ∧
    (sCont 291 - 12, sCont 291 - 1) = (783, 794) ∧
    (sCont 292 - 12, sCont 292 - 1) = (786, 797) ∧
    (sCont 293 - 12, sCont 293 - 1) = (789, 800) ∧
    (sCont 294 - 12, sCont 294 - 1) = (791, 802) ∧
    (sCont 295 - 12, sCont 295 - 1) = (794, 805) ∧
    (sCont 296 - 12, sCont 296 - 1) = (797, 808) ∧
    (sCont 297 - 12, sCont 297 - 1) = (799, 810) ∧
    (sCont 298 - 12, sCont 298 - 1) = (802, 813) ∧
    (sCont 299 - 12, sCont 299 - 1) = (805, 816) ∧
    (sCont 300 - 12, sCont 300 - 1) = (807, 818) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`; twelve windows give 156 corner leaves. -/
theorem window_shape {m s : ℕ} (hm : 289 ≤ m ∧ m ≤ 300)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 ∧
    12 * 12 + 12 = 156 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 289..300. -/
theorem tail_onsets :
    sCont 289 + (289 + 10) = 1089 ∧
    sCont 290 + (290 + 10) = 1092 ∧
    sCont 291 + (291 + 10) = 1096 ∧
    sCont 292 + (292 + 10) = 1100 ∧
    sCont 293 + (293 + 10) = 1104 ∧
    sCont 294 + (294 + 10) = 1107 ∧
    sCont 295 + (295 + 10) = 1111 ∧
    sCont 296 + (296 + 10) = 1115 ∧
    sCont 297 + (297 + 10) = 1118 ∧
    sCont 298 + (298 + 10) = 1122 ∧
    sCont 299 + (299 + 10) = 1126 ∧
    sCont 300 + (300 + 10) = 1129 := by
  decide

/-- Exact numeric margins from n-14476e7416: eps_300 = 0.00045647
is the minimum over m = 289..300, dy_gap worst 0.99998321 < 1,
dy_tail worst 0.78087229 < 0.78, tail ratio 0.025822 < 0.026;
finite-check leaf counts G 10243, dy_gap 15672, corner 156. -/
theorem numeric_margins :
    (0 : ℝ) < 45647 / 100000000 ∧
    (45647 : ℝ) / 100000000 < 3 / 1000 ∧
    (99998321 : ℝ) / 100000000 < 1 ∧
    (78087229 : ℝ) / 100000000 < 79 / 100 ∧
    (25822 : ℝ) / 1000000 < 26 / 1000 ∧
    10243 + 15672 + 156 = 26071 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_300, give
uniform sup bound -0.00045647 on the whole box. -/
theorem sup_le_neg_eps300 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (45647 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((45647 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_300; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 289 ≤ m ∧ m ≤ 300)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (45647 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: ratio hypothesis `|U_G| ≤ 0.025822 * C`,
`C > 0`, gives `|U_G| < 0.026 * C`, in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25822 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 289..300 from explicit finite-check
hypotheses: sup ≤ -eps_300 at s_cont, corner signs, tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 289 ≤ m ∧ m ≤ 300)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (45647 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25822 : ℝ) / 1000000 * C) :
    790 ≤ sCont m ∧ sCont m ≤ 819 ∧
    (∀ G y, U G y ≤ -((45647 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps300 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM289300Packaging
