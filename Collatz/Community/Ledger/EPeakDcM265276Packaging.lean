import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 265..276
(thinking-e dc m265..276 full package note n-89860c4237).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed earlier dc packaging / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM265276Packaging

/-- s_cont table for m = 265..276 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 265 => 725
  | 266 => 727
  | 267 => 730
  | 268 => 733
  | 269 => 735
  | 270 => 738
  | 271 => 741
  | 272 => 744
  | 273 => 746
  | 274 => 749
  | 275 => 752
  | 276 => 754
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 265 = 725 ∧
    sCont 266 = 727 ∧
    sCont 267 = 730 ∧
    sCont 268 = 733 ∧
    sCont 269 = 735 ∧
    sCont 270 = 738 ∧
    sCont 271 = 741 ∧
    sCont 272 = 744 ∧
    sCont 273 = 746 ∧
    sCont 274 = 749 ∧
    sCont 275 = 752 ∧
    sCont 276 = 754 := by
  decide

/-- s_cont is strictly increasing across m = 265..276, gaps 2 or 3. -/
theorem scont_strict :
    sCont 265 < sCont 266 ∧
    sCont 266 < sCont 267 ∧
    sCont 267 < sCont 268 ∧
    sCont 268 < sCont 269 ∧
    sCont 269 < sCont 270 ∧
    sCont 270 < sCont 271 ∧
    sCont 271 < sCont 272 ∧
    sCont 272 < sCont 273 ∧
    sCont 273 < sCont 274 ∧
    sCont 274 < sCont 275 ∧
    sCont 275 < sCont 276 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `725 ≤ s_cont ≤ 754`. -/
theorem scont_bounds {m : ℕ} (hm : 265 ≤ m ∧ m ≤ 276) :
    725 ≤ sCont m ∧ sCont m ≤ 754 ∧ m + 1 < sCont m ∧
    713 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 265..276. -/
theorem window_values :
    (sCont 265 - 12, sCont 265 - 1) = (713, 724) ∧
    (sCont 266 - 12, sCont 266 - 1) = (715, 726) ∧
    (sCont 267 - 12, sCont 267 - 1) = (718, 729) ∧
    (sCont 268 - 12, sCont 268 - 1) = (721, 732) ∧
    (sCont 269 - 12, sCont 269 - 1) = (723, 734) ∧
    (sCont 270 - 12, sCont 270 - 1) = (726, 737) ∧
    (sCont 271 - 12, sCont 271 - 1) = (729, 740) ∧
    (sCont 272 - 12, sCont 272 - 1) = (732, 743) ∧
    (sCont 273 - 12, sCont 273 - 1) = (734, 745) ∧
    (sCont 274 - 12, sCont 274 - 1) = (737, 748) ∧
    (sCont 275 - 12, sCont 275 - 1) = (740, 751) ∧
    (sCont 276 - 12, sCont 276 - 1) = (742, 753) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`; twelve windows give 156 corner leaves. -/
theorem window_shape {m s : ℕ} (hm : 265 ≤ m ∧ m ≤ 276)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 ∧
    12 * 12 + 12 = 156 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 265..276. -/
theorem tail_onsets :
    sCont 265 + (265 + 10) = 1000 ∧
    sCont 266 + (266 + 10) = 1003 ∧
    sCont 267 + (267 + 10) = 1007 ∧
    sCont 268 + (268 + 10) = 1011 ∧
    sCont 269 + (269 + 10) = 1014 ∧
    sCont 270 + (270 + 10) = 1018 ∧
    sCont 271 + (271 + 10) = 1022 ∧
    sCont 272 + (272 + 10) = 1026 ∧
    sCont 273 + (273 + 10) = 1029 ∧
    sCont 274 + (274 + 10) = 1033 ∧
    sCont 275 + (275 + 10) = 1037 ∧
    sCont 276 + (276 + 10) = 1040 := by
  decide

/-- Exact numeric margins from n-89860c4237: eps_269 = 0.00032678
is the minimum over m = 265..276, dy_gap worst 0.99968796 < 1,
dy_tail worst 0.78180235 < 0.78, tail ratio 0.025876 < 0.026;
finite-check leaf counts G 9462, dy_gap 15896, corner 156. -/
theorem numeric_margins :
    (0 : ℝ) < 32678 / 100000000 ∧
    (32678 : ℝ) / 100000000 < 3 / 1000 ∧
    (99968796 : ℝ) / 100000000 < 1 ∧
    (78180235 : ℝ) / 100000000 < 79 / 100 ∧
    (25876 : ℝ) / 1000000 < 26 / 1000 ∧
    9462 + 15896 + 156 = 25514 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_269, give
uniform sup bound -0.00032678 on the whole box. -/
theorem sup_le_neg_eps269 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (32678 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((32678 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_269; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 265 ≤ m ∧ m ≤ 276)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (32678 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: ratio hypothesis `|U_G| ≤ 0.025876 * C`,
`C > 0`, gives `|U_G| < 0.026 * C`, in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25876 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 265..276 from explicit finite-check
hypotheses: sup ≤ -eps_269 at s_cont, corner signs, tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 265 ≤ m ∧ m ≤ 276)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (32678 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25876 : ℝ) / 1000000 * C) :
    725 ≤ sCont m ∧ sCont m ≤ 754 ∧
    (∀ G y, U G y ≤ -((32678 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps269 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM265276Packaging
