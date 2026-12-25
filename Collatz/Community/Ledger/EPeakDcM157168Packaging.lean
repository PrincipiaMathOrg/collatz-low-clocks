import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 157..168
(thinking-e dc m157..168 full package note n-aaa6429b22).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed `EPeakDcM133144Packaging` / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM157168Packaging

/-- s_cont table for m = 157..168 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 157 => 432
  | 158 => 435
  | 159 => 437
  | 160 => 440
  | 161 => 443
  | 162 => 446
  | 163 => 448
  | 164 => 451
  | 165 => 454
  | 166 => 456
  | 167 => 459
  | 168 => 462
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 157 = 432 ∧
    sCont 158 = 435 ∧
    sCont 159 = 437 ∧
    sCont 160 = 440 ∧
    sCont 161 = 443 ∧
    sCont 162 = 446 ∧
    sCont 163 = 448 ∧
    sCont 164 = 451 ∧
    sCont 165 = 454 ∧
    sCont 166 = 456 ∧
    sCont 167 = 459 ∧
    sCont 168 = 462 := by
  decide

/-- s_cont is strictly increasing across m = 157..168, gaps 2 or 3. -/
theorem scont_strict :
    sCont 157 < sCont 158 ∧
    sCont 158 < sCont 159 ∧
    sCont 159 < sCont 160 ∧
    sCont 160 < sCont 161 ∧
    sCont 161 < sCont 162 ∧
    sCont 162 < sCont 163 ∧
    sCont 163 < sCont 164 ∧
    sCont 164 < sCont 165 ∧
    sCont 165 < sCont 166 ∧
    sCont 166 < sCont 167 ∧
    sCont 167 < sCont 168 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `432 ≤ s_cont ≤ 462`. -/
theorem scont_bounds {m : ℕ} (hm : 157 ≤ m ∧ m ≤ 168) :
    432 ≤ sCont m ∧ sCont m ≤ 462 ∧ m + 1 < sCont m ∧
    420 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 157..168. -/
theorem window_values :
    (sCont 157 - 12, sCont 157 - 1) = (420, 431) ∧
    (sCont 158 - 12, sCont 158 - 1) = (423, 434) ∧
    (sCont 159 - 12, sCont 159 - 1) = (425, 436) ∧
    (sCont 160 - 12, sCont 160 - 1) = (428, 439) ∧
    (sCont 161 - 12, sCont 161 - 1) = (431, 442) ∧
    (sCont 162 - 12, sCont 162 - 1) = (434, 445) ∧
    (sCont 163 - 12, sCont 163 - 1) = (436, 447) ∧
    (sCont 164 - 12, sCont 164 - 1) = (439, 450) ∧
    (sCont 165 - 12, sCont 165 - 1) = (442, 453) ∧
    (sCont 166 - 12, sCont 166 - 1) = (444, 455) ∧
    (sCont 167 - 12, sCont 167 - 1) = (447, 458) ∧
    (sCont 168 - 12, sCont 168 - 1) = (450, 461) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 157 ≤ m ∧ m ≤ 168)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 157..168. -/
theorem tail_onsets :
    sCont 157 + (157 + 10) = 599 ∧
    sCont 158 + (158 + 10) = 603 ∧
    sCont 159 + (159 + 10) = 606 ∧
    sCont 160 + (160 + 10) = 610 ∧
    sCont 161 + (161 + 10) = 614 ∧
    sCont 162 + (162 + 10) = 618 ∧
    sCont 163 + (163 + 10) = 621 ∧
    sCont 164 + (164 + 10) = 625 ∧
    sCont 165 + (165 + 10) = 629 ∧
    sCont 166 + (166 + 10) = 632 ∧
    sCont 167 + (167 + 10) = 636 ∧
    sCont 168 + (168 + 10) = 640 := by
  decide

/-- Exact numeric margins: minimum eps_159 = 0.00148164 over
m = 157..168, dy onset worst 0.99869513 < 1, dy tail worst
0.77352047 < 0.78, BAND tail ratio 0.025396 < 0.026. -/
theorem numeric_margins :
    (0 : ℝ) < 148164 / 100000000 ∧
    (148164 : ℝ) / 100000000 < 3 / 1000 ∧
    (99869513 : ℝ) / 100000000 < 1 ∧
    (77352047 : ℝ) / 100000000 < 78 / 100 ∧
    (25396 : ℝ) / 1000000 < 26 / 1000 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_159, give
uniform sup bound -0.00148164 on the whole box. -/
theorem sup_le_neg_eps159 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (148164 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((148164 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_159; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 157 ≤ m ∧ m ≤ 168)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (148164 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 ratio hypothesis
`|U_G| ≤ 0.025396 * C`, `C > 0`, gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25396 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 157..168 from explicit finite-check
hypotheses: sup ≤ -eps_159 at s_cont, corner signs, BAND tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 157 ≤ m ∧ m ≤ 168)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (148164 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25396 : ℝ) / 1000000 * C) :
    432 ≤ sCont m ∧ sCont m ≤ 462 ∧
    (∀ G y, U G y ≤ -((148164 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps159 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM157168Packaging
