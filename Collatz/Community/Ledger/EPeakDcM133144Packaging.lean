import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 133..144
(thinking-e dc m133..144 full package note + n-1041c031db).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed `EPeakDcM109120Packaging` / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM133144Packaging

/-- s_cont table for m = 133..144 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 133 => 367
  | 134 => 370
  | 135 => 372
  | 136 => 375
  | 137 => 378
  | 138 => 381
  | 139 => 383
  | 140 => 386
  | 141 => 389
  | 142 => 391
  | 143 => 394
  | 144 => 397
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 133 = 367 ∧
    sCont 134 = 370 ∧
    sCont 135 = 372 ∧
    sCont 136 = 375 ∧
    sCont 137 = 378 ∧
    sCont 138 = 381 ∧
    sCont 139 = 383 ∧
    sCont 140 = 386 ∧
    sCont 141 = 389 ∧
    sCont 142 = 391 ∧
    sCont 143 = 394 ∧
    sCont 144 = 397 := by
  decide

/-- s_cont is strictly increasing across m = 133..144, gaps 2 or 3. -/
theorem scont_strict :
    sCont 133 < sCont 134 ∧
    sCont 134 < sCont 135 ∧
    sCont 135 < sCont 136 ∧
    sCont 136 < sCont 137 ∧
    sCont 137 < sCont 138 ∧
    sCont 138 < sCont 139 ∧
    sCont 139 < sCont 140 ∧
    sCont 140 < sCont 141 ∧
    sCont 141 < sCont 142 ∧
    sCont 142 < sCont 143 ∧
    sCont 143 < sCont 144 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `367 ≤ s_cont ≤ 397`. -/
theorem scont_bounds {m : ℕ} (hm : 133 ≤ m ∧ m ≤ 144) :
    367 ≤ sCont m ∧ sCont m ≤ 397 ∧ m + 1 < sCont m ∧
    355 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 133..144. -/
theorem window_values :
    (sCont 133 - 12, sCont 133 - 1) = (355, 366) ∧
    (sCont 134 - 12, sCont 134 - 1) = (358, 369) ∧
    (sCont 135 - 12, sCont 135 - 1) = (360, 371) ∧
    (sCont 136 - 12, sCont 136 - 1) = (363, 374) ∧
    (sCont 137 - 12, sCont 137 - 1) = (366, 377) ∧
    (sCont 138 - 12, sCont 138 - 1) = (369, 380) ∧
    (sCont 139 - 12, sCont 139 - 1) = (371, 382) ∧
    (sCont 140 - 12, sCont 140 - 1) = (374, 385) ∧
    (sCont 141 - 12, sCont 141 - 1) = (377, 388) ∧
    (sCont 142 - 12, sCont 142 - 1) = (379, 390) ∧
    (sCont 143 - 12, sCont 143 - 1) = (382, 393) ∧
    (sCont 144 - 12, sCont 144 - 1) = (385, 396) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 133 ≤ m ∧ m ≤ 144)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 133..144. -/
theorem tail_onsets :
    sCont 133 + (133 + 10) = 510 ∧
    sCont 134 + (134 + 10) = 514 ∧
    sCont 135 + (135 + 10) = 517 ∧
    sCont 136 + (136 + 10) = 521 ∧
    sCont 137 + (137 + 10) = 525 ∧
    sCont 138 + (138 + 10) = 529 ∧
    sCont 139 + (139 + 10) = 532 ∧
    sCont 140 + (140 + 10) = 536 ∧
    sCont 141 + (141 + 10) = 540 ∧
    sCont 142 + (142 + 10) = 543 ∧
    sCont 143 + (143 + 10) = 547 ∧
    sCont 144 + (144 + 10) = 551 := by
  decide

/-- Exact numeric margins: minimum eps_135 = 0.00217709 over
m = 133..144, dy onset worst 0.99924228 < 1 (m = 142), dy tail worst
0.76853314 < 0.77, BAND tail ratio 0.025106 < 0.026. -/
theorem numeric_margins :
    (0 : ℝ) < 217709 / 100000000 ∧
    (217709 : ℝ) / 100000000 < 3 / 1000 ∧
    (99924228 : ℝ) / 100000000 < 1 ∧
    (76853314 : ℝ) / 100000000 < 77 / 100 ∧
    (25106 : ℝ) / 1000000 < 26 / 1000 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_135, give
uniform sup bound -0.00217709 on the whole box. -/
theorem sup_le_neg_eps135 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (217709 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((217709 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_135; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 133 ≤ m ∧ m ≤ 144)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (217709 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 ratio hypothesis
`|U_G| ≤ 0.025106 * C`, `C > 0`, gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25106 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 133..144 from explicit finite-check
hypotheses: sup ≤ -eps_135 at s_cont, corner signs, BAND tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 133 ≤ m ∧ m ≤ 144)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (217709 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25106 : ℝ) / 1000000 * C) :
    367 ≤ sCont m ∧ sCont m ≤ 397 ∧
    (∀ G y, U G y ≤ -((217709 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps135 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM133144Packaging
