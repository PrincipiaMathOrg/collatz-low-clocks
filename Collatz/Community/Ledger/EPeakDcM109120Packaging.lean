import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 109..120
(thinking-e note n-874de73b00).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed `EPeakDcM2536Packaging`, whose sup/corner packaging
lemmas are reused.
-/

namespace EPeakDcM109120Packaging

/-- s_cont table for m = 109..120 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 109 => 302
  | 110 => 305
  | 111 => 307
  | 112 => 310
  | 113 => 313
  | 114 => 316
  | 115 => 318
  | 116 => 321
  | 117 => 324
  | 118 => 326
  | 119 => 329
  | 120 => 332
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 109 = 302 ∧
    sCont 110 = 305 ∧
    sCont 111 = 307 ∧
    sCont 112 = 310 ∧
    sCont 113 = 313 ∧
    sCont 114 = 316 ∧
    sCont 115 = 318 ∧
    sCont 116 = 321 ∧
    sCont 117 = 324 ∧
    sCont 118 = 326 ∧
    sCont 119 = 329 ∧
    sCont 120 = 332 := by
  decide

/-- s_cont is strictly increasing across m = 109..120, gaps 2 or 3. -/
theorem scont_strict :
    sCont 109 < sCont 110 ∧
    sCont 110 < sCont 111 ∧
    sCont 111 < sCont 112 ∧
    sCont 112 < sCont 113 ∧
    sCont 113 < sCont 114 ∧
    sCont 114 < sCont 115 ∧
    sCont 115 < sCont 116 ∧
    sCont 116 < sCont 117 ∧
    sCont 117 < sCont 118 ∧
    sCont 118 < sCont 119 ∧
    sCont 119 < sCont 120 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `302 ≤ s_cont ≤ 332`. -/
theorem scont_bounds {m : ℕ} (hm : 109 ≤ m ∧ m ≤ 120) :
    302 ≤ sCont m ∧ sCont m ≤ 332 ∧ m + 1 < sCont m ∧
    290 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 109..120. -/
theorem window_values :
    (sCont 109 - 12, sCont 109 - 1) = (290, 301) ∧
    (sCont 110 - 12, sCont 110 - 1) = (293, 304) ∧
    (sCont 111 - 12, sCont 111 - 1) = (295, 306) ∧
    (sCont 112 - 12, sCont 112 - 1) = (298, 309) ∧
    (sCont 113 - 12, sCont 113 - 1) = (301, 312) ∧
    (sCont 114 - 12, sCont 114 - 1) = (304, 315) ∧
    (sCont 115 - 12, sCont 115 - 1) = (306, 317) ∧
    (sCont 116 - 12, sCont 116 - 1) = (309, 320) ∧
    (sCont 117 - 12, sCont 117 - 1) = (312, 323) ∧
    (sCont 118 - 12, sCont 118 - 1) = (314, 325) ∧
    (sCont 119 - 12, sCont 119 - 1) = (317, 328) ∧
    (sCont 120 - 12, sCont 120 - 1) = (320, 331) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 109 ≤ m ∧ m ≤ 120)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 109..120. -/
theorem tail_onsets :
    sCont 109 + (109 + 10) = 421 ∧
    sCont 110 + (110 + 10) = 425 ∧
    sCont 111 + (111 + 10) = 428 ∧
    sCont 112 + (112 + 10) = 432 ∧
    sCont 113 + (113 + 10) = 436 ∧
    sCont 114 + (114 + 10) = 440 ∧
    sCont 115 + (115 + 10) = 443 ∧
    sCont 116 + (116 + 10) = 447 ∧
    sCont 117 + (117 + 10) = 451 ∧
    sCont 118 + (118 + 10) = 454 ∧
    sCont 119 + (119 + 10) = 458 ∧
    sCont 120 + (120 + 10) = 462 := by
  decide

/-- Exact numeric margins: minimum eps_111 = 0.000286462 over
m = 109..120, dy onset worst 0.99995393 < 1 (m = 111), dy tail worst
0.76360265 < 0.79, BAND tail ratio 0.024820 < 0.026. -/
theorem numeric_margins :
    (0 : ℝ) < 286462 / 100000000 ∧
    (286462 : ℝ) / 100000000 < 3 / 1000 ∧
    (99995393 : ℝ) / 100000000 < 1 ∧
    (76360265 : ℝ) / 100000000 < 77 / 100 ∧
    (24820 : ℝ) / 1000000 < 25 / 1000 := by
  norm_num


/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_111, give
uniform sup bound -0.00286462 on the whole box. -/
theorem sup_le_neg_eps111 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (286462 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((286462 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_111; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 109 ≤ m ∧ m ≤ 120)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (286462 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 ratio hypothesis
`|U_G| ≤ 0.024820 * C`, `C > 0`, gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (24820 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 109..120 from explicit finite-check
hypotheses: sup ≤ -eps_111 at s_cont, corner signs, BAND tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 109 ≤ m ∧ m ≤ 120)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (286462 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (24820 : ℝ) / 1000000 * C) :
    302 ≤ sCont m ∧ sCont m ≤ 332 ∧
    (∀ G y, U G y ≤ -((286462 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps111 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM109120Packaging
