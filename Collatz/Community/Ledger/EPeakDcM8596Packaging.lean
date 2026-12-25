import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 85..96
(thinking-e note n-7ff63b6476).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed `EPeakDcM2536Packaging`, whose sup/corner packaging
lemmas are reused.
-/

namespace EPeakDcM8596Packaging

/-- s_cont table for m = 85..96 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 85 => 237
  | 86 => 240
  | 87 => 242
  | 88 => 245
  | 89 => 248
  | 90 => 250
  | 91 => 253
  | 92 => 256
  | 93 => 259
  | 94 => 261
  | 95 => 264
  | 96 => 267
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 85 = 237 ∧
    sCont 86 = 240 ∧
    sCont 87 = 242 ∧
    sCont 88 = 245 ∧
    sCont 89 = 248 ∧
    sCont 90 = 250 ∧
    sCont 91 = 253 ∧
    sCont 92 = 256 ∧
    sCont 93 = 259 ∧
    sCont 94 = 261 ∧
    sCont 95 = 264 ∧
    sCont 96 = 267 := by
  decide

/-- s_cont is strictly increasing across m = 85..96, gaps 2 or 3. -/
theorem scont_strict :
    sCont 85 < sCont 86 ∧
    sCont 86 < sCont 87 ∧
    sCont 87 < sCont 88 ∧
    sCont 88 < sCont 89 ∧
    sCont 89 < sCont 90 ∧
    sCont 90 < sCont 91 ∧
    sCont 91 < sCont 92 ∧
    sCont 92 < sCont 93 ∧
    sCont 93 < sCont 94 ∧
    sCont 94 < sCont 95 ∧
    sCont 95 < sCont 96 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `237 ≤ s_cont ≤ 267`. -/
theorem scont_bounds {m : ℕ} (hm : 85 ≤ m ∧ m ≤ 96) :
    237 ≤ sCont m ∧ sCont m ≤ 267 ∧ m + 1 < sCont m ∧
    225 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 85..96. -/
theorem window_values :
    (sCont 85 - 12, sCont 85 - 1) = (225, 236) ∧
    (sCont 86 - 12, sCont 86 - 1) = (228, 239) ∧
    (sCont 87 - 12, sCont 87 - 1) = (230, 241) ∧
    (sCont 88 - 12, sCont 88 - 1) = (233, 244) ∧
    (sCont 89 - 12, sCont 89 - 1) = (236, 247) ∧
    (sCont 90 - 12, sCont 90 - 1) = (238, 249) ∧
    (sCont 91 - 12, sCont 91 - 1) = (241, 252) ∧
    (sCont 92 - 12, sCont 92 - 1) = (244, 255) ∧
    (sCont 93 - 12, sCont 93 - 1) = (247, 258) ∧
    (sCont 94 - 12, sCont 94 - 1) = (249, 260) ∧
    (sCont 95 - 12, sCont 95 - 1) = (252, 263) ∧
    (sCont 96 - 12, sCont 96 - 1) = (255, 266) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 85 ≤ m ∧ m ≤ 96)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 85..96. -/
theorem tail_onsets :
    sCont 85 + (85 + 10) = 332 ∧
    sCont 86 + (86 + 10) = 336 ∧
    sCont 87 + (87 + 10) = 339 ∧
    sCont 88 + (88 + 10) = 343 ∧
    sCont 89 + (89 + 10) = 347 ∧
    sCont 90 + (90 + 10) = 350 ∧
    sCont 91 + (91 + 10) = 354 ∧
    sCont 92 + (92 + 10) = 358 ∧
    sCont 93 + (93 + 10) = 362 ∧
    sCont 94 + (94 + 10) = 365 ∧
    sCont 95 + (95 + 10) = 369 ∧
    sCont 96 + (96 + 10) = 373 := by
  decide

/-- Exact numeric margins: minimum eps_90 = 0.00039030 over
m = 85..96, dy onset worst 0.99967191 < 1 (m = 90), dy tail worst
0.78134680 < 0.79, BAND tail ratio 0.025850 < 0.026. -/
theorem numeric_margins :
    (0 : ℝ) < 39030 / 100000000 ∧
    (39030 : ℝ) / 100000000 < 4 / 10000 ∧
    (99967191 : ℝ) / 100000000 < 1 ∧
    (78134680 : ℝ) / 100000000 < 79 / 100 ∧
    (25850 : ℝ) / 1000000 < 26 / 1000 := by
  norm_num


/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_90, give
uniform sup bound -0.0039030 on the whole box. -/
theorem sup_le_neg_eps90 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (39030 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((39030 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_90; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 85 ≤ m ∧ m ≤ 96)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (39030 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 ratio hypothesis
`|U_G| ≤ 0.025850 * C`, `C > 0`, gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25850 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 85..96 from explicit finite-check
hypotheses: sup ≤ -eps_90 at s_cont, corner signs, BAND tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 85 ≤ m ∧ m ≤ 96)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (39030 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25850 : ℝ) / 1000000 * C) :
    237 ≤ sCont m ∧ sCont m ≤ 267 ∧
    (∀ G y, U G y ≤ -((39030 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps90 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM8596Packaging
