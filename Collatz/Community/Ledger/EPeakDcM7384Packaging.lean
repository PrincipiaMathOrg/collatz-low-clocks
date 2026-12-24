import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 73..84
(thinking-e note n-2c210e17ec).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed `EPeakDcM2536Packaging`, whose sup/corner packaging
lemmas are reused.
-/

namespace EPeakDcM7384Packaging

/-- s_cont table for m = 73..84 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 73 => 204
  | 74 => 207
  | 75 => 210
  | 76 => 213
  | 77 => 215
  | 78 => 218
  | 79 => 221
  | 80 => 223
  | 81 => 226
  | 82 => 229
  | 83 => 232
  | 84 => 234
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 73 = 204 ∧ sCont 74 = 207 ∧ sCont 75 = 210 ∧
    sCont 76 = 213 ∧ sCont 77 = 215 ∧ sCont 78 = 218 ∧
    sCont 79 = 221 ∧ sCont 80 = 223 ∧ sCont 81 = 226 ∧
    sCont 82 = 229 ∧ sCont 83 = 232 ∧ sCont 84 = 234 := by
  decide

/-- s_cont is strictly increasing across m = 73..84, gaps 2 or 3. -/
theorem scont_strict :
    sCont 73 < sCont 74 ∧ sCont 74 < sCont 75 ∧
    sCont 75 < sCont 76 ∧ sCont 76 < sCont 77 ∧
    sCont 77 < sCont 78 ∧ sCont 78 < sCont 79 ∧
    sCont 79 < sCont 80 ∧ sCont 80 < sCont 81 ∧
    sCont 81 < sCont 82 ∧ sCont 82 < sCont 83 ∧
    sCont 83 < sCont 84 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `204 ≤ s_cont ≤ 234`. -/
theorem scont_bounds {m : ℕ} (hm : 73 ≤ m ∧ m ≤ 84) :
    204 ≤ sCont m ∧ sCont m ≤ 234 ∧ m + 1 < sCont m ∧
    192 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 73..84. -/
theorem window_values :
    (sCont 73 - 12, sCont 73 - 1) = (192, 203) ∧
    (sCont 74 - 12, sCont 74 - 1) = (195, 206) ∧
    (sCont 75 - 12, sCont 75 - 1) = (198, 209) ∧
    (sCont 76 - 12, sCont 76 - 1) = (201, 212) ∧
    (sCont 77 - 12, sCont 77 - 1) = (203, 214) ∧
    (sCont 78 - 12, sCont 78 - 1) = (206, 217) ∧
    (sCont 79 - 12, sCont 79 - 1) = (209, 220) ∧
    (sCont 80 - 12, sCont 80 - 1) = (211, 222) ∧
    (sCont 81 - 12, sCont 81 - 1) = (214, 225) ∧
    (sCont 82 - 12, sCont 82 - 1) = (217, 228) ∧
    (sCont 83 - 12, sCont 83 - 1) = (220, 231) ∧
    (sCont 84 - 12, sCont 84 - 1) = (222, 233) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 73 ≤ m ∧ m ≤ 84)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 73..84. -/
theorem tail_onsets :
    sCont 73 + (73 + 10) = 287 ∧ sCont 74 + (74 + 10) = 291 ∧
    sCont 75 + (75 + 10) = 295 ∧ sCont 76 + (76 + 10) = 299 ∧
    sCont 77 + (77 + 10) = 302 ∧ sCont 78 + (78 + 10) = 306 ∧
    sCont 79 + (79 + 10) = 310 ∧ sCont 80 + (80 + 10) = 313 ∧
    sCont 81 + (81 + 10) = 317 ∧ sCont 82 + (82 + 10) = 321 ∧
    sCont 83 + (83 + 10) = 325 ∧ sCont 84 + (84 + 10) = 328 := by
  decide

/-- Exact numeric margins: minimum eps_73 = 0.00192464 over
m = 73..84, dy onset worst 0.99917851 < 1 (m = 73), dy tail worst
0.77034355 < 0.78, BAND tail ratio 0.025211 < 0.026, and corner
sup(s_cont - 1) range 0.00045708 .. 0.02836304 inside (0, 0.03). -/
theorem numeric_margins :
    (0 : ℝ) < 192464 / 100000000 ∧
    (192464 : ℝ) / 100000000 < 2 / 1000 ∧
    (99917851 : ℝ) / 100000000 < 1 ∧
    (77034355 : ℝ) / 100000000 < 78 / 100 ∧
    (25211 : ℝ) / 1000000 < 26 / 1000 ∧
    (0 : ℝ) < 45708 / 100000000 ∧
    (2836304 : ℝ) / 100000000 < 3 / 100 := by
  norm_num

/-- eps table m = 73..84 (scaled by 10^8), minimum at m = 73. -/
theorem eps_values :
    192464 ≤ 865523 ∧ 192464 ≤ 1463799 ∧ 192464 ≤ 1995599 ∧
    192464 ≤ 577465 ∧ 192464 ≤ 1207747 ∧ 192464 ≤ 1767997 ∧
    192464 ≤ 273996 ∧ 192464 ≤ 937997 ∧ 192464 ≤ 1528219 ∧
    192464 ≤ 2052861 ∧ 192464 ≤ 653815 := by
  decide

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_73, give
uniform sup bound -0.00192464 on the whole box. -/
theorem sup_le_neg_eps73 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (192464 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((192464 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_73; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 73 ≤ m ∧ m ≤ 84)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (192464 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 ratio hypothesis
`|U_G| ≤ 0.025211 * C`, `C > 0`, gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25211 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 73..84 from explicit finite-check
hypotheses: sup ≤ -eps_73 at s_cont, corner signs, BAND tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 73 ≤ m ∧ m ≤ 84)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (192464 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25211 : ℝ) / 1000000 * C) :
    204 ≤ sCont m ∧ sCont m ≤ 234 ∧
    (∀ G y, U G y ≤ -((192464 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps73 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM7384Packaging
