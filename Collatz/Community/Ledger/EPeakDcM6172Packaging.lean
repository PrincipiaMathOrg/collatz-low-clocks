import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 61..72
(thinking-e notes n-ae66dddb33 / n-a040ea5eb8).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed `EPeakDcM2536Packaging`, whose sup/corner/tail lemmas
are reused.
-/

namespace EPeakDcM6172Packaging

/-- s_cont table for m = 61..72 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 61 => 172
  | 62 => 175
  | 63 => 177
  | 64 => 180
  | 65 => 183
  | 66 => 185
  | 67 => 188
  | 68 => 191
  | 69 => 194
  | 70 => 196
  | 71 => 199
  | 72 => 202
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 61 = 172 ∧ sCont 62 = 175 ∧ sCont 63 = 177 ∧
    sCont 64 = 180 ∧ sCont 65 = 183 ∧ sCont 66 = 185 ∧
    sCont 67 = 188 ∧ sCont 68 = 191 ∧ sCont 69 = 194 ∧
    sCont 70 = 196 ∧ sCont 71 = 199 ∧ sCont 72 = 202 := by
  decide

/-- s_cont is strictly increasing across m = 61..72, with gaps 2 or 3. -/
theorem scont_strict :
    sCont 61 < sCont 62 ∧ sCont 62 < sCont 63 ∧
    sCont 63 < sCont 64 ∧ sCont 64 < sCont 65 ∧
    sCont 65 < sCont 66 ∧ sCont 66 < sCont 67 ∧
    sCont 67 < sCont 68 ∧ sCont 68 < sCont 69 ∧
    sCont 69 < sCont 70 ∧ sCont 70 < sCont 71 ∧
    sCont 71 < sCont 72 := by
  decide

/-- Uniform bounds on the whole m range: the derivative-sign window
`s ≥ m + 1` starts strictly before `s_cont`, and `172 ≤ s_cont ≤ 202`. -/
theorem scont_bounds {m : ℕ} (hm : 61 ≤ m ∧ m ≤ 72) :
    172 ≤ sCont m ∧ sCont m ≤ 202 ∧ m + 1 < sCont m ∧
    160 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1` for m = 61..72. -/
theorem window_values :
    (sCont 61 - 12, sCont 61 - 1) = (160, 171) ∧
    (sCont 62 - 12, sCont 62 - 1) = (163, 174) ∧
    (sCont 63 - 12, sCont 63 - 1) = (165, 176) ∧
    (sCont 64 - 12, sCont 64 - 1) = (168, 179) ∧
    (sCont 65 - 12, sCont 65 - 1) = (171, 182) ∧
    (sCont 66 - 12, sCont 66 - 1) = (173, 184) ∧
    (sCont 67 - 12, sCont 67 - 1) = (176, 187) ∧
    (sCont 68 - 12, sCont 68 - 1) = (179, 190) ∧
    (sCont 69 - 12, sCont 69 - 1) = (182, 193) ∧
    (sCont 70 - 12, sCont 70 - 1) = (184, 195) ∧
    (sCont 71 - 12, sCont 71 - 1) = (187, 198) ∧
    (sCont 72 - 12, sCont 72 - 1) = (190, 201) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 61 ≤ m ∧ m ≤ 72)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND` for m = 61..72. -/
theorem tail_onsets :
    sCont 61 + (61 + 10) = 243 ∧ sCont 62 + (62 + 10) = 247 ∧
    sCont 63 + (63 + 10) = 250 ∧ sCont 64 + (64 + 10) = 254 ∧
    sCont 65 + (65 + 10) = 258 ∧ sCont 66 + (66 + 10) = 261 ∧
    sCont 67 + (67 + 10) = 265 ∧ sCont 68 + (68 + 10) = 269 ∧
    sCont 69 + (69 + 10) = 273 ∧ sCont 70 + (70 + 10) = 276 ∧
    sCont 71 + (71 + 10) = 280 ∧ sCont 72 + (72 + 10) = 284 := by
  decide

/-- Exact numeric margins from the finite checks: minimum
eps_66 = 0.00109819, dy onset worst 0.99959586 < 1 (m = 66),
dy tail worst 0.77627027 < 0.78, tail ratio bound 0.025555 < 0.026. -/
theorem numeric_margins :
    (0 : ℝ) < 109819 / 100000000 ∧
    (109819 : ℝ) / 100000000 < 11 / 10000 ∧
    (99959586 : ℝ) / 100000000 < 1 ∧
    (77627027 : ℝ) / 100000000 < 78 / 100 ∧
    (25555 : ℝ) / 1000000 < 26 / 1000 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1 and dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps with eps ≥ eps_66 give
the uniform sup bound -0.00109819 on the whole box. -/
theorem sup_le_neg_eps66 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (109819 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((109819 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: in the window s_cont - 12 .. s_cont - 1 the sup
is at (1/3, 1/4) with positive value (finite-check hypothesis), while
at s = s_cont it is at (1/3, 0) with value ≤ -eps_66; reuses the
landed m = 25..36 sup/corner packaging lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 61 ≤ m ∧ m ≤ 72)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (109819 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 finite-check ratio hypothesis
`|U_G| ≤ 0.025555 * C` with `C > 0` gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25555 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package for m = 61..72 from explicit
finite-check hypotheses: sup ≤ -eps_66 at s_cont, corner flip sign
change across the window, and the BAND tail ratio bound. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 61 ≤ m ∧ m ≤ 72)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (109819 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25555 : ℝ) / 1000000 * C) :
    172 ≤ sCont m ∧ sCont m ≤ 202 ∧
    (∀ G y, U G y ≤ -((109819 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps66 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM6172Packaging
