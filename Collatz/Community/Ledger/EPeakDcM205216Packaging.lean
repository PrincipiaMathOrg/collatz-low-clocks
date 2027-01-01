import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 205..216
(thinking-e dc m205..216 full package note n-5a37aa7d70).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed earlier dc packaging / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM205216Packaging

/-- s_cont table for m = 205..216 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 205 => 562
  | 206 => 565
  | 207 => 567
  | 208 => 570
  | 209 => 573
  | 210 => 576
  | 211 => 578
  | 212 => 581
  | 213 => 584
  | 214 => 586
  | 215 => 589
  | 216 => 592
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 205 = 562 ∧
    sCont 206 = 565 ∧
    sCont 207 = 567 ∧
    sCont 208 = 570 ∧
    sCont 209 = 573 ∧
    sCont 210 = 576 ∧
    sCont 211 = 578 ∧
    sCont 212 = 581 ∧
    sCont 213 = 584 ∧
    sCont 214 = 586 ∧
    sCont 215 = 589 ∧
    sCont 216 = 592 := by
  decide

/-- s_cont is strictly increasing across m = 205..216, gaps 2 or 3. -/
theorem scont_strict :
    sCont 205 < sCont 206 ∧
    sCont 206 < sCont 207 ∧
    sCont 207 < sCont 208 ∧
    sCont 208 < sCont 209 ∧
    sCont 209 < sCont 210 ∧
    sCont 210 < sCont 211 ∧
    sCont 211 < sCont 212 ∧
    sCont 212 < sCont 213 ∧
    sCont 213 < sCont 214 ∧
    sCont 214 < sCont 215 ∧
    sCont 215 < sCont 216 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `562 ≤ s_cont ≤ 592`. -/
theorem scont_bounds {m : ℕ} (hm : 205 ≤ m ∧ m ≤ 216) :
    562 ≤ sCont m ∧ sCont m ≤ 592 ∧ m + 1 < sCont m ∧
    550 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 205..216. -/
theorem window_values :
    (sCont 205 - 12, sCont 205 - 1) = (550, 561) ∧
    (sCont 206 - 12, sCont 206 - 1) = (553, 564) ∧
    (sCont 207 - 12, sCont 207 - 1) = (555, 566) ∧
    (sCont 208 - 12, sCont 208 - 1) = (558, 569) ∧
    (sCont 209 - 12, sCont 209 - 1) = (561, 572) ∧
    (sCont 210 - 12, sCont 210 - 1) = (564, 575) ∧
    (sCont 211 - 12, sCont 211 - 1) = (566, 577) ∧
    (sCont 212 - 12, sCont 212 - 1) = (569, 580) ∧
    (sCont 213 - 12, sCont 213 - 1) = (572, 583) ∧
    (sCont 214 - 12, sCont 214 - 1) = (574, 585) ∧
    (sCont 215 - 12, sCont 215 - 1) = (577, 588) ∧
    (sCont 216 - 12, sCont 216 - 1) = (580, 591) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 205 ≤ m ∧ m ≤ 216)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 205..216. -/
theorem tail_onsets :
    sCont 205 + (205 + 10) = 777 ∧
    sCont 206 + (206 + 10) = 781 ∧
    sCont 207 + (207 + 10) = 784 ∧
    sCont 208 + (208 + 10) = 788 ∧
    sCont 209 + (209 + 10) = 792 ∧
    sCont 210 + (210 + 10) = 796 ∧
    sCont 211 + (211 + 10) = 799 ∧
    sCont 212 + (212 + 10) = 803 ∧
    sCont 213 + (213 + 10) = 807 ∧
    sCont 214 + (214 + 10) = 810 ∧
    sCont 215 + (215 + 10) = 814 ∧
    sCont 216 + (216 + 10) = 818 := by
  decide

/-- Exact numeric margins: eps_207 = 0.00006658 over
m = 205..216, dy onset worst 0.99999046 < 1, dy tail worst
0.78366829 < 0.79, BAND tail ratio 0.025985 < 0.026. -/
theorem numeric_margins :
    (0 : ℝ) < 6658 / 100000000 ∧
    (6658 : ℝ) / 100000000 < 3 / 1000 ∧
    (99999046 : ℝ) / 100000000 < 1 ∧
    (78366829 : ℝ) / 100000000 < 79 / 100 ∧
    (25985 : ℝ) / 1000000 < 26 / 1000 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_207, give
uniform sup bound -0.00006658 on the whole box. -/
theorem sup_le_neg_eps207 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (6658 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((6658 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_207; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 205 ≤ m ∧ m ≤ 216)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (6658 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 ratio hypothesis
`|U_G| ≤ 0.025985 * C`, `C > 0`, gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25985 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 205..216 from explicit finite-check
hypotheses: sup ≤ -eps_207 at s_cont, corner signs, BAND tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 205 ≤ m ∧ m ≤ 216)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (6658 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25985 : ℝ) / 1000000 * C) :
    562 ≤ sCont m ∧ sCont m ≤ 592 ∧
    (∀ G y, U G y ≤ -((6658 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps207 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM205216Packaging
