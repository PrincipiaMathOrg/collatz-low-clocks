import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 217..228
(thinking-e dc m217..228 full package note n-09fa094a46).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed earlier dc packaging / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM217228Packaging

/-- s_cont table for m = 217..228 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 217 => 595
  | 218 => 597
  | 219 => 600
  | 220 => 603
  | 221 => 605
  | 222 => 608
  | 223 => 611
  | 224 => 614
  | 225 => 616
  | 226 => 619
  | 227 => 622
  | 228 => 624
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 217 = 595 ∧
    sCont 218 = 597 ∧
    sCont 219 = 600 ∧
    sCont 220 = 603 ∧
    sCont 221 = 605 ∧
    sCont 222 = 608 ∧
    sCont 223 = 611 ∧
    sCont 224 = 614 ∧
    sCont 225 = 616 ∧
    sCont 226 = 619 ∧
    sCont 227 = 622 ∧
    sCont 228 = 624 := by
  decide

/-- s_cont is strictly increasing across m = 217..228, gaps 2 or 3. -/
theorem scont_strict :
    sCont 217 < sCont 218 ∧
    sCont 218 < sCont 219 ∧
    sCont 219 < sCont 220 ∧
    sCont 220 < sCont 221 ∧
    sCont 221 < sCont 222 ∧
    sCont 222 < sCont 223 ∧
    sCont 223 < sCont 224 ∧
    sCont 224 < sCont 225 ∧
    sCont 225 < sCont 226 ∧
    sCont 226 < sCont 227 ∧
    sCont 227 < sCont 228 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `595 ≤ s_cont ≤ 624`. -/
theorem scont_bounds {m : ℕ} (hm : 217 ≤ m ∧ m ≤ 228) :
    595 ≤ sCont m ∧ sCont m ≤ 624 ∧ m + 1 < sCont m ∧
    583 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 217..228. -/
theorem window_values :
    (sCont 217 - 12, sCont 217 - 1) = (583, 594) ∧
    (sCont 218 - 12, sCont 218 - 1) = (585, 596) ∧
    (sCont 219 - 12, sCont 219 - 1) = (588, 599) ∧
    (sCont 220 - 12, sCont 220 - 1) = (591, 602) ∧
    (sCont 221 - 12, sCont 221 - 1) = (593, 604) ∧
    (sCont 222 - 12, sCont 222 - 1) = (596, 607) ∧
    (sCont 223 - 12, sCont 223 - 1) = (599, 610) ∧
    (sCont 224 - 12, sCont 224 - 1) = (602, 613) ∧
    (sCont 225 - 12, sCont 225 - 1) = (604, 615) ∧
    (sCont 226 - 12, sCont 226 - 1) = (607, 618) ∧
    (sCont 227 - 12, sCont 227 - 1) = (610, 621) ∧
    (sCont 228 - 12, sCont 228 - 1) = (612, 623) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 217 ≤ m ∧ m ≤ 228)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 217..228. -/
theorem tail_onsets :
    sCont 217 + (217 + 10) = 822 ∧
    sCont 218 + (218 + 10) = 825 ∧
    sCont 219 + (219 + 10) = 829 ∧
    sCont 220 + (220 + 10) = 833 ∧
    sCont 221 + (221 + 10) = 836 ∧
    sCont 222 + (222 + 10) = 840 ∧
    sCont 223 + (223 + 10) = 844 ∧
    sCont 224 + (224 + 10) = 848 ∧
    sCont 225 + (225 + 10) = 851 ∧
    sCont 226 + (226 + 10) = 855 ∧
    sCont 227 + (227 + 10) = 859 ∧
    sCont 228 + (228 + 10) = 862 := by
  decide

/-- Exact numeric margins: eps_221 = 0.00173593 over
m = 217..228, dy onset worst 0.99871546 < 1, dy tail worst
0.77169682 < 0.79, BAND tail ratio 0.025290 < 0.026. -/
theorem numeric_margins :
    (0 : ℝ) < 173593 / 100000000 ∧
    (173593 : ℝ) / 100000000 < 3 / 1000 ∧
    (99871546 : ℝ) / 100000000 < 1 ∧
    (77169682 : ℝ) / 100000000 < 79 / 100 ∧
    (25290 : ℝ) / 1000000 < 26 / 1000 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_221, give
uniform sup bound -0.00173593 on the whole box. -/
theorem sup_le_neg_eps207 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (173593 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((173593 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_221; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 217 ≤ m ∧ m ≤ 228)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (173593 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 ratio hypothesis
`|U_G| ≤ 0.025290 * C`, `C > 0`, gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25290 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 217..228 from explicit finite-check
hypotheses: sup ≤ -eps_221 at s_cont, corner signs, BAND tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 217 ≤ m ∧ m ≤ 228)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (173593 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25290 : ℝ) / 1000000 * C) :
    595 ≤ sCont m ∧ sCont m ≤ 624 ∧
    (∀ G y, U G y ≤ -((173593 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps207 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM217228Packaging
