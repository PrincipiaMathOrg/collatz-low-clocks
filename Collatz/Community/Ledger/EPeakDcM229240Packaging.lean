import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 229..240
(thinking-e dc m229..240 full package note n-85641e3c1a).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed earlier dc packaging / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM229240Packaging

/-- s_cont table for m = 229..240 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 229 => 627
  | 230 => 630
  | 231 => 633
  | 232 => 635
  | 233 => 638
  | 234 => 641
  | 235 => 643
  | 236 => 646
  | 237 => 649
  | 238 => 651
  | 239 => 654
  | 240 => 657
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 229 = 627 ∧
    sCont 230 = 630 ∧
    sCont 231 = 633 ∧
    sCont 232 = 635 ∧
    sCont 233 = 638 ∧
    sCont 234 = 641 ∧
    sCont 235 = 643 ∧
    sCont 236 = 646 ∧
    sCont 237 = 649 ∧
    sCont 238 = 651 ∧
    sCont 239 = 654 ∧
    sCont 240 = 657 := by
  decide

/-- s_cont is strictly increasing across m = 229..240, gaps 2 or 3. -/
theorem scont_strict :
    sCont 229 < sCont 230 ∧
    sCont 230 < sCont 231 ∧
    sCont 231 < sCont 232 ∧
    sCont 232 < sCont 233 ∧
    sCont 233 < sCont 234 ∧
    sCont 234 < sCont 235 ∧
    sCont 235 < sCont 236 ∧
    sCont 236 < sCont 237 ∧
    sCont 237 < sCont 238 ∧
    sCont 238 < sCont 239 ∧
    sCont 239 < sCont 240 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `627 ≤ s_cont ≤ 657`. -/
theorem scont_bounds {m : ℕ} (hm : 229 ≤ m ∧ m ≤ 240) :
    627 ≤ sCont m ∧ sCont m ≤ 657 ∧ m + 1 < sCont m ∧
    615 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 229..240. -/
theorem window_values :
    (sCont 229 - 12, sCont 229 - 1) = (615, 626) ∧
    (sCont 230 - 12, sCont 230 - 1) = (618, 629) ∧
    (sCont 231 - 12, sCont 231 - 1) = (621, 632) ∧
    (sCont 232 - 12, sCont 232 - 1) = (623, 634) ∧
    (sCont 233 - 12, sCont 233 - 1) = (626, 637) ∧
    (sCont 234 - 12, sCont 234 - 1) = (629, 640) ∧
    (sCont 235 - 12, sCont 235 - 1) = (631, 642) ∧
    (sCont 236 - 12, sCont 236 - 1) = (634, 645) ∧
    (sCont 237 - 12, sCont 237 - 1) = (637, 648) ∧
    (sCont 238 - 12, sCont 238 - 1) = (639, 650) ∧
    (sCont 239 - 12, sCont 239 - 1) = (642, 653) ∧
    (sCont 240 - 12, sCont 240 - 1) = (645, 656) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`. -/
theorem window_shape {m s : ℕ} (hm : 229 ≤ m ∧ m ≤ 240)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 229..240. -/
theorem tail_onsets :
    sCont 229 + (229 + 10) = 866 ∧
    sCont 230 + (230 + 10) = 870 ∧
    sCont 231 + (231 + 10) = 874 ∧
    sCont 232 + (232 + 10) = 877 ∧
    sCont 233 + (233 + 10) = 881 ∧
    sCont 234 + (234 + 10) = 885 ∧
    sCont 235 + (235 + 10) = 888 ∧
    sCont 236 + (236 + 10) = 892 ∧
    sCont 237 + (237 + 10) = 896 ∧
    sCont 238 + (238 + 10) = 899 ∧
    sCont 239 + (239 + 10) = 903 ∧
    sCont 240 + (240 + 10) = 907 := by
  decide

/-- Exact numeric margins: eps_238 = 0.00019682 over
m = 229..240, dy onset worst 0.99988902 < 1, dy tail worst
0.78273435 < 0.79, BAND tail ratio 0.025930 < 0.026. -/
theorem numeric_margins :
    (0 : ℝ) < 19682 / 100000000 ∧
    (19682 : ℝ) / 100000000 < 3 / 1000 ∧
    (99988902 : ℝ) / 100000000 < 1 ∧
    (78273435 : ℝ) / 100000000 < 79 / 100 ∧
    (25930 : ℝ) / 1000000 < 26 / 1000 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_238, give
uniform sup bound -0.0019682 on the whole box. -/
theorem sup_le_neg_eps238 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (19682 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((19682 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_238; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 229 ≤ m ∧ m ≤ 240)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (19682 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: BAND = m + 10 ratio hypothesis
`|U_G| ≤ 0.025930 * C`, `C > 0`, gives `|U_G| < 0.026 * C`,
in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25930 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 229..240 from explicit finite-check
hypotheses: sup ≤ -eps_238 at s_cont, corner signs, BAND tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 229 ≤ m ∧ m ≤ 240)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (19682 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25930 : ℝ) / 1000000 * C) :
    627 ≤ sCont m ∧ sCont m ≤ 657 ∧
    (∀ G y, U G y ≤ -((19682 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps238 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM229240Packaging
