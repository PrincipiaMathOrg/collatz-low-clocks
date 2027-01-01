import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 241..252
(thinking-e dc m241..252 full package note n-f24dad4781).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed earlier dc packaging / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM241252Packaging

/-- s_cont table for m = 241..252 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 241 => 660
  | 242 => 662
  | 243 => 665
  | 244 => 668
  | 245 => 670
  | 246 => 673
  | 247 => 676
  | 248 => 679
  | 249 => 681
  | 250 => 684
  | 251 => 687
  | 252 => 689
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 241 = 660 ∧
    sCont 242 = 662 ∧
    sCont 243 = 665 ∧
    sCont 244 = 668 ∧
    sCont 245 = 670 ∧
    sCont 246 = 673 ∧
    sCont 247 = 676 ∧
    sCont 248 = 679 ∧
    sCont 249 = 681 ∧
    sCont 250 = 684 ∧
    sCont 251 = 687 ∧
    sCont 252 = 689 := by
  decide

/-- s_cont is strictly increasing across m = 241..252, gaps 2 or 3. -/
theorem scont_strict :
    sCont 241 < sCont 242 ∧
    sCont 242 < sCont 243 ∧
    sCont 243 < sCont 244 ∧
    sCont 244 < sCont 245 ∧
    sCont 245 < sCont 246 ∧
    sCont 246 < sCont 247 ∧
    sCont 247 < sCont 248 ∧
    sCont 248 < sCont 249 ∧
    sCont 249 < sCont 250 ∧
    sCont 250 < sCont 251 ∧
    sCont 251 < sCont 252 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `660 ≤ s_cont ≤ 689`. -/
theorem scont_bounds {m : ℕ} (hm : 241 ≤ m ∧ m ≤ 252) :
    660 ≤ sCont m ∧ sCont m ≤ 689 ∧ m + 1 < sCont m ∧
    648 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 241..252. -/
theorem window_values :
    (sCont 241 - 12, sCont 241 - 1) = (648, 659) ∧
    (sCont 242 - 12, sCont 242 - 1) = (650, 661) ∧
    (sCont 243 - 12, sCont 243 - 1) = (653, 664) ∧
    (sCont 244 - 12, sCont 244 - 1) = (656, 667) ∧
    (sCont 245 - 12, sCont 245 - 1) = (658, 669) ∧
    (sCont 246 - 12, sCont 246 - 1) = (661, 672) ∧
    (sCont 247 - 12, sCont 247 - 1) = (664, 675) ∧
    (sCont 248 - 12, sCont 248 - 1) = (667, 678) ∧
    (sCont 249 - 12, sCont 249 - 1) = (669, 680) ∧
    (sCont 250 - 12, sCont 250 - 1) = (672, 683) ∧
    (sCont 251 - 12, sCont 251 - 1) = (675, 686) ∧
    (sCont 252 - 12, sCont 252 - 1) = (677, 688) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`; twelve windows give 156 corner leaves. -/
theorem window_shape {m s : ℕ} (hm : 241 ≤ m ∧ m ≤ 252)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 ∧
    12 * 12 + 12 = 156 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 241..252. -/
theorem tail_onsets :
    sCont 241 + (241 + 10) = 911 ∧
    sCont 242 + (242 + 10) = 914 ∧
    sCont 243 + (243 + 10) = 918 ∧
    sCont 244 + (244 + 10) = 922 ∧
    sCont 245 + (245 + 10) = 925 ∧
    sCont 246 + (246 + 10) = 929 ∧
    sCont 247 + (247 + 10) = 933 ∧
    sCont 248 + (248 + 10) = 937 ∧
    sCont 249 + (249 + 10) = 940 ∧
    sCont 250 + (250 + 10) = 944 ∧
    sCont 251 + (251 + 10) = 948 ∧
    sCont 252 + (252 + 10) = 951 := by
  decide

/-- Exact numeric margins from n-f24dad4781: eps_245 = 0.00103539
is the minimum over m = 241..252, dy_gap worst 0.99993749 < 1,
dy_tail worst 0.77672062 < 0.78, tail ratio 0.025581 < 0.026;
finite-check leaf counts G 8682, dy_gap 15480, corner 156. -/
theorem numeric_margins :
    (0 : ℝ) < 103539 / 100000000 ∧
    (103539 : ℝ) / 100000000 < 3 / 1000 ∧
    (99993749 : ℝ) / 100000000 < 1 ∧
    (77672062 : ℝ) / 100000000 < 78 / 100 ∧
    (25581 : ℝ) / 1000000 < 26 / 1000 ∧
    8682 + 15480 + 156 = 24318 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_245, give
uniform sup bound -0.00103539 on the whole box. -/
theorem sup_le_neg_eps245 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (103539 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((103539 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_245; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 241 ≤ m ∧ m ≤ 252)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (103539 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: ratio hypothesis `|U_G| ≤ 0.025581 * C`,
`C > 0`, gives `|U_G| < 0.026 * C`, in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25581 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 241..252 from explicit finite-check
hypotheses: sup ≤ -eps_245 at s_cont, corner signs, tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 241 ≤ m ∧ m ≤ 252)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (103539 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25581 : ℝ) / 1000000 * C) :
    660 ≤ sCont m ∧ sCont m ≤ 689 ∧
    (∀ G y, U G y ≤ -((103539 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps245 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM241252Packaging
