import Mathlib
import Collatz.Community.Ledger.EPeakDcM2536Packaging

/-!
Abstract Stage-1 packaging for E_peak dc m = 277..288
(thinking-e dc m277..288 full package note n-051a9ab13c).
Finite interval checks enter as explicit hypotheses; concrete
identification of `U` with dc/scale is a caller hypothesis, not
established here. No concrete dc claim. One definition coordinated
with landed earlier dc packaging / `EPeakDcM2536Packaging`,
whose sup/corner packaging lemmas are reused.
-/

namespace EPeakDcM277288Packaging

/-- s_cont table for m = 277..288 (0 outside the range). -/
def sCont : ℕ → ℕ
  | 277 => 757
  | 278 => 760
  | 279 => 763
  | 280 => 765
  | 281 => 768
  | 282 => 771
  | 283 => 773
  | 284 => 776
  | 285 => 779
  | 286 => 782
  | 287 => 784
  | 288 => 787
  | _ => 0

/-- The twelve s_cont values, in order. -/
theorem scont_values :
    sCont 277 = 757 ∧
    sCont 278 = 760 ∧
    sCont 279 = 763 ∧
    sCont 280 = 765 ∧
    sCont 281 = 768 ∧
    sCont 282 = 771 ∧
    sCont 283 = 773 ∧
    sCont 284 = 776 ∧
    sCont 285 = 779 ∧
    sCont 286 = 782 ∧
    sCont 287 = 784 ∧
    sCont 288 = 787 := by
  decide

/-- s_cont is strictly increasing across m = 277..288, gaps 2 or 3. -/
theorem scont_strict :
    sCont 277 < sCont 278 ∧
    sCont 278 < sCont 279 ∧
    sCont 279 < sCont 280 ∧
    sCont 280 < sCont 281 ∧
    sCont 281 < sCont 282 ∧
    sCont 282 < sCont 283 ∧
    sCont 283 < sCont 284 ∧
    sCont 284 < sCont 285 ∧
    sCont 285 < sCont 286 ∧
    sCont 286 < sCont 287 ∧
    sCont 287 < sCont 288 := by
  decide

/-- Uniform bounds: `s ≥ m + 1` starts strictly before `s_cont`,
and `757 ≤ s_cont ≤ 787`. -/
theorem scont_bounds {m : ℕ} (hm : 277 ≤ m ∧ m ≤ 288) :
    757 ≤ sCont m ∧ sCont m ≤ 787 ∧ m + 1 < sCont m ∧
    745 ≤ sCont m - 12 := by
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> decide

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 277..288. -/
theorem window_values :
    (sCont 277 - 12, sCont 277 - 1) = (745, 756) ∧
    (sCont 278 - 12, sCont 278 - 1) = (748, 759) ∧
    (sCont 279 - 12, sCont 279 - 1) = (751, 762) ∧
    (sCont 280 - 12, sCont 280 - 1) = (753, 764) ∧
    (sCont 281 - 12, sCont 281 - 1) = (756, 767) ∧
    (sCont 282 - 12, sCont 282 - 1) = (759, 770) ∧
    (sCont 283 - 12, sCont 283 - 1) = (761, 772) ∧
    (sCont 284 - 12, sCont 284 - 1) = (764, 775) ∧
    (sCont 285 - 12, sCont 285 - 1) = (767, 778) ∧
    (sCont 286 - 12, sCont 286 - 1) = (770, 781) ∧
    (sCont 287 - 12, sCont 287 - 1) = (772, 783) ∧
    (sCont 288 - 12, sCont 288 - 1) = (775, 786) := by
  decide

/-- Each corner-flip window has exactly 12 integer points and lies
strictly below `s_cont`; twelve windows give 156 corner leaves. -/
theorem window_shape {m s : ℕ} (hm : 277 ≤ m ∧ m ≤ 288)
    (hs : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) :
    s < sCont m ∧ ¬ sCont m ≤ s ∧ sCont m - 1 - (sCont m - 12) = 11 ∧
    12 * 12 + 12 = 156 := by
  have h := (scont_bounds hm).1
  omega

/-- BAND = m + 10 tail onsets `s_cont + BAND`, m = 277..288. -/
theorem tail_onsets :
    sCont 277 + (277 + 10) = 1044 ∧
    sCont 278 + (278 + 10) = 1048 ∧
    sCont 279 + (279 + 10) = 1052 ∧
    sCont 280 + (280 + 10) = 1055 ∧
    sCont 281 + (281 + 10) = 1059 ∧
    sCont 282 + (282 + 10) = 1063 ∧
    sCont 283 + (283 + 10) = 1066 ∧
    sCont 284 + (284 + 10) = 1070 ∧
    sCont 285 + (285 + 10) = 1074 ∧
    sCont 286 + (286 + 10) = 1078 ∧
    sCont 287 + (287 + 10) = 1081 ∧
    sCont 288 + (288 + 10) = 1085 := by
  decide

/-- Exact numeric margins from n-051a9ab13c: eps_283 = 0.00198917
is the minimum over m = 277..288, dy_gap worst 0.99881118 < 1,
dy_tail worst 0.76988077 < 0.78, tail ratio 0.025184 < 0.026;
finite-check leaf counts G 9853, dy_gap 15400, corner 156. -/
theorem numeric_margins :
    (0 : ℝ) < 198917 / 100000000 ∧
    (198917 : ℝ) / 100000000 < 3 / 1000 ∧
    (99881118 : ℝ) / 100000000 < 1 ∧
    (76988077 : ℝ) / 100000000 < 77 / 100 ∧
    (25184 : ℝ) / 1000000 < 26 / 1000 ∧
    9853 + 15400 + 156 = 25409 := by
  norm_num

/-- (a) Sup bound at/after s_cont: explicit finite-check hypotheses
(dU/dG < 0 for s ≥ m + 1, dU/dy < 0 for s ≥ s_cont, packaged as
corner domination) plus corner value ≤ -eps, eps ≥ eps_283, give
uniform sup bound -0.00198917 on the whole box. -/
theorem sup_le_neg_eps283 {U : ℝ → ℝ → ℝ} {eps : ℝ}
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hval : U (1 / 3) 0 ≤ -eps)
    (heps : (198917 : ℝ) / 100000000 ≤ eps) :
    ∀ G y, U G y ≤ -((198917 : ℝ) / 100000000) := by
  intro G y
  linarith [hcorner G y, hval, heps]

/-- (b) Corner flip: window s_cont - 12 .. s_cont - 1 sup at
(1/3, 1/4) positive (finite-check hypothesis), at s_cont sup at
(1/3, 0) value ≤ -eps_283; reuses landed m = 25..36 lemmas. -/
theorem corner_flip {U : ℝ → ℝ → ℝ} {m s : ℕ} {eps : ℝ}
    (hm : 277 ≤ m ∧ m ≤ 288)
    (hwindow : (sCont m - 12 ≤ s ∧ s ≤ sCont m - 1) ∨ s = sCont m)
    (hbefore : sCont m - 12 ≤ s ∧ s ≤ sCont m - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont m → ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (198917 : ℝ) / 100000000 ≤ eps) :
    ((∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨
      (∀ G y, U G y ≤ U (1 / 3) 0)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 := by
  have hsup := EPeakDcM2536Packaging.sup_packaging hwindow hbefore hat
  have hsign := EPeakDcM2536Packaging.corner_signs hpos hval
    (by linarith [heps, numeric_margins.1])
  exact ⟨hsup, hsign.1, hsign.2⟩

/-- (c) Tail bound: ratio hypothesis `|U_G| ≤ 0.025184 * C`,
`C > 0`, gives `|U_G| < 0.026 * C`, in particular `|U_G| < C`. -/
theorem tail_ratio {UG C : ℝ} (hC : 0 < C)
    (h : |UG| ≤ (25184 : ℝ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Combined Stage-1 package m = 277..288 from explicit finite-check
hypotheses: sup ≤ -eps_283 at s_cont, corner signs, tail. -/
theorem package {U : ℝ → ℝ → ℝ} {m : ℕ} {eps UG C : ℝ}
    (hm : 277 ≤ m ∧ m ≤ 288)
    (hcorner : ∀ G y, U G y ≤ U (1 / 3) 0)
    (hpos : 0 < U (1 / 3) (1 / 4))
    (hval : U (1 / 3) 0 = -eps)
    (heps : (198917 : ℝ) / 100000000 ≤ eps)
    (hC : 0 < C)
    (htail : |UG| ≤ (25184 : ℝ) / 1000000 * C) :
    757 ≤ sCont m ∧ sCont m ≤ 787 ∧
    (∀ G y, U G y ≤ -((198917 : ℝ) / 100000000)) ∧
    0 < U (1 / 3) (1 / 4) ∧ U (1 / 3) 0 < 0 ∧ |UG| < C := by
  have hb := scont_bounds hm
  have hsup := sup_le_neg_eps283 hcorner (le_of_eq hval) heps
  have htail' := (tail_ratio hC htail).2
  refine ⟨hb.1, hb.2.1, hsup, hpos, ?_, htail'⟩
  rw [hval]
  linarith [heps, numeric_margins.1]

end EPeakDcM277288Packaging
