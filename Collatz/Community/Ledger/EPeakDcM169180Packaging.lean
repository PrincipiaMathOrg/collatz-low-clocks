import Mathlib

/-!
E_peak `dc` m169..180 corner/eps/dy packaging (abstract).
Source part `lean-48ba6eda49bb`, note `n-e074150424`
(exact scripts there; finite-check bounds explicit
hypotheses, concrete `dc` identification caller hypothesis).
`s_cont` m169..180:
`465,467,470,473,475,478,481,484,486,489,492,494`.
Derivative signs + finite corner bound give `sup ≤ -eps_m`;
`eps173 = 0.00311315` stated range minimum. Corner flip
`s_cont-12 .. s_cont-1`. Finite data: G leaves 6342,
tailR ≤ 0.024717, dy_gap leaves 15384 worst 0.99853119
at m173, dy_tail worst 0.76182033, corner 156.
Exclusion: conditional, no `sup > -eps_m` / nonnegative
shape at s≥s_cont(m), m169..180. Q(B)/ChartAsk bridge
and both open Collatz steps remain unproved.
-/

namespace CollatzConjecture.EPeakDcM169180Packaging

def sCont : ℕ → ℕ
  | 169 => 465 | 170 => 467 | 171 => 470 | 172 => 473
  | 173 => 475 | 174 => 478 | 175 => 481 | 176 => 484
  | 177 => 486 | 178 => 489 | 179 => 492 | 180 => 494
  | _ => 0

theorem sCont_table :
    sCont 169 = 465 ∧ sCont 170 = 467 ∧ sCont 171 = 470 ∧
    sCont 172 = 473 ∧ sCont 173 = 475 ∧ sCont 174 = 478 ∧
    sCont 175 = 481 ∧ sCont 176 = 484 ∧ sCont 177 = 486 ∧
    sCont 178 = 489 ∧ sCont 179 = 492 ∧ sCont 180 = 494 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sCont_bounds {m : ℕ} (h1 : 169 ≤ m) (h2 : m ≤ 180) :
    465 ≤ sCont m ∧ sCont m ≤ 494 := by
  interval_cases m <;> simp [sCont]

theorem sCont_increment {m : ℕ} (h1 : 169 ≤ m) (h2 : m ≤ 179) :
    sCont (m + 1) = sCont m + 2 ∨ sCont (m + 1) = sCont m + 3 := by
  interval_cases m <;> simp [sCont]

theorem sCont_gt_m {m : ℕ} (h1 : 169 ≤ m) (h2 : m ≤ 180) :
    m + 1 ≤ sCont m := by
  interval_cases m <;> simp [sCont]

theorem corner_window {m s : ℕ} (h1 : 169 ≤ m) (h2 : m ≤ 180)
    (hs1 : sCont m - 12 ≤ s) (hs2 : s ≤ sCont m - 1) :
    s < sCont m ∧ sCont m - 12 ≤ sCont m - 1 := by
  have h := sCont_bounds h1 h2
  omega

theorem eps173_exact : (311315 : ℚ) / 100000000 = 62263 / 20000000 ∧
    (0 : ℚ) < 62263 / 20000000 := by
  constructor <;> norm_num

theorem no_sup_above_neg_eps {sup eps : ℝ} (heps : 0 < eps)
    (hbound : sup ≤ -eps) : sup < 0 ∧ ¬ 0 ≤ sup := by
  constructor <;> linarith

theorem sup_neg_past_onset {sup eps : ℝ} {s m : ℕ}
    (heps : 0 < eps) (hs : sCont m ≤ s)
    (hderiv : sCont m ≤ s → sup ≤ -eps) :
    sup ≤ -eps ∧ sup < 0 := by
  have h := hderiv hs
  exact ⟨h, by linarith⟩

theorem finite_check_constants :
    (24717 : ℚ) / 1000000 < 25 / 1000 ∧
    (99853119 : ℚ) / 100000000 < 1 ∧
    (76182033 : ℚ) / 100000000 < 77 / 100 ∧
    6342 + 15384 + 156 = 21882 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end CollatzConjecture.EPeakDcM169180Packaging
