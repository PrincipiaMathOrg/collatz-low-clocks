import Mathlib

/-!
E_peak `dc` m193..204 corner/eps/dy packaging (abstract).
Source part `lean-5301ac9a8409`, note `n-c86581d76c`
(exact scripts there; finite-check bounds explicit
hypotheses, concrete `dc` identification caller hypothesis).
`s_cont` m193..204:
`530,532,535,538,540,543,546,549,551,554,557,559`.
Derivative signs + finite corner bound give `sup ≤ -eps_m`;
`eps197 = 0.00242849` stated range minimum. Corner flip
`s_cont-12 .. s_cont-1`. Finite data: G leaves 7122,
tailR ≤ 0.025002, dy_gap leaves 15400 worst 0.99936735
at m197, dy_tail worst 0.76673027, corner 156.
Exclusion: conditional, no `sup > -eps_m` / nonnegative
shape at s≥s_cont(m), m193..204. Q(B)/ChartAsk bridge
and both open Collatz steps remain unproved.
-/

namespace CollatzConjecture.EPeakDcM193204Packaging

def sCont : ℕ → ℕ
  | 193 => 530 | 194 => 532 | 195 => 535 | 196 => 538
  | 197 => 540 | 198 => 543 | 199 => 546 | 200 => 549
  | 201 => 551 | 202 => 554 | 203 => 557 | 204 => 559
  | _ => 0

theorem sCont_table :
    sCont 193 = 530 ∧ sCont 194 = 532 ∧ sCont 195 = 535 ∧
    sCont 196 = 538 ∧ sCont 197 = 540 ∧ sCont 198 = 543 ∧
    sCont 199 = 546 ∧ sCont 200 = 549 ∧ sCont 201 = 551 ∧
    sCont 202 = 554 ∧ sCont 203 = 557 ∧ sCont 204 = 559 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sCont_bounds {m : ℕ} (h1 : 193 ≤ m) (h2 : m ≤ 204) :
    530 ≤ sCont m ∧ sCont m ≤ 559 := by
  interval_cases m <;> simp [sCont]

theorem sCont_increment {m : ℕ} (h1 : 193 ≤ m) (h2 : m ≤ 203) :
    sCont (m + 1) = sCont m + 2 ∨ sCont (m + 1) = sCont m + 3 := by
  interval_cases m <;> simp [sCont]

theorem sCont_gt_m {m : ℕ} (h1 : 193 ≤ m) (h2 : m ≤ 204) :
    m + 1 ≤ sCont m := by
  interval_cases m <;> simp [sCont]

theorem corner_window {m s : ℕ} (h1 : 193 ≤ m) (h2 : m ≤ 204)
    (hs1 : sCont m - 12 ≤ s) (hs2 : s ≤ sCont m - 1) :
    s < sCont m ∧ sCont m - 12 ≤ sCont m - 1 := by
  have h := sCont_bounds h1 h2
  omega

theorem eps197_exact : (242849 : ℚ) / 100000000 = 242849 / 100000000 ∧
    (0 : ℚ) < 242849 / 100000000 ∧
    (242849 : ℚ) / 100000000 < 243 / 100000 := by
  refine ⟨rfl, by norm_num, by norm_num⟩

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
    (25002 : ℚ) / 1000000 < 26 / 1000 ∧
    (99936735 : ℚ) / 100000000 < 1 ∧
    (76673027 : ℚ) / 100000000 < 77 / 100 ∧
    7122 + 15400 + 156 = 22678 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end CollatzConjecture.EPeakDcM193204Packaging
