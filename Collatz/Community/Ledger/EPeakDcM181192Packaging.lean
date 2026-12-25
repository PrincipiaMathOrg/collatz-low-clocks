import Mathlib

/-!
E_peak `dc` m181..192 corner/eps/dy packaging (abstract).
Source part `lean-758837a47014`, note `n-79c005a18f`
(exact scripts there; finite-check bounds explicit
hypotheses, concrete `dc` identification caller hypothesis).
`s_cont` m181..192:
`497,500,502,505,508,511,513,516,519,521,524,527`.
Derivative signs + finite corner bound give `sup ≤ -eps_m`;
`eps183 = 0.00077816` stated range minimum. Corner flip
`s_cont-12 .. s_cont-1`. Finite data: G leaves 6731,
tailR ≤ 0.025688, dy_gap leaves 15552 worst 0.99996769
at m183, dy_tail worst 0.77856530, corner 156.
Exclusion: conditional, no `sup > -eps_m` / nonnegative
shape at s≥s_cont(m), m181..192. Q(B)/ChartAsk bridge
and both open Collatz steps remain unproved.
-/

namespace CollatzConjecture.EPeakDcM181192Packaging

def sCont : ℕ → ℕ
  | 181 => 497 | 182 => 500 | 183 => 502 | 184 => 505
  | 185 => 508 | 186 => 511 | 187 => 513 | 188 => 516
  | 189 => 519 | 190 => 521 | 191 => 524 | 192 => 527
  | _ => 0

theorem sCont_table :
    sCont 181 = 497 ∧ sCont 182 = 500 ∧ sCont 183 = 502 ∧
    sCont 184 = 505 ∧ sCont 185 = 508 ∧ sCont 186 = 511 ∧
    sCont 187 = 513 ∧ sCont 188 = 516 ∧ sCont 189 = 519 ∧
    sCont 190 = 521 ∧ sCont 191 = 524 ∧ sCont 192 = 527 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sCont_bounds {m : ℕ} (h1 : 181 ≤ m) (h2 : m ≤ 192) :
    497 ≤ sCont m ∧ sCont m ≤ 527 := by
  interval_cases m <;> simp [sCont]

theorem sCont_increment {m : ℕ} (h1 : 181 ≤ m) (h2 : m ≤ 191) :
    sCont (m + 1) = sCont m + 2 ∨ sCont (m + 1) = sCont m + 3 := by
  interval_cases m <;> simp [sCont]

theorem sCont_gt_m {m : ℕ} (h1 : 181 ≤ m) (h2 : m ≤ 192) :
    m + 1 ≤ sCont m := by
  interval_cases m <;> simp [sCont]

theorem corner_window {m s : ℕ} (h1 : 181 ≤ m) (h2 : m ≤ 192)
    (hs1 : sCont m - 12 ≤ s) (hs2 : s ≤ sCont m - 1) :
    s < sCont m ∧ sCont m - 12 ≤ sCont m - 1 := by
  have h := sCont_bounds h1 h2
  omega

theorem eps183_exact : (77816 : ℚ) / 100000000 = 9727 / 12500000 ∧
    (0 : ℚ) < 9727 / 12500000 := by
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
    (25688 : ℚ) / 1000000 < 26 / 1000 ∧
    (99996769 : ℚ) / 100000000 < 1 ∧
    (77856530 : ℚ) / 100000000 < 78 / 100 ∧
    6731 + 15552 + 156 = 22439 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end CollatzConjecture.EPeakDcM181192Packaging
