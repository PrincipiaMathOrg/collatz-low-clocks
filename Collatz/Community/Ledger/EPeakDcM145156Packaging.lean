import Mathlib

/-!
E_peak `dc` m145..156 corner/eps/dy packaging (abstract).
Source part `lean-893523845ccb`, note `n-9c25f5cf93`
(exact scripts there; finite-check bounds explicit
hypotheses, concrete `dc` identification caller hypothesis).
`s_cont` m145..156:
`400,402,405,408,410,413,416,418,421,424,427,429`.
Derivative signs + finite corner bound give `sup ≤ -eps_m`;
`eps152 = 0.00064915` stated range minimum. Corner flip
`s_cont-12 .. s_cont-1`. Finite data: G leaves 5561,
tailR ≤ 0.025742, dy_gap leaves 15544 worst 0.99998523
at m152, dy_tail worst 0.77949053, corner 156.
Exclusion: conditional, no `sup > -eps_m` / nonnegative
shape at s≥s_cont(m), m145..156. Q(B)/ChartAsk bridge
and both open Collatz steps remain unproved.
-/

namespace CollatzConjecture.EPeakDcM145156Packaging

def sCont : ℕ → ℕ
  | 145 => 400 | 146 => 402 | 147 => 405 | 148 => 408
  | 149 => 410 | 150 => 413 | 151 => 416 | 152 => 418
  | 153 => 421 | 154 => 424 | 155 => 427 | 156 => 429
  | _ => 0

theorem sCont_table :
    sCont 145 = 400 ∧ sCont 146 = 402 ∧ sCont 147 = 405 ∧
    sCont 148 = 408 ∧ sCont 149 = 410 ∧ sCont 150 = 413 ∧
    sCont 151 = 416 ∧ sCont 152 = 418 ∧ sCont 153 = 421 ∧
    sCont 154 = 424 ∧ sCont 155 = 427 ∧ sCont 156 = 429 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sCont_bounds {m : ℕ} (h1 : 145 ≤ m) (h2 : m ≤ 156) :
    400 ≤ sCont m ∧ sCont m ≤ 429 := by
  interval_cases m <;> simp [sCont]

theorem sCont_increment {m : ℕ} (h1 : 145 ≤ m) (h2 : m ≤ 155) :
    sCont (m + 1) = sCont m + 2 ∨ sCont (m + 1) = sCont m + 3 := by
  interval_cases m <;> simp [sCont]

theorem sCont_gt_m {m : ℕ} (h1 : 145 ≤ m) (h2 : m ≤ 156) :
    m + 1 ≤ sCont m := by
  interval_cases m <;> simp [sCont]

theorem corner_window {m s : ℕ} (h1 : 145 ≤ m) (h2 : m ≤ 156)
    (hs1 : sCont m - 12 ≤ s) (hs2 : s ≤ sCont m - 1) :
    s < sCont m ∧ sCont m - 12 ≤ sCont m - 1 := by
  have h := sCont_bounds h1 h2
  omega

theorem eps152_exact : (64915 : ℚ) / 100000000 = 12983 / 20000000 ∧
    (0 : ℚ) < 12983 / 20000000 := by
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
    (25742 : ℚ) / 1000000 < 26 / 1000 ∧
    (99998523 : ℚ) / 100000000 < 1 ∧
    (77949053 : ℚ) / 100000000 < 78 / 100 ∧
    5561 + 15544 + 156 = 21261 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end CollatzConjecture.EPeakDcM145156Packaging
