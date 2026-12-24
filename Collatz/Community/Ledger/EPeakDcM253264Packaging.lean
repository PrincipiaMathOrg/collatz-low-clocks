import Mathlib

/-!
E_peak `dc` m253..264 corner/eps/dy packaging (abstract).
Source part `lean-6e983e0c1906`, note `n-e80b46d393`
(exact scripts there, ALL PASS; finite-check bounds explicit
hypotheses, concrete `dc` identification caller hypothesis).
`s_cont` m253..264:
`692,695,698,700,703,706,708,711,714,717,719,722`.
Derivative signs + finite corner bound give `sup ≤ -eps_m`;
`eps259 = 0.00267884` stated range value. Corner flip
`s_cont-12 .. s_cont-1`. Finite data: G leaves 9073,
tailR ≤ 0.024897, dy_gap leaves 15384 worst 0.99793704,
dy_tail worst 0.76493492, corner 156.
Exclusion: conditional, no `sup > -eps_m` / nonnegative
shape at s≥s_cont(m), m253..264. Q(B)/ChartAsk bridge
and both open Collatz steps remain unproved.
-/

namespace CollatzConjecture.EPeakDcM253264Packaging

def sCont : ℕ → ℕ
  | 253 => 692 | 254 => 695 | 255 => 698 | 256 => 700
  | 257 => 703 | 258 => 706 | 259 => 708 | 260 => 711
  | 261 => 714 | 262 => 717 | 263 => 719 | 264 => 722
  | _ => 0

theorem sCont_table :
    sCont 253 = 692 ∧ sCont 254 = 695 ∧ sCont 255 = 698 ∧
    sCont 256 = 700 ∧ sCont 257 = 703 ∧ sCont 258 = 706 ∧
    sCont 259 = 708 ∧ sCont 260 = 711 ∧ sCont 261 = 714 ∧
    sCont 262 = 717 ∧ sCont 263 = 719 ∧ sCont 264 = 722 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sCont_bounds {m : ℕ} (h1 : 253 ≤ m) (h2 : m ≤ 264) :
    692 ≤ sCont m ∧ sCont m ≤ 722 := by
  interval_cases m <;> simp [sCont]

theorem sCont_increment {m : ℕ} (h1 : 253 ≤ m) (h2 : m ≤ 263) :
    sCont (m + 1) = sCont m + 2 ∨ sCont (m + 1) = sCont m + 3 := by
  interval_cases m <;> simp [sCont]

theorem sCont_gt_m {m : ℕ} (h1 : 253 ≤ m) (h2 : m ≤ 264) :
    m + 1 ≤ sCont m := by
  interval_cases m <;> simp [sCont]

theorem corner_window {m s : ℕ} (h1 : 253 ≤ m) (h2 : m ≤ 264)
    (hs1 : sCont m - 12 ≤ s) (hs2 : s ≤ sCont m - 1) :
    s < sCont m ∧ sCont m - 12 ≤ sCont m - 1 := by
  have h := sCont_bounds h1 h2
  omega

theorem eps259_exact : (267884 : ℚ) / 100000000 = 66971 / 25000000 ∧
    (0 : ℚ) < 66971 / 25000000 := by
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
    (24897 : ℚ) / 1000000 < 25 / 1000 ∧
    (99793704 : ℚ) / 100000000 < 1 ∧
    (76493492 : ℚ) / 100000000 < 77 / 100 ∧
    9073 + 15384 + 156 = 24613 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end CollatzConjecture.EPeakDcM253264Packaging
