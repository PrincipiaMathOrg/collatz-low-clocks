import Mathlib

/-!
E_peak `dc` m121..132 corner/eps/dy packaging (abstract).

Source part `lean-14ab6ad2968c`, notes `n-1494a14eda`,
`n-ca2ae8bc42` (exact scripts there; finite-check bounds
enter here as explicit hypotheses, concrete `dc`
identification is a caller hypothesis — not claimed).

`s_cont` m121..132:
`334,337,340,343,345,348,351,353,356,359,362,364`.
Derivative signs `dU/dG<0` (s≥m+1), `dU/dy<0` (s≥s_cont)
plus finite corner bound give `sup ≤ -eps_m` packaging;
`eps121 = 0.00051986` is the stated range minimum.
Corner flip window is `s_cont-12 .. s_cont-1` (12 values).
Finite-check data as hypotheses: G leaves 4780,
tailR ≤ 0.025796, dy_gap leaves 15648 worst 0.99997572
at m121, dy_tail worst 0.78041770, corner 156.

Exclusion content: conditional on those hypotheses, no
`sup > -eps_m` (in particular no nonnegative dc/sup shape)
survives at s≥s_cont(m), m121..132. Concrete
identification, Q(B)/ChartAsk bridge and both open
Collatz steps remain unproved.
-/

namespace CollatzConjecture.EPeakDcM121132Packaging

/-- `s_cont` table, `m = 121..132` (0 outside). -/
def sCont : ℕ → ℕ
  | 121 => 334 | 122 => 337 | 123 => 340 | 124 => 343
  | 125 => 345 | 126 => 348 | 127 => 351 | 128 => 353
  | 129 => 356 | 130 => 359 | 131 => 362 | 132 => 364
  | _ => 0

theorem sCont_table :
    sCont 121 = 334 ∧ sCont 122 = 337 ∧ sCont 123 = 340 ∧
    sCont 124 = 343 ∧ sCont 125 = 345 ∧ sCont 126 = 348 ∧
    sCont 127 = 351 ∧ sCont 128 = 353 ∧ sCont 129 = 356 ∧
    sCont 130 = 359 ∧ sCont 131 = 362 ∧ sCont 132 = 364 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sCont_bounds {m : ℕ} (h1 : 121 ≤ m) (h2 : m ≤ 132) :
    334 ≤ sCont m ∧ sCont m ≤ 364 := by
  interval_cases m <;> simp [sCont]

theorem sCont_increment {m : ℕ} (h1 : 121 ≤ m) (h2 : m ≤ 131) :
    sCont (m + 1) = sCont m + 2 ∨ sCont (m + 1) = sCont m + 3 := by
  interval_cases m <;> simp [sCont]

theorem sCont_gt_m {m : ℕ} (h1 : 121 ≤ m) (h2 : m ≤ 132) :
    m + 1 ≤ sCont m := by
  interval_cases m <;> simp [sCont]

/-- Corner flip window `s_cont-12 .. s_cont-1` has 12 values
and lies strictly below onset. -/
theorem corner_window {m s : ℕ} (h1 : 121 ≤ m) (h2 : m ≤ 132)
    (hs1 : sCont m - 12 ≤ s) (hs2 : s ≤ sCont m - 1) :
    s < sCont m ∧ sCont m - 12 ≤ sCont m - 1 := by
  have h := sCont_bounds h1 h2
  omega

/-- Stated eps minimum at m121, exact rational form. -/
theorem eps121_exact : (51986 : ℚ) / 100000000 = 25993 / 50000000 ∧
    (0 : ℚ) < 25993 / 50000000 := by
  constructor <;> norm_num

/-- Sup packaging: derivative-sign + finite corner hypotheses
(as the single bound hypothesis) exclude sup above `-eps`. -/
theorem no_sup_above_neg_eps {sup eps : ℝ} (heps : 0 < eps)
    (hbound : sup ≤ -eps) : sup < 0 ∧ ¬ 0 ≤ sup := by
  constructor <;> linarith

/-- Threshold form: past onset, hypothesis gives the bound. -/
theorem sup_neg_past_onset {sup eps : ℝ} {s m : ℕ}
    (heps : 0 < eps) (hs : sCont m ≤ s)
    (hderiv : sCont m ≤ s → sup ≤ -eps) :
    sup ≤ -eps ∧ sup < 0 := by
  have h := hderiv hs
  exact ⟨h, by linarith⟩

/-- Finite-check constants, exact rational comparisons. -/
theorem finite_check_constants :
    (25796 : ℚ) / 1000000 < 26 / 1000 ∧
    (99997572 : ℚ) / 100000000 < 1 ∧
    (78041770 : ℚ) / 100000000 < 79 / 100 ∧
    4780 + 15648 + 156 = 20584 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end CollatzConjecture.EPeakDcM121132Packaging
