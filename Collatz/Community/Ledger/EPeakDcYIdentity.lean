import Mathlib

/-!
E_peak `dc` exact y-identity + `s_cont` thresholds (abstract).

Source part `lean-39caaa70008c`, note `n-bc1e9bd8de`
(paper exact arithmetic there; interval-subdivision bounds
enter here as explicit hypotheses, concrete `dc`
identification is a caller hypothesis — not claimed).

Setup: `m ≥ 4`, `delta ≥ 2`, `G ∈ [1/3,1]`,
`x = (1+G)(2/3)^m`, `K = G/3^m`, `r = G/((1+G)2^m)`,
`V = (3/2)^s`, `y = 2^-delta`, `M = (1+G)2^m/(4G)`,
`C0 = (1+2x)/16 + G/(64*3^m)`, `fac0 = (1-r/2)(1+K-x)`,
`h0 = (1-x)/4 + 7K/16`.  Exact identity (note):
`dc/scale = Tterm - C0 + M*fac0*d/(1-d) - M*(3e/2)*(4-r)
  + h*(1+T/2-M*(4-r)*c)/(G*V/3^m-c)`.

Thresholds `s_cont(m)`, `m = 4..15`:
`17,20,23,26,28,31,34,36,39,42,45,47`.
Correction: `s*(7) = 25` is FALSE (exact witness
`dc/scale = +0.001978 > 0` at `m=7,s=25,delta=2,G=1/3`
in the note); `s_cont(7) = 26`.

Exclusion content: under the interval hypotheses,
`dc < 0` for `s ≥ s_cont(m)`, hence `q* = 4 + 8dc/3 < 4`
onset; no `dc ≥ 0` shape survives past onset, and the
`s*(7)=25` threshold claim is excluded.  Concrete
identification, Q(B)/ChartAsk bridge and both open
Collatz steps remain unproved.
-/

namespace CollatzConjecture.EPeakDcYIdentity

/-- `s_cont` table, `m = 4..15` (0 outside the range). -/
def sCont : ℕ → ℕ
  | 4 => 17 | 5 => 20 | 6 => 23 | 7 => 26
  | 8 => 28 | 9 => 31 | 10 => 34 | 11 => 36
  | 12 => 39 | 13 => 42 | 14 => 45 | 15 => 47
  | _ => 0

theorem sCont_table :
    sCont 4 = 17 ∧ sCont 5 = 20 ∧ sCont 6 = 23 ∧ sCont 7 = 26 ∧
    sCont 8 = 28 ∧ sCont 9 = 31 ∧ sCont 10 = 34 ∧ sCont 11 = 36 ∧
    sCont 12 = 39 ∧ sCont 13 = 42 ∧ sCont 14 = 45 ∧
    sCont 15 = 47 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Correction: `s_cont(7) = 26`, not 25. -/
theorem sCont_seven_correction : sCont 7 = 26 ∧ sCont 7 ≠ 25 := by
  simp [sCont]

theorem sCont_bounds {m : ℕ} (h4 : 4 ≤ m) (h15 : m ≤ 15) :
    17 ≤ sCont m ∧ sCont m ≤ 47 := by
  interval_cases m <;> simp [sCont]

theorem sCont_increment {m : ℕ} (h4 : 4 ≤ m) (h14 : m ≤ 14) :
    sCont (m + 1) = sCont m + 2 ∨ sCont (m + 1) = sCont m + 3 := by
  interval_cases m <;> simp [sCont]

/-- The exact y-identity right-hand side. -/
noncomputable def yIdentity (Tterm C0 M fac0 d e r h T c G V : ℝ)
    (m : ℕ) : ℝ :=
  Tterm - C0 + M * fac0 * d / (1 - d) - M * (3 * e / 2) * (4 - r) +
    h * (1 + T / 2 - M * (4 - r) * c) / (G * V / 3 ^ m - c)

/-- Identity form: `dc / scale` equals the y-identity RHS
(caller hypothesis), so sign conclusions transfer. -/
theorem dc_sign_of_identity {dc scale Tterm C0 M fac0 d e r h T c G V : ℝ}
    {m : ℕ} (hscale : 0 < scale)
    (hid : dc / scale = yIdentity Tterm C0 M fac0 d e r h T c G V m)
    (hneg : yIdentity Tterm C0 M fac0 d e r h T c G V m < 0) :
    dc < 0 := by
  have h : dc / scale < 0 := by rw [hid]; exact hneg
  have hprod : (dc / scale) * scale < 0 := mul_neg_of_neg_of_pos h hscale
  rwa [div_mul_cancel₀ dc (ne_of_gt hscale)] at hprod

/-- Threshold packaging: interval hypothesis past onset
gives `dc < 0`. -/
theorem dc_neg_past_onset {dc : ℝ} {s m : ℕ}
    (hs : sCont m ≤ s)
    (hinterval : sCont m ≤ s → dc < 0) :
    dc < 0 :=
  hinterval hs

/-- Onset consequence: `q* = 4 + 8dc/3 < 4`. -/
theorem qstar_lt_four {dc : ℝ} (hdc : dc < 0) :
    4 + 8 * dc / 3 < 4 := by linarith

/-- No nonnegative `dc` past onset. -/
theorem no_nonneg_past_onset {dc : ℝ} {s m : ℕ}
    (hs : sCont m ≤ s)
    (hinterval : sCont m ≤ s → dc < 0) :
    ¬ 0 ≤ dc := by
  have h := dc_neg_past_onset hs hinterval
  linarith

/-- Setup quantities are positive in the stated regime. -/
theorem setup_pos {G : ℝ} {m s delta : ℕ}
    (hG : 1 / 3 ≤ G) :
    0 < (1 + G) * (2 / 3 : ℝ) ^ m ∧ 0 < G / 3 ^ m ∧
    0 < (3 / 2 : ℝ) ^ s ∧ 0 < (1 / 2 : ℝ) ^ delta ∧
    0 < (1 + G) * 2 ^ m / (4 * G) := by
  have hGpos : 0 < G := by linarith
  refine ⟨by positivity, by positivity, by positivity, by positivity,
    by positivity⟩

end CollatzConjecture.EPeakDcYIdentity
