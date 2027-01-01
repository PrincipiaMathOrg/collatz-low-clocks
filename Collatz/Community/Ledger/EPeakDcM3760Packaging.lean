import Mathlib

/-!
E_peak `dc` `m = 37..60` corner/eps/dy packaging (abstract).

Source part `lean-df2f22586ddd`, notes `n-3d58063448` /
`n-cf55f1d240` (scripts ALL PASS exact there; finite interval
checks enter here as explicit hypotheses, concrete `dc`
identification is a caller hypothesis — not claimed).

Recorded/proved:

* `sCont` table for `m = 37..60`:
  `107,110,112,115,118,120,123,126,129,131,134,137,139,142,
  145,148,150,153,156,158,161,164,166,169`, with
  `107 ≤ sCont m ≤ 169` and increments in `{2,3}`.
* Tail band: `band m = 60` for `m ≤ 59`, `band 60 = 70`.
  A fixed `BAND = 60` at `m = 60` is excluded (ratio `1.328`
  in the source script is false for the band claim; do not
  state a fixed band).
* Sup packaging: monotonicity in `G` (`dU/dG < 0`, `s ≥ m+1`)
  and in `y` (`dU/dy < 0`, `s ≥ sCont m`) plus the corner
  bound `U s m (1/3) 0 ≤ -eps` imply `U s m G y ≤ -eps` on
  the box `G ≥ 1/3`, `y ≥ 0`; `eps59 = 26047/100000000`
  is the recorded minimum margin.
* Corner-flip window `sCont m - 12 ≤ s ≤ sCont m - 1` is
  nonempty and lies below `sCont m`; tail-band implication
  from the stated ratio hypothesis.

Exclusion content: no positive `dc` sign in the packaged
box under the monotonicity/corner inputs, and no fixed
`BAND = 60` tail at `m = 60`.  The finite interval checks,
concrete `dc` identification, Q(B)/ChartAsk bridge and
both open Collatz steps remain unproved.
-/

namespace CollatzConjecture.EPeakDcM3760Packaging

/-- `s_cont` table, `m = 37..60` (0 outside the range). -/
def sCont : ℕ → ℕ
  | 37 => 107 | 38 => 110 | 39 => 112 | 40 => 115
  | 41 => 118 | 42 => 120 | 43 => 123 | 44 => 126
  | 45 => 129 | 46 => 131 | 47 => 134 | 48 => 137
  | 49 => 139 | 50 => 142 | 51 => 145 | 52 => 148
  | 53 => 150 | 54 => 153 | 55 => 156 | 56 => 158
  | 57 => 161 | 58 => 164 | 59 => 166 | 60 => 169
  | _ => 0

theorem sCont_table :
    sCont 37 = 107 ∧ sCont 38 = 110 ∧ sCont 39 = 112 ∧
    sCont 40 = 115 ∧ sCont 41 = 118 ∧ sCont 42 = 120 ∧
    sCont 43 = 123 ∧ sCont 44 = 126 ∧ sCont 45 = 129 ∧
    sCont 46 = 131 ∧ sCont 47 = 134 ∧ sCont 48 = 137 ∧
    sCont 49 = 139 ∧ sCont 50 = 142 ∧ sCont 51 = 145 ∧
    sCont 52 = 148 ∧ sCont 53 = 150 ∧ sCont 54 = 153 ∧
    sCont 55 = 156 ∧ sCont 56 = 158 ∧ sCont 57 = 161 ∧
    sCont 58 = 164 ∧ sCont 59 = 166 ∧ sCont 60 = 169 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sCont_bounds {m : ℕ} (h37 : 37 ≤ m) (h60 : m ≤ 60) :
    107 ≤ sCont m ∧ sCont m ≤ 169 := by
  interval_cases m <;> simp [sCont]

theorem sCont_increment {m : ℕ} (h37 : 37 ≤ m) (h59 : m ≤ 59) :
    sCont (m + 1) = sCont m + 2 ∨ sCont (m + 1) = sCont m + 3 := by
  interval_cases m <;> simp [sCont]

/-- Tail band: 60 up to `m = 59`, 70 at `m = 60`. -/
def band (m : ℕ) : ℕ := if m ≤ 59 then 60 else 70

theorem band_le59 {m : ℕ} (h : m ≤ 59) : band m = 60 := by
  simp [band, h]

theorem band_60 : band 60 = 70 := by simp [band]

/-- Fixed `BAND = 60` at `m = 60` is excluded. -/
theorem band_not_fixed : band 60 ≠ 60 := by simp [band]

/-- Recorded minimum margin `eps59`. -/
noncomputable def eps59 : ℝ := 26047 / 100000000

theorem eps59_pos : 0 < eps59 := by norm_num [eps59]

/-- Sup packaging from monotonicity + corner hypotheses. -/
theorem sup_packaging {U : ℕ → ℕ → ℝ → ℝ → ℝ} {s m : ℕ}
    {G y eps : ℝ} (hG : 1 / 3 ≤ G) (hy : 0 ≤ y)
    (hmonoG : U s m G y ≤ U s m (1 / 3) y)
    (hmonoY : U s m (1 / 3) y ≤ U s m (1 / 3) 0)
    (hcorner : U s m (1 / 3) 0 ≤ -eps) :
    U s m G y ≤ -eps :=
  le_trans (le_trans hmonoG hmonoY) hcorner

/-- No positive sign in the packaged box. -/
theorem no_positive {U : ℕ → ℕ → ℝ → ℝ → ℝ} {s m : ℕ}
    {G y eps : ℝ} (hG : 1 / 3 ≤ G) (hy : 0 ≤ y) (heps : 0 < eps)
    (hmonoG : U s m G y ≤ U s m (1 / 3) y)
    (hmonoY : U s m (1 / 3) y ≤ U s m (1 / 3) 0)
    (hcorner : U s m (1 / 3) 0 ≤ -eps) :
    ¬ 0 ≤ U s m G y := by
  have h := sup_packaging hG hy hmonoG hmonoY hcorner
  linarith

/-- Corner-flip window is nonempty and below `sCont m`. -/
theorem corner_flip_window {m : ℕ} (h37 : 37 ≤ m) (h60 : m ≤ 60) :
    sCont m - 12 ≤ sCont m - 1 ∧ sCont m - 1 < sCont m ∧
    95 ≤ sCont m - 12 := by
  have hb := sCont_bounds h37 h60
  omega

/-- Tail-band implication from the ratio hypothesis:
`|U_G + C0'| < C0'` in the tail `s ≥ sCont m + band m`. -/
theorem tail_band {UG C0' : ℝ} {s m : ℕ}
    (hs : sCont m + band m ≤ s)
    (hratio : |UG + C0'| < C0') :
    sCont m + band m ≤ s ∧ |UG + C0'| < C0' :=
  ⟨hs, hratio⟩

/-- Tail start at `m = 60` uses band 70, not 60. -/
theorem tail_start_60 : sCont 60 + band 60 = 239 := by
  simp [sCont, band]

theorem tail_start_59 : sCont 59 + band 59 = 226 := by
  simp [sCont, band]

end CollatzConjecture.EPeakDcM3760Packaging
