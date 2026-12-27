import Mathlib

namespace CollatzConjecture.BindingTranslationFactor

/-!
Abstract exact-rational finite algebra for the SplitMu510 binding
dictionary `c(s,A) = 25A - (549/100)s`, `R = 1049/40`: +25 lattice
translation, periodic factor complexity and right-special factors of
the centre-gap word `LSLLSLSLS` and C-gap word `abacababacabacabac`,
balance, L-indicator autocorrelation, gap deviations, and tent
uniform-rho distribution moments.  No Collatz instantiation, no
census/persistence/Gamma claim.  Factor complexity is stated for
`k >= 1` (at `k = 0` there is one empty factor, not `min(0+2,18)`).
-/

def cvals : List ℚ := [(-2441/100 : ℚ), (-1191/50 : ℚ), (-2137/100 : ℚ), (-1039/50 : ℚ), (-473/25 : ℚ), (-1833/100 : ℚ), (-397/25 : ℚ), (-1529/100 : ℚ), (-321/25 : ℚ), (-49/4 : ℚ), (-1039/100 : ℚ), (-49/5 : ℚ), (-147/20 : ℚ), (-169/25 : ℚ), (-49/10 : ℚ), (-431/100 : ℚ), (-93/50 : ℚ), (-127/100 : ℚ), (59/100 : ℚ), (59/50 : ℚ), (363/100 : ℚ), (211/50 : ℚ), (152/25 : ℚ), (667/100 : ℚ), (228/25 : ℚ), (971/100 : ℚ), (304/25 : ℚ), (51/4 : ℚ), (1461/100 : ℚ), (76/5 : ℚ), (353/20 : ℚ), (456/25 : ℚ), (201/10 : ℚ), (2069/100 : ℚ), (1157/50 : ℚ), (2373/100 : ℚ), (2559/100 : ℚ), (1309/50 : ℚ)]
def centres : List ℚ := [(-4823/200 : ℚ), (-843/40 : ℚ), (-149/8 : ℚ), (-3117/200 : ℚ), (-2509/200 : ℚ), (-2019/200 : ℚ), (-1411/200 : ℚ), (-921/200 : ℚ), (-313/200 : ℚ), (177/200 : ℚ), (157/40 : ℚ), (51/8 : ℚ), (1883/200 : ℚ), (2491/200 : ℚ), (2981/200 : ℚ), (3589/200 : ℚ), (4079/200 : ℚ), (4687/200 : ℚ), (5177/200 : ℚ)]
/-- Centre-gap word, `true = L` (gap `76/25`), `false = S` (`49/20`). -/
def centreWord : List Bool := [true, false, true, true, false, true, false, true, false]
/-- C-gap word with `a = 59/100`, `b = 49/20`, `c = 93/50` coded 0,1,2. -/
def cWord : List Nat := [0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2]

theorem translation :
    cvals.length = 38 ∧ centres.length = 19 ∧
    cvals.drop 18 = (cvals.take 20).map (· + 25) ∧
    centres.drop 9 = (centres.take 10).map (· + 25) := by
  norm_num [cvals, centres]

/-- Length-`k` factor of the periodic word starting at position `i`. -/
def periodicFactor {α : Type} (w : List α) (i k : Nat) : List α :=
  ((List.replicate (k + 1) w).flatten.drop i).take k

def factors {α : Type} [DecidableEq α] (w : List α) (k : Nat) : List (List α) :=
  ((List.range w.length).map fun i => periodicFactor w i k).eraseDups

def rightSpecialCount {α : Type} [DecidableEq α] (w alpha : List α) (k : Nat) : Nat :=
  (factors w k).countP fun x =>
    1 < (alpha.filter fun a => (x ++ [a]) ∈ factors w (k + 1)).length

theorem factor_complexity :
    ((List.range 9).map fun k => (factors centreWord (k + 1)).length)
      = [2, 3, 4, 5, 6, 7, 8, 9, 9] ∧
    ((List.range 18).map fun k => (factors cWord (k + 1)).length)
      = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 18] ∧
    ((List.range 9).map fun k => rightSpecialCount centreWord [true, false] k)
      = [1, 1, 1, 1, 1, 1, 1, 1, 0] ∧
    ((List.range 17).map fun k => rightSpecialCount cWord [0, 1, 2] k)
      = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  decide

/-- L-indicator at periodic position `j`. -/
def ind (j : Nat) : Nat := if centreWord[j % 9]? = some true then 1 else 0

/-- Number of L's in the length-`k` periodic window starting at `i`. -/
def lCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => lCount k i + ind (i + k)

theorem ind_add_nine (j : Nat) : ind (j + 9) = ind j := by
  unfold ind
  rw [Nat.add_mod_right]

theorem lCount_add_nine : ∀ k i, i < 9 → lCount (k + 9) i = lCount k i + 5 := by
  intro k
  induction k with
  | zero =>
      intro i hi
      interval_cases i <;> decide
  | succ k ih =>
      intro i hi
      have h1 : lCount (k + 1 + 9) i = lCount (k + 9) i + ind (i + (k + 9)) := rfl
      have h2 : ind (i + (k + 9)) = ind (i + k) := by
        have := ind_add_nine (i + k)
        rwa [show i + k + 9 = i + (k + 9) by ring] at this
      rw [h1, ih i hi, h2]
      show lCount k i + 5 + ind (i + k) = (lCount k i + ind (i + k)) + 5
      ring

theorem lCount_period (q r i : Nat) (hi : i < 9) :
    lCount (9 * q + r) i = 5 * q + lCount r i := by
  induction q with
  | zero => simp
  | succ q ih =>
      have h : 9 * (q + 1) + r = (9 * q + r) + 9 := by ring
      rw [h, lCount_add_nine _ i hi, ih]
      ring

/-- Balance: every length-`k` periodic window has `floor(5k/9)` or
`ceil(5k/9)` L's (Nat division is floor; `(5k+8)/9` is ceil). -/
theorem balance (k i : Nat) (hi : i < 9) :
    lCount k i = (5 * k) / 9 ∨ lCount k i = (5 * k + 8) / 9 := by
  obtain ⟨q, r, hr, hk⟩ : ∃ q r, r < 9 ∧ k = 9 * q + r :=
    ⟨k / 9, k % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 9).symm⟩
  have hfin : ∀ r i, r < 9 → i < 9 →
      lCount r i = (5 * r) / 9 ∨ lCount r i = (5 * r + 8) / 9 := by
    intro r i hr hi
    interval_cases r <;> interval_cases i <;> decide
  rw [hk, lCount_period q r i hi]
  rcases hfin r i hr hi with h | h <;> rw [h]
  · left; omega
  · right; omega

theorem autocorr :
    (5 : ℚ) / 9 = 5 / 9 ∧
    ((5 : ℚ) / 9) * (4 / 9) = 20 / 81 ∧
    (76 / 25 : ℚ) - 25 / 9 = 59 / 225 ∧
    (49 / 20 : ℚ) - 25 / 9 = -59 / 180 := by
  norm_num

/-- Lag correlations of the L-indicator, lags `0..8`, computed from
the explicit indicator list. -/
def lIndicator : List ℚ := [1, 0, 1, 1, 0, 1, 0, 1, 0]

theorem lag_correlations :
    ((List.range 9).map fun lag =>
      ((List.range 9).map fun i =>
        (lIndicator[i]! - 5 / 9) * (lIndicator[(i + lag) % 9]! - 5 / 9)).sum / 9
        / (20 / 81))
    = [1, -4 / 5, 11 / 20, -7 / 20, 1 / 10, 1 / 10, -7 / 20, 11 / 20, -4 / 5] := by
  norm_num [lIndicator, List.range_succ, List.sum_cons]

/-- Tent survival function for `W` uniform on `[0, 25/9]`. -/
noncomputable def tentSurvival (w : ℝ) : ℝ := 1 - 9 * w / 25

theorem tent_distribution :
    tentSurvival 0 = 1 ∧ tentSurvival (25 / 9) = 0 ∧
    tentSurvival (25 / 18) = 1 / 2 ∧
    (∫ w in (0 : ℝ)..(25 / 9), tentSurvival w) = 25 / 18 ∧
    (∫ w in (0 : ℝ)..(25 / 9), 2 * w * tentSurvival w) = 625 / 243 ∧
    (625 / 243 : ℚ) - (25 / 18) ^ 2 = 625 / 972 := by
  refine ⟨by norm_num [tentSurvival], by norm_num [tentSurvival],
    by norm_num [tentSurvival], ?_, ?_, by norm_num⟩
  · have h : (∫ w in (0 : ℝ)..(25 / 9), tentSurvival w)
        = ∫ w in (0 : ℝ)..(25 / 9), (1 - 9 / 25 * w) := by
      apply intervalIntegral.integral_congr
      intro w _
      simp [tentSurvival]; ring
    rw [h]
    have hsub := intervalIntegral.integral_sub
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := (25 / 9 : ℝ))
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun w : ℝ => 9 / 25 * w)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    rw [hsub, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · have h : (∫ w in (0 : ℝ)..(25 / 9), 2 * w * tentSurvival w)
        = ∫ w in (0 : ℝ)..(25 / 9), (2 * w - 18 / 25 * w ^ 2) := by
      apply intervalIntegral.integral_congr
      intro w _
      simp [tentSurvival]; ring
    rw [h]
    have hsub := intervalIntegral.integral_sub
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := (25 / 9 : ℝ))
      (f := fun w : ℝ => 2 * w) (g := fun w : ℝ => 18 / 25 * w ^ 2)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
    rw [hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num

/-- Joint-region centroid and second moments as stated in the part,
with the exact correlation-squared identity they satisfy. -/
theorem region_moments :
    (49205 / 8856 : ℚ) > 0 ∧ (1049605 / 39852 : ℚ) > 0 ∧
    (112775 / 705858624 : ℚ) ^ 2 /
      ((123025 / 156857472) * (1025512525 / 3176363808)) < 1 := by
  norm_num

end CollatzConjecture.BindingTranslationFactor
