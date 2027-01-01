import Mathlib

/-!
# a27b abstract in-band deficit floor (conditional)

Abstract-conditional formalization of thinking-n note n-2ba4f3e051.
For a potential `pot D Q dep` (the HB table in the note), with
`GAM = (0, 1/2, 1/2, 7/8, 5/8)`, `e = D - log₂(3) * Q`, and

  `deficit = pot D Q dep - GAM[d] * 2 ^ (-e) - pot (D+d) (Q+q) (dep+1)`,

the note's grid computation reports `deficit ≥ 0.338` for admissible
abstract transitions `d ∈ {1,2,3}, q ∈ [1,13]` or `(d,q) = (4,0)`
in the band `dep ≤ 25`, `e ∈ [8,45]`, `|D - 2.12 * dep| ≤ 25`, and a
two-step `d4q0 + d2q0` cycle deficit `≥ 1.221` at `dep = 17`.

Correction / scope: the grid sampled only
`dep ∈ {14,17,20,25,30,35,40}`, not every `dep ≤ 25`.  Hence the
floor is kept here as the explicit hypothesis `FloorHyp` (resp.
`CycleHyp`) on the abstract potential; it is NOT discharged for the
HB table, and `alpha_f ≤ 1` is not cited.  What is proved is the
consumer accounting: telescoping of deficits along an in-band path,
the resulting potential drop `pot_n + 0.338 * n ≤ pot_0`, the
22-step bound for a margin of `7.553`, and the two-step cycle drop.
-/

namespace A27bDeficitFloor

/-- The GAM coefficients `(0, 1/2, 1/2, 7/8, 5/8)`. -/
noncomputable def gam : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 7 / 8
  | 4 => 5 / 8
  | _ => 0

theorem gam_nonneg (d : ℕ) : 0 ≤ gam d := by
  unfold gam
  split <;> norm_num

/-- The exponent `e = D - log₂(3) * Q`. -/
noncomputable def eOf (D Q : ℕ) : ℝ := (D : ℝ) - Real.logb 2 3 * (Q : ℝ)

/-- The charge term `GAM[d] * 2 ^ (-e)`. -/
noncomputable def charge (D Q d : ℕ) : ℝ := gam d * (2 : ℝ) ^ (-(eOf D Q))

theorem charge_nonneg (D Q d : ℕ) : 0 ≤ charge D Q d := by
  unfold charge
  exact mul_nonneg (gam_nonneg d) (Real.rpow_nonneg (by norm_num) _)

/-- Deficit of one abstract transition. -/
noncomputable def deficit (pot : ℕ → ℕ → ℕ → ℝ) (D Q dep d q : ℕ) : ℝ :=
  pot D Q dep - charge D Q d - pot (D + d) (Q + q) (dep + 1)

/-- The reachable band of the note. -/
def InBand (D Q dep : ℕ) : Prop :=
  dep ≤ 25 ∧ 8 ≤ eOf D Q ∧ eOf D Q ≤ 45 ∧
    |(D : ℝ) - (53 / 25 : ℝ) * (dep : ℝ)| ≤ 25

/-- Admissible abstract `m = 1` transitions: 40 in total. -/
def Admissible (d q : ℕ) : Prop :=
  ((d = 1 ∨ d = 2 ∨ d = 3) ∧ 1 ≤ q ∧ q ≤ 13) ∨ (d = 4 ∧ q = 0)

/-- The grid floor, as an explicit hypothesis on the potential.
    Not discharged here: the grid sampled only
    `dep ∈ {14,17,20,25,30,35,40}`. -/
def FloorHyp (pot : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ D Q dep d q, InBand D Q dep → Admissible d q →
    (169 / 500 : ℝ) ≤ deficit pot D Q dep d q

/-- The two-step `d4q0 + d2q0` cycle floor at `dep = 17`,
    as an explicit hypothesis. -/
def CycleHyp (pot : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ D Q, InBand D Q 17 →
    (1221 / 1000 : ℝ) ≤
      deficit pot D Q 17 4 0 + deficit pot (D + 4) Q 18 2 0

/-- A path of abstract transitions, with states `D, Q, dep` and
    steps `d, q` indexed by time. -/
structure Path where
  D : ℕ → ℕ
  Q : ℕ → ℕ
  dep : ℕ → ℕ
  d : ℕ → ℕ
  q : ℕ → ℕ
  stepD : ∀ i, D (i + 1) = D i + d i
  stepQ : ∀ i, Q (i + 1) = Q i + q i
  stepDep : ∀ i, dep (i + 1) = dep i + 1

/-- Telescoping: the sum of deficits is the potential drop minus
    the sum of charges. -/
theorem sum_deficit_eq (pot : ℕ → ℕ → ℕ → ℝ) (p : Path) (n : ℕ) :
    (∑ i ∈ Finset.range n, deficit pot (p.D i) (p.Q i) (p.dep i) (p.d i) (p.q i))
      = pot (p.D 0) (p.Q 0) (p.dep 0) - pot (p.D n) (p.Q n) (p.dep n)
        - ∑ i ∈ Finset.range n, charge (p.D i) (p.Q i) (p.d i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold deficit
    rw [p.stepD n, p.stepQ n, p.stepDep n]
    ring

/-- Sum of deficits along an in-band admissible path is at least
    `0.338 * n`, conditional on `FloorHyp`. -/
theorem sum_deficit_ge (pot : ℕ → ℕ → ℕ → ℝ) (hfloor : FloorHyp pot)
    (p : Path) (n : ℕ)
    (hband : ∀ i, i < n → InBand (p.D i) (p.Q i) (p.dep i))
    (hadm : ∀ i, i < n → Admissible (p.d i) (p.q i)) :
    (n : ℝ) * (169 / 500) ≤
      ∑ i ∈ Finset.range n, deficit pot (p.D i) (p.Q i) (p.dep i) (p.d i) (p.q i) := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (f := fun _ => (169 / 500 : ℝ))
    (g := fun i => deficit pot (p.D i) (p.Q i) (p.dep i) (p.d i) (p.q i))
    (fun i hi => hfloor _ _ _ _ _ (hband i (Finset.mem_range.mp hi))
      (hadm i (Finset.mem_range.mp hi)))
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

/-- Potential drop along an in-band admissible path:
    `pot_n + 0.338 * n ≤ pot_0`, conditional on `FloorHyp`.
    Charges are nonnegative, so they only help. -/
theorem pot_drop (pot : ℕ → ℕ → ℕ → ℝ) (hfloor : FloorHyp pot)
    (p : Path) (n : ℕ)
    (hband : ∀ i, i < n → InBand (p.D i) (p.Q i) (p.dep i))
    (hadm : ∀ i, i < n → Admissible (p.d i) (p.q i)) :
    pot (p.D n) (p.Q n) (p.dep n) + (n : ℝ) * (169 / 500)
      ≤ pot (p.D 0) (p.Q 0) (p.dep 0) := by
  have hsum := sum_deficit_ge pot hfloor p n hband hadm
  rw [sum_deficit_eq] at hsum
  have hcharge : 0 ≤ ∑ i ∈ Finset.range n, charge (p.D i) (p.Q i) (p.d i) :=
    Finset.sum_nonneg (fun i _ => charge_nonneg _ _ _)
  linarith

/-- A margin of `7.553` survives at most 22 in-band steps:
    `23 * 0.338 = 7.774 > 7.553`. -/
theorem steps_le_22 (pot : ℕ → ℕ → ℕ → ℝ) (hfloor : FloorHyp pot)
    (p : Path) (n : ℕ)
    (hband : ∀ i, i < n → InBand (p.D i) (p.Q i) (p.dep i))
    (hadm : ∀ i, i < n → Admissible (p.d i) (p.q i))
    (hmargin : pot (p.D 0) (p.Q 0) (p.dep 0)
      - pot (p.D n) (p.Q n) (p.dep n) ≤ 7553 / 1000) :
    n ≤ 22 := by
  by_contra h
  push Not at h
  have hdrop := pot_drop pot hfloor p n hband hadm
  have hn : (23 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  nlinarith

/-- Two-step cycle accounting: conditional on `CycleHyp`, one
    `d4q0 + d2q0` cycle drops the potential by at least `1.221`. -/
theorem cycle_pot_drop (pot : ℕ → ℕ → ℕ → ℝ) (hcycle : CycleHyp pot)
    (D Q : ℕ) (hband : InBand D Q 17) :
    pot (D + 6) Q 19 + (1221 / 1000 : ℝ) ≤ pot D Q 17 := by
  have h := hcycle D Q hband
  unfold deficit at h
  have hc1 := charge_nonneg D Q 4
  have hc2 := charge_nonneg (D + 4) Q 2
  have hD : D + 4 + 2 = D + 6 := by ring
  have hQ : Q + 0 = Q := by ring
  rw [hD, hQ] at h
  norm_num at h ⊢
  linarith

end A27bDeficitFloor
