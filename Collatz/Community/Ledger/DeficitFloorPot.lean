import Mathlib

namespace CollatzConjecture.DeficitFloorPot

/- Abstract-conditional deficit floor interface (thinking-n 0e38).

The potential `pot` is the H/HB DP potential (DT = 179, QT = 306,
L = log2 3, gamma = (0, .5, .5, .875, .625),
tmax = min (60 - dep) (179 - D)) kept as an explicit parameter: this file
does NOT formalize the DP itself. The finite table check is carried as the
explicit hypothesis `htable`, exactly as the part permits ("finite table
check acceptable as hypothesis if DP formalization is heavy — flag which
form landed"). This is the hypothesis form, not a DP computation.
Gamma / alpha_f are NOT established in Lean by this file. -/

/- The gamma weights, indexed by d = 0..4. -/
noncomputable def gamma : ℕ → ℝ
  | 0 => 0
  | 1 => 0.5
  | 2 => 0.5
  | 3 => 0.875
  | 4 => 0.625
  | _ => 0

/- Deficit of one step, with `e = D - L * Q` carried explicitly. -/
noncomputable def deficit (pot : ℕ → ℕ → ℕ → ℝ) (D Q dep d q : ℕ) (e : ℝ) : ℝ :=
  pot D Q dep - gamma d * (2 : ℝ) ^ (-e) - pot (D + d) (Q + q) (dep + 1)

/- Range predicate from the part statement, kept explicit and unweakened:
dep in [17,25], reachable band |D - 2.12 * dep| <= 14, Q <= 70,
(306 - Q) / (60 - dep) in [5.5, 7.5], e >= 8, d in 1..4, q <= 13,
and q >= 1 if d in {1, 3}. -/
def InRange (D Q dep d q : ℕ) (e : ℝ) : Prop :=
  17 ≤ dep ∧ dep ≤ 25 ∧
  |(D : ℝ) - 2.12 * dep| ≤ 14 ∧
  Q ≤ 70 ∧
  5.5 ≤ (306 - Q : ℝ) / (60 - dep) ∧ (306 - Q : ℝ) / (60 - dep) ≤ 7.5 ∧
  8 ≤ e ∧
  1 ≤ d ∧ d ≤ 4 ∧
  q ≤ 13 ∧
  ((d = 1 ∨ d = 3) → 1 ≤ q)

/- Main conditional floor: under the explicit finite-table hypothesis
`htable` (the DP table check, stated for exactly the part's range),
the deficit is at least 0.3829 throughout the range. -/
theorem deficit_floor
    (pot : ℕ → ℕ → ℕ → ℝ)
    (htable : ∀ D Q dep d q e, InRange D Q dep d q e →
      0.3829 ≤ deficit pot D Q dep d q e)
    {D Q dep d q : ℕ} {e : ℝ} (hr : InRange D Q dep d q e) :
    0.3829 ≤ deficit pot D Q dep d q e :=
  htable D Q dep d q e hr

/- Non-vacuous arithmetic core: the floor follows from a lower bound on
the current potential, an upper bound on the gamma term, and an upper
bound on the next potential, whenever the three bounds leave 0.3829. -/
theorem deficit_floor_of_bounds
    (pot : ℕ → ℕ → ℕ → ℝ) {D Q dep d q : ℕ} {e lo hiNext : ℝ}
    (hlo : lo ≤ pot D Q dep)
    (hgamma : gamma d * (2 : ℝ) ^ (-e) ≤ 0.875 * (2 : ℝ) ^ (-(8 : ℝ)))
    (hnext : pot (D + d) (Q + q) (dep + 1) ≤ hiNext)
    (hgap : 0.3829 + 0.875 * (2 : ℝ) ^ (-(8 : ℝ)) + hiNext ≤ lo) :
    0.3829 ≤ deficit pot D Q dep d q e := by
  unfold deficit
  linarith

/- The gamma term is small when e >= 8 and d in 1..4:
gamma d <= 0.875 and 2^(-e) <= 2^(-8). -/
theorem gamma_term_le {d : ℕ} {e : ℝ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (he : 8 ≤ e) :
    gamma d * (2 : ℝ) ^ (-e) ≤ 0.875 * (2 : ℝ) ^ (-(8 : ℝ)) := by
  have hg : gamma d ≤ 0.875 := by
    interval_cases d <;> simp [gamma] <;> norm_num
  have hg0 : 0 ≤ gamma d := by
    interval_cases d <;> simp [gamma] <;> norm_num
  have hpow : (2 : ℝ) ^ (-e) ≤ (2 : ℝ) ^ (-(8 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-e) := Real.rpow_nonneg (by norm_num) _
  calc gamma d * (2 : ℝ) ^ (-e)
      ≤ 0.875 * (2 : ℝ) ^ (-e) := by
        apply mul_le_mul_of_nonneg_right hg hpow0
    _ ≤ 0.875 * (2 : ℝ) ^ (-(8 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hpow (by norm_num)

/- Combined form: in-range plus potential bounds give the floor,
with the gamma term discharged by `gamma_term_le`. -/
theorem deficit_floor_in_range
    (pot : ℕ → ℕ → ℕ → ℝ) {D Q dep d q : ℕ} {e lo hiNext : ℝ}
    (hr : InRange D Q dep d q e)
    (hlo : lo ≤ pot D Q dep)
    (hnext : pot (D + d) (Q + q) (dep + 1) ≤ hiNext)
    (hgap : 0.3829 + 0.875 * (2 : ℝ) ^ (-(8 : ℝ)) + hiNext ≤ lo) :
    0.3829 ≤ deficit pot D Q dep d q e := by
  obtain ⟨-, -, -, -, -, -, he, hd1, hd4, -, -⟩ := hr
  exact deficit_floor_of_bounds pot hlo (gamma_term_le hd1 hd4 he) hnext hgap

end CollatzConjecture.DeficitFloorPot
