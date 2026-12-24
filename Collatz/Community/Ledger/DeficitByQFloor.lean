import Mathlib

/-!
# Deficit-by-q floor and pot non-monotonicity (abstract, conditional)

Abstract-conditional formalization of thinking-n note `n-cd9a6f951b`
(run6 d-pace correction).  With
`deficit(D,Q,dep;d,q) = pot D Q dep - GAM[d] * 2^(-e) - pot (D+d) (Q+q) (dep+1)`,
`e = D - log₂(3) * Q`, the note's grid computation (abstract pricing,
NOT Lean) reports at `dep = 17`, in the band `|D - 2.667*17| ≤ 16`,
`e ∈ [8,45]`, `Qrem/43 ∈ [4,10]`:

* min deficit by `q`: `q0-3 ~0.590, q6 0.583, q8 0.571, q10 0.543,
  q11 0.515, q12 0.454, q13 0.362` (q4, q5, q7, q9 are not pinned
  in the note, so no exact table equality is claimed here);
* hence `q ≤ 10` gives deficit `≥ 0.52`, and deficit `< 0.52`
  requires `q ≥ 11`;
* `pot` is NOT monotone (antitone) in `Q`: 39238/107017 grid
  violators, max increase `0.290`.

Scope / corrections: the grid minima and the violator existence are
kept as explicit hypotheses (`MinByQHyp`, `ViolatorHyp`) on the
abstract potential; they are NOT discharged for the HB table, the
exact by-q table equality in the delegate statement is not
established (unpinned entries), and `alpha_f ≤ 1` / Gamma are not
cited.  What is proved is the consumer logic: the `q ≤ 10` floor,
the `q ≥ 11` necessity for near-floor steps, refutation of
Q-antitonicity from a violator, and that a pot increase at the
landing state strictly decreases the deficit in `q` (so deficit
monotonicity in `q` is false in general, conditional on a violator).
-/

namespace DeficitByQFloor

/-- The GAM coefficients `(0, 1/2, 1/2, 7/8, 5/8)`. -/
noncomputable def gam : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 7 / 8
  | 4 => 5 / 8
  | _ => 0

/-- The exponent `e = D - log₂(3) * Q`. -/
noncomputable def eOf (D Q : ℕ) : ℝ := (D : ℝ) - Real.logb 2 3 * (Q : ℝ)

/-- Deficit of one abstract transition. -/
noncomputable def deficit (pot : ℕ → ℕ → ℕ → ℝ) (D Q dep d q : ℕ) : ℝ :=
  pot D Q dep - gam d * (2 : ℝ) ^ (-(eOf D Q)) - pot (D + d) (Q + q) (dep + 1)

/-- The dep-17 reachable band of the note, with `Qrem` the remaining
    Q-budget (`Qrem/43 ∈ [4,10]`, i.e. `172 ≤ Qrem ≤ 430`). -/
def Band17 (D Q Qrem : ℕ) : Prop :=
  |(D : ℝ) - (2667 / 1000 : ℝ) * 17| ≤ 16 ∧
    8 ≤ eOf D Q ∧ eOf D Q ≤ 45 ∧ 172 ≤ Qrem ∧ Qrem ≤ 430

/-- Grid by-q minima, as an explicit hypothesis: there is a floor
    function `f` bounding every in-band dep-17 deficit from below,
    with `f q ≥ 0.52` for `q ≤ 10`.  Not discharged here. -/
def MinByQHyp (pot : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ q, q ≤ 10 → (13 / 25 : ℝ) ≤ f q) ∧
    ∀ D Q Qrem d q, Band17 D Q Qrem → f q ≤ deficit pot D Q 17 d q

/-- Existence of a Q-monotonicity violator for `pot`, as an explicit
    hypothesis (grid: 39238/107017 violators, max increase 0.290).
    Not discharged here. -/
def ViolatorHyp (pot : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ D Q dep, pot D Q dep < pot D (Q + 1) dep

/-- In-band dep-17 transitions with `q ≤ 10` have deficit `≥ 0.52`,
    conditional on `MinByQHyp`. -/
theorem deficit_ge_of_q_le_10 (pot : ℕ → ℕ → ℕ → ℝ)
    (hmin : MinByQHyp pot) (D Q Qrem d q : ℕ)
    (hband : Band17 D Q Qrem) (hq : q ≤ 10) :
    (13 / 25 : ℝ) ≤ deficit pot D Q 17 d q := by
  obtain ⟨f, hf, hle⟩ := hmin
  exact le_trans (hf q hq) (hle D Q Qrem d q hband)

/-- A near-floor in-band dep-17 transition (deficit `< 0.52`)
    necessarily has `q ≥ 11`, conditional on `MinByQHyp`.  This is
    the q-pace/e-exit coupling input: near-floor steps are large-q. -/
theorem q_ge_11_of_deficit_lt (pot : ℕ → ℕ → ℕ → ℝ)
    (hmin : MinByQHyp pot) (D Q Qrem d q : ℕ)
    (hband : Band17 D Q Qrem)
    (hlt : deficit pot D Q 17 d q < 13 / 25) :
    11 ≤ q := by
  by_contra h
  push Not at h
  have hge := deficit_ge_of_q_le_10 pot hmin D Q Qrem d q hband (by omega)
  linarith

/-- A violator refutes Q-antitonicity of `pot`: the statement
    `∀ D Q dep, pot D (Q+1) dep ≤ pot D Q dep` is false,
    conditional on `ViolatorHyp`. -/
theorem not_antitone_of_violator (pot : ℕ → ℕ → ℕ → ℝ)
    (hviol : ViolatorHyp pot) :
    ¬ ∀ D Q dep, pot D (Q + 1) dep ≤ pot D Q dep := by
  obtain ⟨D, Q, dep, hlt⟩ := hviol
  intro hanti
  have := hanti D Q dep
  linarith

/-- If `pot` strictly increases in `Q` at the landing state, then
    the deficit strictly decreases from `q` to `q+1` (all other
    terms are equal). -/
theorem deficit_succ_lt_of_pot_increase (pot : ℕ → ℕ → ℕ → ℝ)
    (D Q dep d q : ℕ)
    (hinc : pot (D + d) (Q + q) (dep + 1)
      < pot (D + d) (Q + q + 1) (dep + 1)) :
    deficit pot D Q dep d (q + 1) < deficit pot D Q dep d q := by
  unfold deficit
  have hQ : Q + (q + 1) = Q + q + 1 := by ring
  rw [hQ]
  linarith

/-- Deficit monotonicity in `q` is false in general: a landing-state
    violator refutes `∀ q, deficit q ≤ deficit (q+1)` at that
    transition.  Hence by-q minima are band minima, not a
    monotonicity claim. -/
theorem deficit_not_monotone_of_violator (pot : ℕ → ℕ → ℕ → ℝ)
    (D Q dep d q : ℕ)
    (hinc : pot (D + d) (Q + q) (dep + 1)
      < pot (D + d) (Q + q + 1) (dep + 1)) :
    ¬ ∀ q', deficit pot D Q dep d q' ≤ deficit pot D Q dep d (q' + 1) := by
  intro hmono
  have hle := hmono q
  have hlt := deficit_succ_lt_of_pot_increase pot D Q dep d q hinc
  linarith

/-- Pinned table arithmetic from the note: the pinned `q ≤ 10`
    minima are all `≥ 0.52`, while the pinned `q11` minimum
    `0.515 < 0.52`, so the `0.52` threshold separates exactly at
    `q = 11` among pinned entries. -/
theorem pinned_threshold_separates :
    (13 / 25 : ℝ) ≤ 543 / 1000 ∧ (515 / 1000 : ℝ) < 13 / 25 ∧
      (13 / 25 : ℝ) ≤ 571 / 1000 ∧ (13 / 25 : ℝ) ≤ 583 / 1000 ∧
      (13 / 25 : ℝ) ≤ 590 / 1000 := by
  norm_num

end DeficitByQFloor
