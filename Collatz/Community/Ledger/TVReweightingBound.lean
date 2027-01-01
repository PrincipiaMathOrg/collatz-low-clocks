import Mathlib

/-!
# Sharp TV reweighting bound with explicit support

Formalizes n-f31f7223a1 section 2: for finite probability laws `P, Q` on a
common finite index set and `F` with `a ≤ F ≤ b` everywhere,
`|E_Q F - E_P F| ≤ (b - a) * TV` where `TV = (1/2) Σ |Q - P|`, and the bound
is sharp already for two-point laws (the note's `a = 601/1000`,
`b = 975/1000`, incident mean `μ = 908/1000` at low mass `67/374`).

The proof shifts by the midpoint `m = (a + b)/2`: since `Σ (Q - P) = 0`,
`E_Q F - E_P F = Σ (Q - P)(F - m)`, and `|F - m| ≤ (b - a)/2` pointwise.

Serves the R5 StepOnS coefficient toward `noDivergentOrbit` /
`noNontrivialCycle`; the support hypothesis `a ≤ F ≤ b` is explicit (the
note stresses it is not available for the actual per-piece values), and the
row-314 callbacks and ChartAsk remain open.
-/

namespace CollatzConjecture.TVReweightingBound

/-- Total variation distance `(1/2) Σ |Q - P|` between two finite laws. -/
noncomputable def tvDist {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, |Q i - P i|

/-- Sharp reweighting bound: moving a probability law by total variation
`TV` moves the expectation of an `[a, b]`-valued observable by at most
`(b - a) * TV`. -/
theorem abs_expectation_sub_le {ι : Type*} [Fintype ι] {P Q F : ι → ℝ} {a b : ℝ}
    (hP1 : ∑ i, P i = 1) (hQ1 : ∑ i, Q i = 1)
    (hF : ∀ i, a ≤ F i ∧ F i ≤ b) :
    |(∑ i, Q i * F i) - (∑ i, P i * F i)| ≤ (b - a) * tvDist P Q := by
  have hsum0 : ∑ i, (Q i - P i) = 0 := by
    rw [Finset.sum_sub_distrib, hQ1, hP1, sub_self]
  have key : (∑ i, Q i * F i) - (∑ i, P i * F i)
      = ∑ i, (Q i - P i) * (F i - (a + b) / 2) := by
    have hterm : ∀ i, (Q i - P i) * (F i - (a + b) / 2)
        = Q i * F i - P i * F i - (a + b) / 2 * (Q i - P i) := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0, mul_zero, sub_zero]
  rw [key]
  calc |∑ i, (Q i - P i) * (F i - (a + b) / 2)|
      ≤ ∑ i, |(Q i - P i) * (F i - (a + b) / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |Q i - P i| * ((b - a) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]
        have h1 := (hF i).1
        have h2 := (hF i).2
        constructor <;> linarith
    _ = (b - a) * tvDist P Q := by
        rw [← Finset.sum_mul]
        unfold tvDist
        ring

/-- Sharpness at the note's constants: the two-point law with low mass
`67/374` at `a = 601/1000` and high mass `307/374` at `b = 975/1000` has
mean `μ = 908/1000`, and concentrating all mass on the high point attains
equality in `abs_expectation_sub_le` (`E_Q F - E_P F = 67/1000 =
(b - a) * TV` with `TV = 67/374`). -/
theorem tv_bound_sharp_two_point :
    ∃ P Q : Fin 2 → ℝ,
      (∀ i, 0 ≤ P i) ∧ (∑ i, P i = 1) ∧ (∀ i, 0 ≤ Q i) ∧ (∑ i, Q i = 1)
      ∧ P 0 = 67 / 374
      ∧ (∑ i, P i * ![601 / 1000, 975 / 1000] i) = 908 / 1000
      ∧ |(∑ i, Q i * ![601 / 1000, 975 / 1000] i)
          - (∑ i, P i * ![601 / 1000, 975 / 1000] i)|
        = (975 / 1000 - 601 / 1000) * tvDist P Q := by
  refine ⟨![67 / 374, 307 / 374], ![0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · norm_num [Matrix.cons_val_zero]
  · norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · norm_num [Fin.sum_univ_two, tvDist, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]

end CollatzConjecture.TVReweightingBound
