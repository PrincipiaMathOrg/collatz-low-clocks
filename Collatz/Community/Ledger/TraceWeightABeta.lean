import Mathlib

namespace CollatzConjecture.TraceWeightABeta

/- Abstract unconditional core for lean-a21f5de4b61c
(Trace weight A_beta W1 W2 W3 ancestor mass, note n-efe1964bef).

`traceWeight β A = ∑ u ∈ A, (u^β)⁻¹` is the finite ancestor trace
weight `A_β(y) = ∑_{u ∈ Anc(y)} u^{-β}` with `A = Anc(y)` a finite
set of positive integers. Proved unconditionally from the
definitions alone:
(1) nonnegativity, and strict positivity when `y ∈ A`, `1 ≤ y`;
(2) monotonicity in the ancestor set: `A ⊆ B` gives
    `traceWeight β A ≤ traceWeight β B` (so `Anc(y) ⊆ Anc(Ty)`
    gives `A_β(y) ≤ A_β(Ty)`);
(3) antitonicity in `β` on positive ancestors;
(4) the pointwise lower bound `(y^β)⁻¹ ≤ traceWeight β A` for
    `y ∈ A`, hence along any orbit with monotone ancestor sets
    containing the point itself.
NOT proved here: the W3 uniform ancestor-mass estimate, the
identification of `Anc` with the LastExit ancestor sets and their
exact quantifiers, and `exists_smallExitWeight`. Those remain
explicit unproved links; Collatz is not proved. -/

/-- Finite ancestor trace weight `A_β = ∑_{u ∈ A} u^{-β}`. -/
noncomputable def traceWeight (β : ℝ) (A : Finset ℕ) : ℝ :=
  ∑ u ∈ A, ((u : ℝ) ^ β)⁻¹

theorem term_nonneg {β : ℝ} (hβ : 0 < β) (u : ℕ) :
    0 ≤ ((u : ℝ) ^ β)⁻¹ := by
  positivity

theorem traceWeight_nonneg {β : ℝ} (hβ : 0 < β) (A : Finset ℕ) :
    0 ≤ traceWeight β A :=
  Finset.sum_nonneg fun u _ => term_nonneg hβ u

/-- Monotonicity in the ancestor set (W1/W2 mechanism):
enlarging the finite ancestor set cannot decrease the trace weight. -/
theorem traceWeight_mono_anc {β : ℝ} (hβ : 0 < β) {A B : Finset ℕ}
    (hAB : A ⊆ B) : traceWeight β A ≤ traceWeight β B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB
    fun u _ _ => term_nonneg hβ u

/-- Antitonicity in the exponent on positive ancestors:
for `1 ≤ u` and `β ≤ γ`, `u^{-γ} ≤ u^{-β}`. -/
theorem traceWeight_antitone_beta {β γ : ℝ} (hβγ : β ≤ γ)
    {A : Finset ℕ} (hA : ∀ u ∈ A, 1 ≤ u) :
    traceWeight γ A ≤ traceWeight β A := by
  apply Finset.sum_le_sum
  intro u hu
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hA u hu
  have hpow : (u : ℝ) ^ β ≤ (u : ℝ) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hu1 hβγ
  have hpos : (0 : ℝ) < (u : ℝ) ^ β :=
    Real.rpow_pos_of_pos (by positivity) β
  exact inv_anti₀ hpos hpow

/-- Pointwise lower bound: the term at `y` itself is below the
full trace weight whenever `y` is one of its own ancestors. -/
theorem single_le_traceWeight {β : ℝ} (hβ : 0 < β)
    {A : Finset ℕ} {y : ℕ} (hy : y ∈ A) :
    ((y : ℝ) ^ β)⁻¹ ≤ traceWeight β A :=
  Finset.single_le_sum (fun u _ => term_nonneg hβ u) hy

theorem traceWeight_pos {β : ℝ} (hβ : 0 < β)
    {A : Finset ℕ} {y : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) :
    0 < traceWeight β A := by
  have h1 : (0 : ℝ) < ((y : ℝ) ^ β)⁻¹ := by
    have : (0 : ℝ) < (y : ℝ) ^ β :=
      Real.rpow_pos_of_pos (by exact_mod_cast hy1) β
    positivity
  exact lt_of_lt_of_le h1 (single_le_traceWeight hβ hy)

/-- Orbit form: if ancestor sets grow along `T` and each point is
its own ancestor, the trace weight is monotone along the orbit and
bounded below by the starting point's own term, for every `β > 0`
(in particular for `1 < β < 2`). -/
theorem orbit_mono_and_lower {β : ℝ} (hβ : 0 < β)
    (Anc : ℕ → Finset ℕ) (T : ℕ → ℕ)
    (hmono : ∀ y, Anc y ⊆ Anc (T y))
    (hself : ∀ y, y ∈ Anc y) (y : ℕ) :
    traceWeight β (Anc y) ≤ traceWeight β (Anc (T y)) ∧
      ((y : ℝ) ^ β)⁻¹ ≤ traceWeight β (Anc (T y)) :=
  ⟨traceWeight_mono_anc hβ (hmono y),
   le_trans (single_le_traceWeight hβ (hself y))
     (traceWeight_mono_anc hβ (hmono y))⟩

/-- The `1 < β < 2` regime of the note, as a corollary. -/
theorem orbit_mono_and_lower_beta12 {β : ℝ} (hβ1 : 1 < β) (_hβ2 : β < 2)
    (Anc : ℕ → Finset ℕ) (T : ℕ → ℕ)
    (hmono : ∀ y, Anc y ⊆ Anc (T y))
    (hself : ∀ y, y ∈ Anc y) (y : ℕ) :
    traceWeight β (Anc y) ≤ traceWeight β (Anc (T y)) ∧
      ((y : ℝ) ^ β)⁻¹ ≤ traceWeight β (Anc (T y)) :=
  orbit_mono_and_lower (by linarith) Anc T hmono hself y

end CollatzConjecture.TraceWeightABeta
