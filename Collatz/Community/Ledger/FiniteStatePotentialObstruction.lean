import Mathlib

/-!
# FiniteStatePotentialObstruction

The abstract obstruction implication of findings note n-a039061a6a:
for a monotone, positively homogeneous operator `T` on positive
vectors (in particular the finite-state robust phase operator there,
defined as a maximum of nonnegative linear maps), if `T V ≥ λ V` for
some `V > 0` and `λ > 1`, then there is no positive `V'` with
`T V' ≤ V'`. The proof is the comparability argument of n-a039061a6a,
in one-step max-ratio form: at a coordinate `j` maximizing
`V i / V' i`, pointwise comparability `V ≤ s V'` (with
`s = V j / V' j`) and monotonicity plus positive homogeneity give
`λ V j ≤ (T V) j ≤ s (T V') j ≤ s V' j = V j`, contradicting `λ > 1`
and `V j > 0`.

The hypotheses on `T` are stated pointwise (monotonicity and positive
homogeneity for nonnegative scalars), which is weaker than being a
maximum of nonnegative linear maps, so the result applies to that
operator class.

Remainder, stated exactly: the specific certificates of
n-a039061a6a (the `L = 1, 2, 3` state operators with 36, 324 and 2916
states and minimum ratios `576 / 481 > 1`, etc., at `δ = 1 / 4`) are
not encoded here; only the abstract implication is proved. The decay
`C_h^(s) → 0` also remains open there. Both row-314 callbacks and
ChartAsk remain open.
-/

namespace CollatzConjecture.FiniteStatePotentialObstruction

/-- If `T` is monotone and positively homogeneous (for nonnegative
scalars), `V > 0` satisfies `λ V ≤ T V` pointwise with `λ > 1`, then
no positive `V'` satisfies `T V' ≤ V'` pointwise. -/
theorem no_positive_potential_of_growth {n : ℕ} (hn : 0 < n)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {lam : ℝ}
    (hmono : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → ∀ i, T x i ≤ T y i)
    (hhom : ∀ (c : ℝ) (x : Fin n → ℝ) (i : Fin n), 0 ≤ c →
      T (fun j => c * x j) i = c * T x i)
    {V V' : Fin n → ℝ} (hVpos : ∀ i, 0 < V i) (hV'pos : ∀ i, 0 < V' i)
    (hlam : 1 < lam) (hTV : ∀ i, lam * V i ≤ T V i) :
    ¬ (∀ i, T V' i ≤ V' i) := by
  intro hTV'
  obtain ⟨j, -, hjmax⟩ := Finset.univ.exists_max_image (fun i => V i / V' i)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hspos : 0 < V j / V' j := div_pos (hVpos j) (hV'pos j)
  have hle : ∀ i, V i ≤ (V j / V' j) * V' i := by
    intro i
    have h := hjmax i (Finset.mem_univ i)
    exact (div_le_iff₀ (hV'pos i)).mp h
  have hT1 : T V j ≤ T (fun k => (V j / V' j) * V' k) j := hmono V _ hle j
  have hT2 : T (fun k => (V j / V' j) * V' k) j = (V j / V' j) * T V' j :=
    hhom _ _ j (le_of_lt hspos)
  have hchain : T V j ≤ (V j / V' j) * V' j :=
    hT1.trans (by rw [hT2]; exact mul_le_mul_of_nonneg_left (hTV' j) (le_of_lt hspos))
  have hs_eq : (V j / V' j) * V' j = V j :=
    div_mul_cancel₀ _ (ne_of_gt (hV'pos j))
  have hcontra : lam * V j ≤ V j :=
    calc lam * V j ≤ T V j := hTV j
      _ ≤ (V j / V' j) * V' j := hchain
      _ = V j := hs_eq
  have hgt : V j < lam * V j :=
    calc V j = 1 * V j := (one_mul _).symm
      _ < lam * V j := mul_lt_mul_of_pos_right hlam (hVpos j)
  exact (not_le.mpr hgt) hcontra

/-- Existential form: there is no positive vector `V'` with
`T V' ≤ V'` pointwise. -/
theorem not_exists_positive_potential_of_growth {n : ℕ} (hn : 0 < n)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {lam : ℝ}
    (hmono : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → ∀ i, T x i ≤ T y i)
    (hhom : ∀ (c : ℝ) (x : Fin n → ℝ) (i : Fin n), 0 ≤ c →
      T (fun j => c * x j) i = c * T x i)
    {V : Fin n → ℝ} (hVpos : ∀ i, 0 < V i)
    (hlam : 1 < lam) (hTV : ∀ i, lam * V i ≤ T V i) :
    ¬ ∃ V' : Fin n → ℝ, (∀ i, 0 < V' i) ∧ ∀ i, T V' i ≤ V' i := by
  rintro ⟨V', hV'pos, hTV'⟩
  exact no_positive_potential_of_growth hn hmono hhom hVpos hV'pos hlam hTV hTV'

end CollatzConjecture.FiniteStatePotentialObstruction
