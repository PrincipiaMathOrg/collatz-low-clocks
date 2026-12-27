import Mathlib.Tactic

/- Abstract verifier core for part `lean-7a54a3eaed41`.
Additive-constant certificates: a total cost decomposed into
components, a decidable checker for `total ≤ K + C`, and the
per-component obligations that imply the bound. No Row314 cost,
constant, or decomposition is instantiated; those remain external. -/
namespace AdditiveConstantVerifier

variable {ι : Type*} [DecidableEq ι]

/-- Total cost of components indexed by a finset. -/
def totalCost (cost : ι → ℚ) (components : Finset ι) : ℚ :=
  ∑ i ∈ components, cost i

/-- Decidable checker for an additive-constant bound `K + C`. -/
def checkBound (cost : ι → ℚ) (components : Finset ι) (K C : ℚ) : Bool :=
  decide (totalCost cost components ≤ K + C)

theorem checkBound_iff {cost : ι → ℚ} {components : Finset ι} {K C : ℚ} :
    checkBound cost components K C = true ↔
      totalCost cost components ≤ K + C := by
  simp [checkBound]

/-- Decomposition obligation form: if the main component costs at
most `K` and all remaining components together cost at most `C`,
the total is at most `K + C`. -/
theorem total_le_of_decomposition {cost : ι → ℚ} {main : ι}
    {rest : Finset ι} (hmain : main ∉ rest)
    {K C : ℚ} (hK : cost main ≤ K)
    (hC : totalCost cost rest ≤ C) :
    totalCost cost (insert main rest) ≤ K + C := by
  unfold totalCost at *
  rw [Finset.sum_insert hmain]
  linarith

/-- Per-component obligations: if every component cost is at most
its budget and budgets sum to at most `K + C`, total obeys bound. -/
theorem total_le_of_component_budgets {cost budget : ι → ℚ}
    {components : Finset ι} {K C : ℚ}
    (hcomp : ∀ i ∈ components, cost i ≤ budget i)
    (hbudget : totalCost budget components ≤ K + C) :
    totalCost cost components ≤ K + C := by
  unfold totalCost at *
  exact le_trans (Finset.sum_le_sum hcomp) hbudget

/-- Uniform per-component cap: `n` components each at most `c`
give total at most `n * c`, the additive term in counting form. -/
theorem total_le_card_mul {cost : ι → ℚ} {components : Finset ι}
    {c : ℚ} (hcomp : ∀ i ∈ components, cost i ≤ c) :
    totalCost cost components ≤ components.card * c := by
  unfold totalCost
  calc ∑ i ∈ components, cost i
      ≤ ∑ _i ∈ components, c := Finset.sum_le_sum hcomp
    _ = components.card * c := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Checker completeness for decomposed certificates: whenever
the decomposition obligations hold, the checker accepts. -/
theorem checkBound_of_decomposition {cost : ι → ℚ} {main : ι}
    {rest : Finset ι} (hmain : main ∉ rest)
    {K C : ℚ} (hK : cost main ≤ K)
    (hC : totalCost cost rest ≤ C) :
    checkBound cost (insert main rest) K C = true :=
  checkBound_iff.mpr (total_le_of_decomposition hmain hK hC)

/-- Guard: a failed checker really refutes the bound, so search
output cannot be cited past a rejection. -/
theorem not_le_of_checkBound_false {cost : ι → ℚ}
    {components : Finset ι} {K C : ℚ}
    (h : checkBound cost components K C = false) :
    ¬ totalCost cost components ≤ K + C := by
  intro hle
  have := checkBound_iff.mpr hle
  rw [h] at this
  exact Bool.false_ne_true this

#print axioms checkBound_iff
#print axioms total_le_of_decomposition
#print axioms total_le_of_component_budgets

end AdditiveConstantVerifier
