import Collatz.Community.Ledger.TraceWeightABeta

open Finset Filter Topology

namespace CollatzConjecture.AMImplicationCore

/- Abstract AM implication core for lean-e0e0e7b8e503
(AM implication inf density + subsolution eigenfunction
equivalence). Under stated operator hypotheses, proved:
(1) ratio defect product bound: if every factor is
    nonnegative and bounded by the corresponding defect
    factor, the products compare;
(2) subsolution integration: a pointwise subsolution
    `λ • f ≤ T f` integrates to `λ * I f ≤ I (T f)` for a
    monotone linear integral functional `I`;
(3) Haar-style integration equivalence: pointwise equal
    functions have equal integrals;
(4) positive inf-density floor: a density eventually
    bounded below by `c > 0` does not tend to zero.
NOT proved here: identification with the alpha-mixing
operator, Haar measure on the actual space, sparse reverse
sigma5/2 input. Collatz is not proved. -/

theorem ratio_defect_product {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (h : ∀ i ∈ s, a i ≤ b i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i :=
  by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
      have hab : a i ≤ b i := h i (Finset.mem_insert_self i s)
      have hprod : ∏ j ∈ s, a j ≤ ∏ j ∈ s, b j :=
        ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
          (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have hprod0 : 0 ≤ ∏ j ∈ s, a j :=
        Finset.prod_nonneg
          (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      exact mul_le_mul hab hprod hprod0 (le_trans hai hab)

theorem subsolution_integral {α : Type*} {T : (α → ℝ) → α → ℝ}
    {I : (α → ℝ) → ℝ} {f : α → ℝ} {lam : ℝ}
    (hImono : ∀ g h : α → ℝ, (∀ x, g x ≤ h x) → I g ≤ I h)
    (hIlin : I (fun x => lam * f x) = lam * I f)
    (hsub : ∀ x, lam * f x ≤ T f x) :
    lam * I f ≤ I (T f) := by
  rw [← hIlin]
  exact hImono _ _ hsub

theorem integral_congr {α : Type*} {I : (α → ℝ) → ℝ}
    {f g : α → ℝ} (h : ∀ x, f x = g x) : I f = I g := by
  congr 1
  funext x
  exact h x

theorem density_floor_not_tendsto_zero {d : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (h : ∀ᶠ n in atTop, c ≤ d n) :
    ¬ Tendsto d atTop (nhds 0) := by
  intro hd
  have hlt : ∀ᶠ n in atTop, d n < c :=
    hd.eventually (eventually_lt_nhds hc)
  obtain ⟨n, hn1, hn2⟩ := (h.and hlt).exists
  linarith

end CollatzConjecture.AMImplicationCore
