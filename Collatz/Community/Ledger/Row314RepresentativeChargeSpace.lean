import Collatz.Community.Ledger.Row314Raw53RepresentativeTable
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace CollatzConjecture.Row314RepresentativeChargeSpace

open Row314Raw53RepresentativeCore (Chart Reads Payment issuer x parameter)
open Row314Raw53RepresentativeTable (entry shapes Settled)
open HeightOneJacobiChargeSeries (atCharge observed series)

noncomputable def form (i : Fin 53) : PowerSeries ℂ := atCharge (entry i).first

noncomputable def space : Submodule ℂ (PowerSeries ℂ) :=
  Submodule.span ℂ (Set.range form)

theorem dimension : FiniteDimensional ℂ space :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range form)

theorem bound : Module.finrank ℂ space ≤ 53 := by
  change Set.finrank ℂ (Set.range form) ≤ 53
  simpa only [Fintype.card_fin] using
    (finrank_range_le_card (R:=ℂ) form)

theorem charged (i : Fin 53) : form i ∈ space :=
  Submodule.subset_span (Set.mem_range_self i)

theorem formula (i : Fin 53) : form i = PowerSeries.X^(entry i).first *
    (series true + Complex.I • series false) := rfl

/-- The observed coefficient is evaluated at the physical lower head's degree. -/
theorem select (i : Fin 53) (X : ℕ) :
    observed (PowerSeries.coeff X (form i)) (3^(entry i).trits) ↔ ∃ k, X=x (entry i) k :=
  Row314Raw53RepresentativeCore.reads_iff (entry i) X

/-- For the given physical comparison the coefficient selects precisely one originating guard. -/
theorem at_most_one (i j : Fin 53) (same : (entry i).shape=(entry j).shape) (X : ℕ)
    (left : observed (PowerSeries.coeff X (form i)) (3^(entry i).trits))
    (right : observed (PowerSeries.coeff X (form j)) (3^(entry j).trits)) : i=j :=
  Row314Raw53RepresentativeTable.unique i j same X left right

theorem total_at_guard (g : Row314Raw53Original6696.Guard) (mem : g ∈ Row314Raw53Original6696.guards) (k : ℕ) :
    ∃ i : Fin 53, (entry i).g=g ∧ (entry i).shape ∈ shapes ∧
      observed (PowerSeries.coeff (x (entry i) k) (form i)) (3^(entry i).trits) ∧
      parameter (entry i) (x (entry i) k)=k := by
  obtain ⟨i,hi⟩ := Row314Raw53RepresentativeTable.every_guard g mem
  exact ⟨i,hi,Row314Raw53RepresentativeTable.listed i,(select i _).2 ⟨k,rfl⟩,
    Row314Raw53RepresentativeCore.recover _ k⟩

theorem original (fund : ∀ i X, observed (PowerSeries.coeff X (form i)) (3^(entry i).trits) →
      Payment (entry i).shape X (issuer (entry i) (parameter (entry i) X)))
    (g : Row314Raw53Original6696.Guard) (mem : g ∈ Row314Raw53Original6696.guards) (k : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314Raw53Original6696.signedBuyer g k)) :
    ThreeLowPairRank.Q P (Row314Raw53Original6696.signedBuyer g k) := by
  apply Row314Raw53RepresentativeTable.all_signed_original _ g mem k inv below
  intro p _ X i same hit
  rw [←same]
  exact fund i X hit

#print axioms bound
#print axioms total_at_guard
#print axioms original
end CollatzConjecture.Row314RepresentativeChargeSpace
