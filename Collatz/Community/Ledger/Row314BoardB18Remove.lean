import Collatz.Community.Ledger.Row314WeightedRepresentatives

namespace CollatzConjecture.Row314BoardB18Remove
open Row314WeightedRepresentatives (EarlierSparse Issuer Rows Sparse)
open Row314JointPhysicalCharges (chargeRadius modulus degree_selects)
open Row314CrossedFloorBatchCriterion (Remaining)
open Row314NestedSiblingRule (Mark)
open Row314BoardOriginalRemaining (Required)
open Row314CommonRank (parent)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

abbrev Row (M : ℕ) (i : Fin 19) : Prop := ∀ u,
  HeightOneSparseJacobiOriginal.Accepts (parent (2*u)) (chargeRadius i) (modulus i) →
  Mark Extra (parent (2*u)) → Issuer M (parent (2*u)) → EarlierSparse M (parent (2*u)) →
  Required ReachesOne u


abbrev Excluded (M : ℕ) : Prop := ∀ {u : ℕ}, u%262144=224419 →
  Mark Extra (parent (2*u)) → EarlierSparse M (parent (2*u)) → False

theorem b18 {M : ℕ} (closed : Excluded M) : Row M ⟨17,by decide⟩ := by
  intro u degree mark _ prior
  have addr := (degree_selects ⟨17,by decide⟩ u).mp degree
  change u%262144=224419 at addr
  exact False.elim (closed addr mark prior)

theorem restore {M : ℕ} (closed : Excluded M)
    (rest : ∀ i : Fin 19, i.val≠15 → i.val≠17 → Row M i) : Rows M := by
  intro i old
  by_cases eqn : i.val=17
  · have v : i=⟨17,by decide⟩ := Fin.ext eqn
    subst i
    exact b18 closed
  · exact rest i old eqn

#print axioms restore
end CollatzConjecture.Row314BoardB18Remove
