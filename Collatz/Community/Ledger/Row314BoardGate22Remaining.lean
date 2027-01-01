import Collatz.Community.Ledger.Row314BoardGate22Family
import Collatz.Community.Ledger.Row314BoardGateRemaining

namespace CollatzConjecture.Row314BoardGate22Remaining
open Row314BoardOriginalRemaining (Family)
open Row314CrossedFloorBatchCriterion (Remaining weight)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

theorem original_price {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    Below weight P (506752786+2415919104*j) → Q P (506752786+2415919104*j) :=
  Row314BoardGate22Family.pay22 inv j

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 34, (i.val < 21 ∧ i.val ≠ 15) ∨ i.val = 28 → Family P i := by
  rw [Row314BoardGateRemaining.remaining_iff inv]
  constructor
  · intro all i hi
    exact all i (hi.imp (fun h => ⟨by omega,h.2⟩) id)
  · intro all i hi
    by_cases this : i = 21
    · subst i
      exact Row314BoardGate22Family.family22 inv
    have ne : i.val ≠ 21 := fun h => this (Fin.ext h)
    rcases hi with ⟨lt,skip⟩ | ternary
    · exact all i (Or.inl ⟨by omega,skip⟩)
    · exact all i (Or.inr ternary)

theorem remaining_count :
    (Finset.univ.filter (fun i : Fin 34 => (i.val < 21 ∧ i.val ≠ 15) ∨ i.val = 28)).card = 21 := by
  decide +kernel

end CollatzConjecture.Row314BoardGate22Remaining
