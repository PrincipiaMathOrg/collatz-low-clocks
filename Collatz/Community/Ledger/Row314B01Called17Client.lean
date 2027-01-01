import Collatz.Community.Ledger.Row314B01Called17Original

namespace CollatzConjecture.Row314B01Called17Client
open Row314CriticalOriginal (old L)

theorem named_licence_price (j : ℕ) :
    old (127132253902162+507227047723008*j) = L*(127132253902162+507227047723008*j) :=
  Row314B01Called17Original.price j

theorem original_comparison {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (127132253902162+507227047723008*(1+2^23*v))) :
    P (127132253902162+507227047723008*(1+2^23*v)) ↔
      P (9*(127132253902162+507227047723008*(1+2^23*v))-1) :=
  Row314B01Called17Original.original inv v below

theorem original_requested29 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : Row314CommonRank.Below old P (127132253902162+507227047723008*(1+2^29*v))) :
    ThreeLowPairRank.Q P (127132253902162+507227047723008*(1+2^29*v)) := by
  have eq : 1+2^29*v=1+2^23*(64*v) := by omega
  rw [eq] at below ⊢
  exact original_comparison inv (64*v) below

#print axioms named_licence_price
#print axioms original_comparison
end CollatzConjecture.Row314B01Called17Client
