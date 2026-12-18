import Collatz.Community.Ledger.Row314Exact64Finite
import Collatz.Community.Ledger.Row314Exact64Prior
import Collatz.Community.Ledger.Row314Source4575Paid
import Collatz.Community.Ledger.Row314PaidCrossed

namespace CollatzConjecture.Row314Exact64Purchase
open Row314CommonRank (parent Paid)
open Row314Exact64Finite (source stock)

set_option exponentiation.threshold 2048

/-- The original stock identity on the same cofactor used by both partitions. -/
theorem source_stock (t : ℕ) : stock (source t) = 2^65*source t := by
  have e : source t = Row314Source4575Paid.source (4522622365+8589934592*t) := by
    unfold source Row314Source4575Paid.source
    omega
  rw [e]
  exact Row314Source4575Paid.source_stock _

/-- A single strictly cheaper ternary-unit donor attaches to both physical arms,
with its orientation recorded in the original stock predicate. -/
theorem funded {h t : ℕ} (eqn : parent h=source t) :
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h := by
  have candidate : ∃ d : ℕ, 0<d ∧ d%9=1 ∧ stock d<2^65*source t ∧
      ((Row314SmallerTransfers.Meets (source t) d ∧
        Row314SmallerTransfers.Meets (9*source t-1) (9*d-1)) ∨
       (Row314SmallerTransfers.Meets (source t) (9*d-1) ∧
        Row314SmallerTransfers.Meets (9*source t-1) d)) := by
    by_cases e : t%4=1 ∨ t%8=2
    · exact Row314Exact64Finite.finite t e
    · obtain ⟨d,hp,hr,lt,meet⟩ := Row314Exact64Prior.complement t e
      exact ⟨d,hp,hr,lt,Or.inl meet⟩
  obtain ⟨d,hp,hr,lt,contact⟩ := candidate
  rw [←source_stock,←eqn] at lt
  rw [←eqn] at contact
  rcases contact with straight | crossed
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d,hp,hr,lt,straight⟩)))
  · exact Or.inr ⟨d,hp,hr,lt,crossed⟩

#print axioms source_stock
#print axioms funded
end CollatzConjecture.Row314Exact64Purchase
