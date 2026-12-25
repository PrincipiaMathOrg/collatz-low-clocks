import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.SixDirectionBookCore

/- Abstract common-book core for lean-1448dbeae059
(positive side of the six-direction threshold via twenty
short common books). Exceptional masks 95, 123, 347 were
exact-verified in Python: each has binary popcount 6
(95=64+16+8+4+2+1, 123=64+32+16+8+2+1,
347=256+64+16+8+2+1) and is < 1024 = 2^10.
Proved here, with `Joins` an abstract book-joining
predicate: (1) downward closure: a subset of a joining
book joins, under downward monotonicity; (2) subsets of
a book of size at most 7 have size at most 7;
(3) coverage interface: if every requested set of size
at most 5 is contained in some joining book, every such
set joins; (4) exceptional mask arithmetic.
NOT proved here: the 20 concrete witness books, ray-29
direction numbering, buyer-arm joining at finite depth,
27729-stock mapping or funding obligations.
Collatz is not proved. -/

theorem joins_downward {α : Type*} {Joins : Finset α → Prop}
    (hmono : ∀ s t : Finset α, s ⊆ t → Joins t → Joins s)
    {s book : Finset α} (hsub : s ⊆ book) (hbook : Joins book) :
    Joins s :=
  hmono s book hsub hbook

theorem subset_card_le_seven {α : Type*} {s book : Finset α}
    (hsub : s ⊆ book) (hbook : book.card ≤ 7) :
    s.card ≤ 7 :=
  le_trans (Finset.card_le_card hsub) hbook

theorem coverage_of_books {α : Type*} {Joins : Finset α → Prop}
    (hmono : ∀ s t : Finset α, s ⊆ t → Joins t → Joins s)
    (hcover : ∀ s : Finset α, s.card ≤ 5 →
      ∃ book : Finset α, s ⊆ book ∧ Joins book)
    (s : Finset α) (hs : s.card ≤ 5) : Joins s := by
  obtain ⟨book, hsub, hbook⟩ := hcover s hs
  exact joins_downward hmono hsub hbook

theorem exceptional_masks :
    95 = 64 + 16 + 8 + 4 + 2 + 1 ∧
    123 = 64 + 32 + 16 + 8 + 2 + 1 ∧
    347 = 256 + 64 + 16 + 8 + 2 + 1 ∧
    95 < 1024 ∧ 123 < 1024 ∧ 347 < 1024 ∧
    95 ≠ 123 ∧ 95 ≠ 347 ∧ 123 ≠ 347 := by
  norm_num

end CollatzConjecture.SixDirectionBookCore
