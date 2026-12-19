import Mathlib

namespace CollatzConjecture.BookSmallerGatePay

/-- Book smaller gate pay core (conditional interface): if a gate
buy at a smaller Live row implies Q value `f t` (explicit hypothesis
`hpay`), then gate + smaller row gives `Q (f t)`. Identifying Book
gates/Live rows/Q with Gate/Smaller/Q is unproved. -/
theorem book_smaller_gate_pay {α : Type*} {Gate Smaller : α → Prop}
    {Q : α → Prop} {f : α → α}
    (hpay : ∀ t, Gate t → Smaller t → Q (f t))
    {t : α} (hg : Gate t) (hs : Smaller t) :
    Q (f t) := hpay t hg hs

theorem book_pay_mono {α : Type*} {Q : α → Prop} {f : α → α}
    (hmono : ∀ t, Q t → Q (f t)) {t : α} (h : Q t) :
    Q (f t) := hmono t h

end CollatzConjecture.BookSmallerGatePay
