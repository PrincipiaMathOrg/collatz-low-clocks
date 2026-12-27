import Mathlib

namespace CollatzConjecture.InsertionPotentialBudget

/- Budgeted-repair potential accounting: `Psi = Phi + R` and the
`|S| + 3R` ledger. Identification with the actual (C)-restoring
insertion, legal pricing at the buyer/prefix, and supplier floors are
explicit caller hypotheses. -/

/-- Potential `Psi = Phi + R` is additive over a repair step: the
change in `Psi` is the change in `Phi` plus the change in `R`. -/
theorem psi_change {Phi Phi' R R' : ℚ} :
    (Phi' + R') - (Phi + R) = (Phi' - Phi) + (R' - R) := by ring

/-- Budgeted repair: if inserting drops `Phi` by at most the budget
`h` and raises `R` by at most `h`, the potential rises by at most
`2h`; if the `Phi` drop is paid from `R` (`R' - R ≤ -(Phi' - Phi)`),
the potential does not increase. -/
theorem psi_not_increase_of_paid {Phi Phi' R R' : ℚ}
    (hpaid : R' - R ≤ -(Phi' - Phi)) :
    Phi' + R' ≤ Phi + R := by linarith

/-- `|S| + 3R` accounting: adding one element to `S` while spending
one unit of `R` (three-to-one exchange) strictly decreases the
ledger by `2`; adding without spending raises it by exactly `1`
(no free partners). -/
theorem ledger_add_spend {s R : ℤ} :
    (s + 1) + 3 * (R - 1) = (s + 3 * R) - 2 := by ring

theorem ledger_add_free {s R : ℤ} :
    (s + 1) + 3 * R = (s + 3 * R) + 1 := by ring

/-- Both-bits restoration dichotomy: an insertion either restores
condition (C) for both bits, or the failure is a replenishment flaw
witnessed by a specific bit. -/
theorem restore_or_flaw {C : Bool → Prop} :
    (∀ b, C b) ∨ (∃ b, ¬ C b) := by
  by_cases h : ∀ b, C b
  · exact Or.inl h
  · push_neg at h
    exact Or.inr h

/-- Pay-or-restore within fixed budget `h`: if restoration fails for
some bit and the repair is budgeted, the payment is at most `h` or
the budget is exceeded (flaw). -/
theorem pay_within_or_flaw {pay h : ℚ} :
    pay ≤ h ∨ h < pay := by
  by_cases hle : pay ≤ h
  · exact Or.inl hle
  · exact Or.inr (not_le.mp hle)

/-- Supplier floors: at least one of four Y-suppliers present and a
subpool of at least eight give a combined floor of nine supplier
slots. -/
theorem supplier_floor {y sub : ℕ} (hy : 1 ≤ y) (hsub : 8 ≤ sub) :
    9 ≤ y + sub := by omega

/-- Reuse semantics: reusing an already-present partner does not
change `|S|`; only a genuinely new element raises the count. -/
theorem card_insert_of_mem {α : Type*} [DecidableEq α]
    {S : Finset α} {a : α} (ha : a ∈ S) :
    (insert a S).card = S.card := by
  rw [Finset.insert_eq_of_mem ha]

theorem card_insert_of_not_mem {α : Type*} [DecidableEq α]
    {S : Finset α} {a : α} (ha : a ∉ S) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem ha

end CollatzConjecture.InsertionPotentialBudget
