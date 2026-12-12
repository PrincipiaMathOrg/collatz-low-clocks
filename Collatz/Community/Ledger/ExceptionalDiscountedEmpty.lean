import Collatz.Community.Ledger.Row314ExceptionalOwnerProjection
import Collatz.Community.Ledger.Row314ExceptionalOwnerExclusion

namespace CollatzConjecture.ExceptionalDiscountedEmpty
open Row314GraphModularAvoid (Ray In)

theorem not_discounted_of_target {c : ℕ} {t : Ray}
    (memT : t ∈ Row314ExceptionalOwnerProjection.targets) (target : In t c) :
    ¬ Row314BatchPointed.Discounted c := by
  intro discount
  obtain ⟨b, keep, p, mem, inside⟩ :=
    Row314ExceptionalOwnerProjection.discounted_owner memT target discount
  exact Row314ExceptionalOwnerExclusion.not_keep ⟨p, mem, inside⟩ keep

theorem not_discounted_p2 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (15101613134065810 + 15199648742375424 * w) := by
  apply not_discounted_of_target (t := (15101613134065810, 15199648742375424))
  · simp [Row314ExceptionalOwnerProjection.targets]
  · unfold In; simp [Nat.add_mul_mod_self_left]

theorem not_discounted_ratio (w : ℕ) :
    ¬ Row314BatchPointed.Discounted (161083873430035858 + 162129586585337856 * w) := by
  apply not_discounted_of_target (t := (161083873430035858, 162129586585337856))
  · simp [Row314ExceptionalOwnerProjection.targets]
  · unfold In; simp [Nat.add_mul_mod_self_left]

theorem not_discounted_h17 (w : ℕ) :
    ¬ Row314BatchPointed.Discounted
      (109966590928237735570 + 110680464442257309696 * w) := by
  apply not_discounted_of_target (t := (109966590928237735570, 110680464442257309696))
  · simp [Row314ExceptionalOwnerProjection.targets]
  · unfold In; simp [Nat.add_mul_mod_self_left]

#print axioms not_discounted_p2
#print axioms not_discounted_h17
end CollatzConjecture.ExceptionalDiscountedEmpty
