import Collatz.Community.Ledger.Row314ExceptionalMiddleOwner

/-! The exceptional selected Middle owner ray is never the residual caller behind a
discounted terminal: it is stock-paid (`Row314ExceptionalMiddleOwner.paid`), so it is
not `Residual`, and `Costly` asks for a `Residual` witness. -/
namespace CollatzConjecture.ExceptionalOwnerNotDiscounted
open Row314CommonRank (parent Guard)
open Row314TwoFamilyIndependentPointed (fee)
open Row314ExceptionalMiddleOwner (owner no_residual)

/-- No owner on the ray is a witness for `Discounted c`, for any `c`. -/
theorem owner_not_witness (t c : ℕ) :
    ¬ (Guard (owner t) ∧ Row314BatchPointed.Residual (owner t) ∧ owner t % 8 = 7 ∧
      Row314CostedPointed.terminal (owner t) c ∧
      Row314CostedPointed.oldWeight Row314FootRank.high fee (parent (owner t)) ≤
        Row314CostedPointed.oldWeight Row314FootRank.high fee c) :=
  fun w => no_residual t w.2.1

/-- Every witness of a Batch `Discounted c` lies off the exceptional owner ray. -/
theorem discounted_witness_off_ray (t c : ℕ) (dc : Row314BatchPointed.Discounted c) :
    ∃ h, h ≠ owner t ∧ Guard h ∧ Row314BatchPointed.Residual h ∧ h % 8 = 7 ∧
      Row314CostedPointed.terminal h c ∧
      Row314CostedPointed.oldWeight Row314FootRank.high fee (parent h) ≤
        Row314CostedPointed.oldWeight Row314FootRank.high fee c := by
  obtain ⟨_, h, g, r, m, tm, le⟩ := dc
  exact ⟨h, fun e => no_residual t (e ▸ r), g, r, m, tm, le⟩

/-- Restated for the Batch callback: the owner's callback is only its cheap branch. -/
theorem callback_owner (t : ℕ) :
    Row314BatchPointed.Callback (owner t) ↔ Row314BatchPointed.Discounted (parent (owner t)) := by
  constructor
  · rintro (⟨r, _⟩ | d)
    · exact absurd r (no_residual t)
    · exact d
  · intro d; exact Or.inr d

#print axioms owner_not_witness
#print axioms discounted_witness_off_ray
#print axioms callback_owner
end CollatzConjecture.ExceptionalOwnerNotDiscounted
