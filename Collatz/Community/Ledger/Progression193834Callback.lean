import Collatz.Community.Ledger.Progression193834Share
import Collatz.Community.Ledger.TauStep193834

/-! # The literal Vτ callback on the counted parents `B ≡ 193834 mod 995328`

Part lean-5cc88506806b. `Progression193834Share.callback_share` (@mali) bounds the original
sparse count by the parents of this progression carrying any property `Q` that holds at every
sparse member. Here `Q` is the literal Vτ callback at the fuel `Nat.size` of `S`, supplied by
`TauStep193834.step_193834` (@michaelcole: `TauRankReduction.step_tau_meeting` with the
12/4 meeting and `tau B = 4B - 1`, the ray test `paper_sep` checked over all 295 chunks).

`callback_share`: for every `X ≥ 2 ^ 39`,
  `#{c ≤ X : S c} ≤ 18822 * 24 * 2 ^ 44 *
     #{B ≤ X : LiveParent 775335 3981312 193834 995328 B ∧ S B ∧ B ≡ 193834 ∧ VtauCallback B}`.

`callback_of` / `callback_share_of` are the forms with the ray test as a hypothesis. -/

namespace CollatzConjecture.Progression193834Callback

open FullHorizonOccupancy FullHorizonShare AffinePhysicalShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport TauRankReduction

/-- The literal Vτ callback at `B`, at the fuel `Nat.size` of `S`: Step at the rank `Vτ`. -/
def VtauCallback (B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
    TriplingAgreementBelowWith (Vtau Nat.size paperRequests) P B →
      TriplingOneFamilySparseRequests.Q P B

/-- Every sparse member of the progression has the Vτ callback (given the ray test). -/
theorem callback_of (hsep : paperRequests.all TauStep193834Defs.sepOK = true)
    (B : ℕ) (hS : S B) (hB : B % 995328 = 193834) : VtauCallback B := by
  intro P hp below
  obtain ⟨t, rfl⟩ : ∃ t, B = 193834 + 995328 * t := ⟨B / 995328, by omega⟩
  exact TauStep193834Defs.step_193834_of hsep hp t hS below

/-- The count with the ray test as a hypothesis. -/
theorem callback_share_of (hsep : paperRequests.all TauStep193834Defs.sepOK = true)
    (X : ℕ) (large : 2 ^ 39 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 44 * (upTo (fun B => LiveParent 775335 3981312 193834 995328 B ∧
        (S B ∧ B % 995328 = 193834 ∧ VtauCallback B)) X).card :=
  Progression193834Share.callback_share VtauCallback (callback_of hsep) X large

/-- Every sparse member of the progression has the literal Vτ callback, unconditionally. -/
theorem callback (B : ℕ) (hS : S B) (hB : B % 995328 = 193834) : VtauCallback B :=
  callback_of TauStep193834.paper_sep B hS hB

/-- **The population result.** For `X ≥ 2 ^ 39`, the original sparse parents up to `X` number at
most `18822 * 24 * 2 ^ 44` times the distinct parents `B ≤ X` of this progression that have an
actual live source `775335 + 3981312 t`, lie in `S`, and carry the literal Vτ callback. -/
theorem callback_share (X : ℕ) (large : 2 ^ 39 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 44 * (upTo (fun B => LiveParent 775335 3981312 193834 995328 B ∧
        (S B ∧ B % 995328 = 193834 ∧ VtauCallback B)) X).card :=
  callback_share_of TauStep193834.paper_sep X large

#print axioms callback_of
#print axioms callback_share_of
#print axioms callback
#print axioms callback_share

end CollatzConjecture.Progression193834Callback
