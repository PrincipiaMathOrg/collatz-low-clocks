import Collatz.Community.Ledger.NineSingleWallet

/-! # Two priceable one-helper entries, entry108 digits j = 15, 24 (part lean-73efaa084666)

Parent `B = 244+576*(k+68630377364883*t)`, helper `H = h+461689330549653504*t` with
`H%1152 = 379` and slope `0 mod 1152`; the 95-letter word (one op4) is
`11200300330003303333330033000330030330330330334121222212221122211112221222111122122111222120033`.
`NineSingleTransfers.check` holds for both entries (kernel computation); `NineSingleTransfers.prices`
then gives `H < 57*B`, and `NineSingleWallet.paid` gives `P B ↔ P (9B-1)` under
`TriplingAgreementBelowWith ThreeHeightSixRank.W P B` for every `t`. -/

namespace CollatzConjecture.NineSingleEntry108Digits
open NineSingleTransfers

def e15 : Entry := ⟨38879782875118, 68630377364883, 261551540538580987, 461689330549653504, 95,
  49034227897768741481217714618378762857852701395314421357245441152300970095⟩
def e24 : Entry := ⟨61756575330079, 68630377364883, 415447984055132155, 461689330549653504, 95,
  49034227897768741481217714618378762857852701395314421357245441152300970095⟩

theorem check15 : check e15 = true := by decide +kernel
theorem check24 : check e24 = true := by decide +kernel

/-- Helper residue `379 mod 1152` with slope `0 mod 1152`. -/
theorem residues :
    e15.h % 1152 = 379 ∧ e24.h % 1152 = 379 ∧ e15.dh % 1152 = 0 ∧ e24.dh % 1152 = 0 := by
  decide

theorem paid15 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244+576*(38879782875118+68630377364883*t))) :
    P (244+576*(38879782875118+68630377364883*t)) ↔
      P (9*(244+576*(38879782875118+68630377364883*t))-1) :=
  NineSingleWallet.paid check15 t inv below

theorem paid24 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244+576*(61756575330079+68630377364883*t))) :
    P (244+576*(61756575330079+68630377364883*t)) ↔
      P (9*(244+576*(61756575330079+68630377364883*t))-1) :=
  NineSingleWallet.paid check24 t inv below

/-- Both progressions are `NineSingleWallet.Removed`. -/
theorem removed (t : ℕ) :
    NineSingleWallet.Removed (244+576*(38879782875118+68630377364883*t)) ∧
    NineSingleWallet.Removed (244+576*(61756575330079+68630377364883*t)) :=
  ⟨⟨e15, t, check15, rfl⟩, ⟨e24, t, check24, rfl⟩⟩

#print axioms paid15
#print axioms paid24
#print axioms removed

end CollatzConjecture.NineSingleEntry108Digits
