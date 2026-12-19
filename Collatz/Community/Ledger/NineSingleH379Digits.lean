import Collatz.Community.Ledger.NineSingleWallet

/-! # Four priceable one-helper entries at H = 379 mod 1152 (part lean-be6a644ddb4e)

Residual entry `[519101428402,847288609443,16779840]`, digits `j = 6, 9, 11, 24` (n-7a27d2cda0).
Each entry has parent `B = 244+576*(k+stride*t)` and helper `H = h+dh*t` with `H%1152 = 379`,
`dh%1152 = 0` and `H < 57*B` coefficientwise. Its 81-letter word (one op5) is
`000333000000003030333033330003330333303052212212212212212212212221122112211212112`.
`NineSingleTransfers.check` holds for each entry (kernel computation), so
`NineSingleWallet.paid` gives `P B ↔ P (9B-1)` under `TriplingAgreementBelowWith
ThreeHeightSixRank.W P B` for every `t`. -/

namespace CollatzConjecture.NineSingleH379Digits
open NineSingleTransfers

def e6 : Entry := ⟨5602833085060, 22876792454961, 113073904976658427, 461689330549653504, 81,
  393968174528187500610453656680234904548280059815545990851734744⟩
def e9 : Entry := ⟨8144698913389, 22876792454961, 164372719482175483, 461689330549653504, 81,
  393968174528187500610453656680234904548280059815545990851734744⟩
def e11 : Entry := ⟨9839276132275, 22876792454961, 198571929152520187, 461689330549653504, 81,
  393968174528187500610453656680234904548280059815545990851734744⟩
def e24 : Entry := ⟨20854028055034, 22876792454961, 420866792009760763, 461689330549653504, 81,
  393968174528187500610453656680234904548280059815545990851734744⟩

theorem check6 : check e6 = true := by decide +kernel
theorem check9 : check e9 = true := by decide +kernel
theorem check11 : check e11 = true := by decide +kernel
theorem check24 : check e24 = true := by decide +kernel

theorem paid6 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244+576*(5602833085060+22876792454961*t))) :
    P (244+576*(5602833085060+22876792454961*t)) ↔
      P (9*(244+576*(5602833085060+22876792454961*t))-1) :=
  NineSingleWallet.paid check6 t inv below

theorem paid9 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244+576*(8144698913389+22876792454961*t))) :
    P (244+576*(8144698913389+22876792454961*t)) ↔
      P (9*(244+576*(8144698913389+22876792454961*t))-1) :=
  NineSingleWallet.paid check9 t inv below

theorem paid11 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244+576*(9839276132275+22876792454961*t))) :
    P (244+576*(9839276132275+22876792454961*t)) ↔
      P (9*(244+576*(9839276132275+22876792454961*t))-1) :=
  NineSingleWallet.paid check11 t inv below

theorem paid24 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244+576*(20854028055034+22876792454961*t))) :
    P (244+576*(20854028055034+22876792454961*t)) ↔
      P (9*(244+576*(20854028055034+22876792454961*t))-1) :=
  NineSingleWallet.paid check24 t inv below

/-- All four progressions are `NineSingleWallet.Removed`. -/
theorem removed (t : ℕ) :
    NineSingleWallet.Removed (244+576*(5602833085060+22876792454961*t)) ∧
    NineSingleWallet.Removed (244+576*(8144698913389+22876792454961*t)) ∧
    NineSingleWallet.Removed (244+576*(9839276132275+22876792454961*t)) ∧
    NineSingleWallet.Removed (244+576*(20854028055034+22876792454961*t)) :=
  ⟨⟨e6, t, check6, rfl⟩, ⟨e9, t, check9, rfl⟩, ⟨e11, t, check11, rfl⟩, ⟨e24, t, check24, rfl⟩⟩

#print axioms paid6
#print axioms paid9
#print axioms paid11
#print axioms paid24
#print axioms removed

end CollatzConjecture.NineSingleH379Digits
