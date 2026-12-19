import Collatz.Community.Ledger.Row314Ray29PairedReturn

namespace CollatzConjecture.Row314Ray29PairedReturnClient

set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool)
open Row314Ray29Transfer (B)
open ThreeLowPairRank (Q)

theorem named_contacts (u : ℕ) :
    shortcutStep^[144] (B (7492546015075267573748676035531874598458265 + 2^144*u)) = B (8797195080652260244503056753591712606752461 + 3^91*u) ∧
    shortcutStep^[144] (9*B (7492546015075267573748676035531874598458265 + 2^144*u)-1) = 9*B (8797195080652260244503056753591712606752461 + 3^91*u)-1 :=
  Row314Ray29PairedReturn.contacts u

theorem named_price_ratio (u : ℕ) : 3^91*old (B (7492546015075267573748676035531874598458265 + 2^144*u)) < 2^144*old (B (8797195080652260244503056753591712606752461 + 3^91*u)) :=
  Row314Ray29PairedReturn.price_ratio u

theorem named_purchase {P : ℕ → Prop} (inv : Inv P) (u R : ℕ)
    (pool : Pool P R) (price : old (B (7492546015075267573748676035531874598458265 + 2^144*u)) < R) : Q P (B (8797195080652260244503056753591712606752461 + 3^91*u)) :=
  Row314Ray29PairedReturn.purchase inv u R pool price

theorem named_at_buyer {P : ℕ → Prop} (inv : Inv P) (u : ℕ)
    (below : Row314CommonRank.Below old P (B (8797195080652260244503056753591712606752461 + 3^91*u))) : Q P (B (8797195080652260244503056753591712606752461 + 3^91*u)) :=
  Row314Ray29PairedReturn.at_buyer inv u below

theorem repeated_lower (u : ℕ) :
    shortcutStep^[288] (B (14812186440748506230268822997732968721031877407166852313112673027085125762040129196953 + 2^288*u)) = B (20419672745768806024773270722347258679597768005836743439711126638966192288540488338700 + 3^182*u) := by
  have hd : Row314Ray29PairedReturn.donor (Row314Ray29PairedReturn.inner u) = 14812186440748506230268822997732968721031877407166852313112673027085125762040129196953 + 2^288*u := by
    simp only [Row314Ray29PairedReturn.donor, Row314Ray29PairedReturn.inner, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
    rfl
  have hm : Row314Ray29PairedReturn.source (Row314Ray29PairedReturn.outer u) = 20419672745768806024773270722347258679597768005836743439711126638966192288540488338700 + 3^182*u := by
    simp only [Row314Ray29PairedReturn.source, Row314Ray29PairedReturn.outer, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
    rfl
  rw [← hd, ← hm]
  exact (Row314Ray29PairedReturn.twice u).1

end CollatzConjecture.Row314Ray29PairedReturnClient
