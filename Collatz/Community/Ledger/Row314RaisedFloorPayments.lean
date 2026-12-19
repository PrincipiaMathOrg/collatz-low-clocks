import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314IndependentUnitFloor
import Collatz.Community.Ledger.Row314DenseBoundedTariffs
import Collatz.Community.Ledger.Row314FloorTowerDenseShells

namespace CollatzConjecture.Row314RaisedFloorPayments

open Row314CommonRank (parent Paid)
open Row314IndependentUnitFloor (receiver)
open Row314MiddleRaise (price weight)

/-- The selected Floor receiver is protected against every Middle promotion. -/
theorem unit (E : ℕ → Prop) (s : ℕ) (hs : s%3^11=95159) :
    price E (parent (127+288*s))=1 := by
  have hs' : s=95159+177147*(s/177147) := by
    change s%177147=95159 at hs
    omega
  have addr : parent (127+288*s)=receiver (s/177147) := by
    unfold receiver Row314IndependentUnitFloor.receiverIndex Row314IndependentUnitFloor.s
    congr 1
    omega
  rw [addr,Row314MiddleRaise.at_floor (Row314IndependentUnitFloor.floor _)]
  exact Row314IndependentUnitFloor.receiver_fee _

theorem order {h c L : ℕ} (E : ℕ → Prop) (live : ThreeRow224Price.Live (parent h))
    (small : c<parent h) (ball : ∃ s, c=parent (127+288*s) ∧ s%3^11=95159) :
    weight E L c < weight E L (parent h) := by
  obtain ⟨s,hs,cls⟩ := ball
  have phase : s=95159+177147*(s/177147) := by
    change s%177147=95159 at cls
    omega
  have addr : c=receiver (s/177147) := by
    rw [hs]
    unfold receiver Row314IndependentUnitFloor.receiverIndex Row314IndependentUnitFloor.s
    congr 1
    omega
  rw [addr] at small ⊢
  rw [Row314MiddleRaise.weight_eq
    (fun pr => pr.2.2.2.1 (Row314IndependentUnitFloor.floor _)) L]
  exact (Row314IndependentUnitFloor.order live small).trans_le
    (Row314MiddleRaise.weight_le E L (parent h))

/-- The same ray works at the actual fee for every promotion policy and scale.
The BuyerFootprints weight is the instance E = BuyerFootprints.Allowed L. -/
theorem dense (h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ E L, Paid (weight E L) h := by
  obtain ⟨r,e,all⟩ := Row314DenseBoundedTariffs.dense_tariffs 0 h0 d A odd
  refine ⟨r,e,fun v fam E L => ?_⟩
  exact all v fam (price E) L (Row314TariffBottom.ceiling Row314FootRank.high)
    (Row314MiddleRaise.positive E _) (fun s hs => (unit E s hs).le)

#print axioms unit
#print axioms order
#print axioms dense
end CollatzConjecture.Row314RaisedFloorPayments
