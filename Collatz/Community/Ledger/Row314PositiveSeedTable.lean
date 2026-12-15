import Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods

namespace CollatzConjecture.Row314PositiveSeedTable

open Row314CommonRank (Below parent)
open Row314PositiveSeedNeighborhoods (Family Ready)
open ThreeLowPairRank (Q)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6000

/-- Both arms of each of the 640 eligible seeds below 1024 are in the positive
two-cycle at clock 236. This finite check is independent of the rank. -/
theorem ready_table : ∀ i : Fin 1024, (i.val%2=0 ∨ i.val%8=7) → Ready i.val 236 := by
  decide +kernel

/-- The comparison holds on all these complete binary classes at the same
scale and promotion policy as the two official Buyer callbacks. -/
theorem whole {a : ℕ} (ha : a < 1024) (family : Family a)
    (E : ℕ → Prop) (L t : ℕ) {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : Below (Row314MiddleRaise.weight E L) P (parent (a+2^4130*t))) :
    Q P (parent (a+2^4130*t)) := by
  have size : parent a ≤ 288*2^236 := by unfold parent; omega
  exact Row314PositiveSeedNeighborhoods.whole family (by decide : 3≤236) size
    (ready_table ⟨a,ha⟩ family) E L t inv below

#print axioms ready_table
#print axioms whole
end CollatzConjecture.Row314PositiveSeedTable
