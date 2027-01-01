import Collatz.Community.Ledger.Row314Depth1770Paid
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.Row314Depth1770Charge
open HeightOneJacobiChargeSeries (observed atCharge)
open Row314Depth1770Paid (Ticket roster)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

theorem physical_degree (r k B : ℕ) :
    observed (PowerSeries.coeff B (atCharge (82+576*r))) (2^6*3^(2+k)) ↔
      ∃ t, B=82+576*(r+3^k*t) := by
  rw [HeightOneJacobiChargeSeries.observed_iff,HeightOneBuyerCoefficient.selected_iff]
  have same (t : ℕ) : 82+576*r+2^6*3^(2+k)*t=82+576*(r+3^k*t) := by
    rw [pow_add]; ring
  simp only [same]

theorem original {B : ℕ} (e : Ticket) (mem : e∈roster)
    (hit : observed (PowerSeries.coeff B (atCharge (82+576*e.residue))) (2^6*3^(2+1770)))
    {P : ℕ → Prop} (inv : Inv P) (below : Below old P B) : ThreeLowPairRank.Q P B := by
  obtain ⟨t,rfl⟩ := (physical_degree e.residue 1770 B).mp hit
  exact Row314Depth1770Paid.original e mem t inv below

#print axioms physical_degree
#print axioms original
end CollatzConjecture.Row314Depth1770Charge
