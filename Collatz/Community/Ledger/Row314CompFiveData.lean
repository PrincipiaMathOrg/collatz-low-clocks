import Collatz.Community.Ledger.Row314CompFivePackets0
import Collatz.Community.Ledger.Row314CompFivePackets1
import Collatz.Community.Ledger.Row314CompFivePackets2
import Collatz.Community.Ledger.Row314CompFivePackets3
import Collatz.Community.Ledger.Row314CompFivePackets4
import Collatz.Community.Ledger.Row314CompFivePackets5
import Collatz.Community.Ledger.Row314CompFivePackets6
import Collatz.Community.Ledger.Row314CompFivePackets7
import Collatz.Community.Ledger.Row314CompFivePackets8
import Collatz.Community.Ledger.Row314CompFivePackets9
import Collatz.Community.Ledger.Row314CompFivePackets10
import Collatz.Community.Ledger.Row314CompFivePackets11
import Collatz.Community.Ledger.Row314CompFivePackets12
import Collatz.Community.Ledger.Row314CompFivePackets13

namespace CollatzConjecture.Row314CompFiveData
open Row314EnvelopeFootprintBatch (Node forms PaidBefore check)
open Row314EnvelopeFootprint (FormMem PaidAt Buyer)
open Row314EnvelopePacked (Packet materialize)

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def Foot (c : ℕ) : Prop := region0 c ∨ region1 c ∨ region2 c ∨ region3 c ∨ region4 c ∨ region5 c ∨ region6 c ∨ region7 c ∨ region8 c ∨ region9 c ∨ region10 c ∨ region11 c ∨ region12 c ∨ region13 c
theorem paid {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ i n, header i = some n → PaidAt Foot P n := by
  have z := Row314EnvelopeFootprintBatch.paidBefore_zero (cheap:=Foot) (P:=P) (header:=header)
  have z0 := payRegion0 inv z (fun _ h => (Or.inl h))
  have z1 := payRegion1 inv z0 (fun _ h => (Or.inr (Or.inl h)))
  have z2 := payRegion2 inv z1 (fun _ h => (Or.inr (Or.inr (Or.inl h))))
  have z3 := payRegion3 inv z2 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have z4 := payRegion4 inv z3 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have z5 := payRegion5 inv z4 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  have z6 := payRegion6 inv z5 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  have z7 := payRegion7 inv z6 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  have z8 := payRegion8 inv z7 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  have z9 := payRegion9 inv z8 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  have z10 := payRegion10 inv z9 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  have z11 := payRegion11 inv z10 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  have z12 := payRegion12 inv z11 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  have z13 := payRegion13 inv z12 (fun _ h => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))
  intro i n hit
  exact z13 i (header_bound hit) n hit

#print axioms paid

end CollatzConjecture.Row314CompFiveData
