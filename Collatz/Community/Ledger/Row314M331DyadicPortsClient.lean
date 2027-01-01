import Collatz.Community.Ledger.Row314M331DyadicPorts

namespace CollatzConjecture.Row314M331DyadicPortsClient
open Row314M331DyadicPorts
set_option exponentiation.threshold 8000

def buyer (s : ℕ) := 1923211028885266+3043362286338048*s

theorem physical_price {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P) (t : ℕ)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (residue+2^5237*t))) :
    ThreeLowPairRank.Q P (buyer (residue+2^5237*t)) := by
  have eq : buyer (residue+2^5237*t) = 82+576*(start+stride*t) := by
    unfold buyer start stride
    ring
  rw [eq] at below ⊢
  exact all_lifts inv t below

#print axioms physical_price
end CollatzConjecture.Row314M331DyadicPortsClient
