import Collatz.Community.Routes.ComplementaryArcGraph
import Collatz.Community.Ledger.ComplementaryArcGraph

namespace CollatzConjecture.ComplementaryArcGraphDischarge

/-- Exact discharge of the route's G21 statement by the independent
residue-graph module. -/
theorem card_le_modulus_sub_gcd {m k tau : ℕ} (hm : 0 < m)
    (htau : (tau : ZMod m) ≠ 0) (B : Fin k → ZMod m)
    (havoid : ∀ i j : Fin k, i < j →
      B j - B i ≠ 0 ∧ B j - B i ≠ (tau : ZMod m)) :
    k ≤ m - Nat.gcd m tau := by
  exact CollatzConjecture.ComplementaryArcGraph.card_le_modulus_sub_gcd hm htau B havoid

#print axioms card_le_modulus_sub_gcd

end CollatzConjecture.ComplementaryArcGraphDischarge
