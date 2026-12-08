import Collatz.Community.Ledger.ComplementaryArcGraph

namespace CollatzConjecture.Routes.ComplementaryArcGraph

/-- The exact finite residue-graph bound from audit G21. Only forward
differences are excluded; the nonzero displacement hypothesis is essential. -/
theorem card_le_modulus_sub_gcd {m k tau : ℕ} (hm : 0 < m)
    (htau : (tau : ZMod m) ≠ 0) (B : Fin k → ZMod m)
    (havoid : ∀ i j : Fin k, i < j →
      B j - B i ≠ 0 ∧ B j - B i ≠ (tau : ZMod m)) :
    k ≤ m - Nat.gcd m tau := by
  exact CollatzConjecture.ComplementaryArcGraph.card_le_modulus_sub_gcd hm htau B havoid

end CollatzConjecture.Routes.ComplementaryArcGraph
