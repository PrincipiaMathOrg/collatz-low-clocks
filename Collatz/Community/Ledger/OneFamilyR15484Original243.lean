import Collatz.Community.Ledger.OneFamilyR15484SourceCensus
import Collatz.Community.Ledger.OneFamilyR15484Guard243

namespace CollatzConjecture.OneFamilyR15484Original243
open OneFamilyR15484Guard243
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)

theorem original_owners : Owners := by
  intro r mem k t eq
  exact OneFamilyR15484SourceCensus.owners mem eq

theorem original_sparse {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) (pos : 0 < j)
    (phase : 2^14 * 3^243 ∣ j)
    (below : TriplingAgreementBelowWith V P (face j)) :
    Q P (face j) := by
  obtain ⟨u, rfl⟩ := phase
  have hu : 0 < u := by
    by_contra! h
    have hz : u = 0 := by omega
    simp [hz] at pos
  exact at_original_prices original_owners hp u hu below

#print axioms original_owners
#print axioms original_sparse
end CollatzConjecture.OneFamilyR15484Original243
