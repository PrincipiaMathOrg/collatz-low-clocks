import Collatz.Community.Ledger.HeightOnePairedRecords
import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314PairedActive

open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Active)
open HeightOnePairedRecords (record)

private theorem no_larger {b c k : ℕ} (ab : Active old b) (ac : Active old c)
    (price : old c < old b) (same : record shortcutStep k c = record shortcutStep k b) : False := by
  obtain ⟨_, P, inv, below, fails⟩ := ab
  exact fails (HeightOnePairedRecords.matched inv ac.1.1 ac.1.2 price same below)

/-- At any fixed horizon, no two original active buyers share both endpoints. -/
theorem injective {b c k : ℕ} (ab : Active old b) (ac : Active old c)
    (same : record shortcutStep k b = record shortcutStep k c) : b = c := by
  rcases lt_trichotomy (old b) (old c) with cheaper | tie | dearer
  · exact (no_larger ac ab cheaper same).elim
  · exact Row314CriticalOriginal.original_distinct ab ac tie
  · exact (no_larger ab ac dearer same.symm).elim

#print axioms injective
end CollatzConjecture.Row314PairedActive
