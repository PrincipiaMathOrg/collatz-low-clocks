import Collatz.Community.Ledger.HeavyLockLowWords
import Collatz.Community.Ledger.HeavyLockSeeds120
namespace CollatzConjecture.HeavyLockUnequal120
open HeavyLockSeedGeometry HeavyLockSeedWindow
set_option maxRecDepth 30000
private theorem same : HeavyLockLowWords.rows=HeavyLockSeeds120.rows := by decide +kernel
theorem different {s : Seed} (h : s∈HeavyLockSeeds120.rows) : Unequal s :=
  (HeavyLockLowWords.all_good (by rwa [same])).2
#print axioms different
end CollatzConjecture.HeavyLockUnequal120
