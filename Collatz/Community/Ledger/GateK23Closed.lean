import Collatz.Community.Ledger.FactoryWitnessSound
import Collatz.Community.Ledger.GateShieldHull
import Collatz.Community.Ledger.GateK23Witness
import Collatz.Community.Ledger.GateK23Ready
import Collatz.Community.Ledger.GateK23SubReady

/-! # Gate ray k23, every Shield point, unconditional (original price `e = 30`)

`B t = 605694488338 + 3522410053632*t`. `GateK23.supports_of_ready` with its three hypotheses discharged by landed modules:

* `hhull` by `GateShieldHull.hull_sound_k23` (the witness hull list `GateK23Witness.hull` is the same list as
  `GateShieldHull.hull23`, by `rfl`);
* `GateK23Helpers.Ready` by `GateK23Ready.ready`;
* `GateK23SubHelpers.Ready` by `GateK23SubReady.ready`. -/

namespace CollatzConjecture.GateK23Closed
open Row314TwoFamilyIndependentFootprints (Shield)

/-- The k23 witness hull is the Shield hull of ray k23. -/
theorem hull_eq : GateK23Witness.hull = GateShieldHull.hull23 := rfl

/-- The hull lemma in the shape `GateK23.supports_of_ready` takes. -/
theorem hull_k23 : ∀ R, Shield (605694488338 + 3522410053632 * R) →
    R % 27 = 10 ∨ ∃ q ∈ GateK23Witness.hull, R % 2 ^ q.1 = q.2 := by
  intro R h
  rw [hull_eq]
  exact GateShieldHull.hull_sound_k23 R h

/-- **Gate ray k23, every Shield point**, unconditional, at the original price. -/
theorem supports : ∀ t, Shield (605694488338 + 3522410053632 * t) →
    Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (605694488338 + 3522410053632 * t)
      (Row314PrepaidFrontier.old (605694488338 + 3522410053632 * t)) :=
  GateK23.supports_of_ready hull_k23 GateK23Ready.ready GateK23SubReady.ready

end CollatzConjecture.GateK23Closed

#print axioms CollatzConjecture.GateK23Closed.hull_eq
#print axioms CollatzConjecture.GateK23Closed.supports
