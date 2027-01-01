import Collatz.Community.Ledger.FactoryWitnessSound
import Collatz.Community.Ledger.GateShieldHull
import Collatz.Community.Ledger.GateK24Witness
import Collatz.Community.Ledger.GateK24Ready
import Collatz.Community.Ledger.GateK24SubReady

/-! # Gate ray k24, every Shield point, unconditional (original price `e = 30`)

`B t = 2366899515154 + 7044820107264*t` (`S = 2^30*3^8`, gate `u = 20 + 64*t`). `GateK24.supports_of_ready`
with its three hypotheses discharged by landed modules:

* `hhull` by `GateShieldHull.hull_sound_k24` (the witness hull list `GateK24Witness.hull` is the same list as
  `GateShieldHull.hull24`, by `rfl`);
* `GateK24Helpers.Ready` by `GateK24Ready.ready`;
* `GateK24SubHelpers.Ready` by `GateK24SubReady.ready`. -/

namespace CollatzConjecture.GateK24Closed
open Row314TwoFamilyIndependentFootprints (Shield)

/-- The k24 witness hull is the Shield hull of ray k24. -/
theorem hull_eq : GateK24Witness.hull = GateShieldHull.hull24 := rfl

/-- The hull lemma in the shape `GateK24.supports_of_ready` takes. -/
theorem hull_k24 : ∀ R, Shield (2366899515154 + 7044820107264 * R) →
    R % 27 = 25 ∨ ∃ q ∈ GateK24Witness.hull, R % 2 ^ q.1 = q.2 := by
  intro R h
  rw [hull_eq]
  exact GateShieldHull.hull_sound_k24 R h

/-- **Gate ray k24, every Shield point**, unconditional, at the original price. -/
theorem supports : ∀ t, Shield (2366899515154 + 7044820107264 * t) →
    Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (2366899515154 + 7044820107264 * t)
      (Row314PrepaidFrontier.old (2366899515154 + 7044820107264 * t)) :=
  GateK24.supports_of_ready hull_k24 GateK24Ready.ready GateK24SubReady.ready

end CollatzConjecture.GateK24Closed

#print axioms CollatzConjecture.GateK24Closed.hull_eq
#print axioms CollatzConjecture.GateK24Closed.supports
