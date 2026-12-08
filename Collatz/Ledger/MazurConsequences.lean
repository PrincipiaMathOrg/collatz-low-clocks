import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Ledger.BoundedOrbitDensity
import Collatz.Ledger.ExitEntrance

/-! # Divergence criteria using Mazur's proved predecessor-density theorem -/

namespace CollatzConjecture

/-- Upper natural density one for bounded starts suffices for every orbit to be bounded. -/
theorem noDivergentOrbit_iff_arbitrarilyDenseBoundedOrbits_fromMazur :
    NoDivergentOrbit ↔ ArbitrarilyDenseBoundedOrbits :=
  noDivergentOrbit_iff_arbitrarily_dense_boundedOrbits positiveUnitPredecessorMass_fromMazur

/-- An eventual harmonic lower bound on disagreement is enough to exclude divergence. -/
theorem noDivergentOrbit_of_harmonicExitDisagreement_fromMazur (H : ℕ → ℕ)
    (hgain : HarmonicExitDisagreementLowerBound H) : NoDivergentOrbit :=
  noDivergentOrbit_of_harmonicExitDisagreement positiveUnitPredecessorMass_fromMazur H hgain

end CollatzConjecture
