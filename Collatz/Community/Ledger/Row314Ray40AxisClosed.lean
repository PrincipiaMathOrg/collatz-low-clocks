import Collatz.Community.Ledger.Row314Ray40AxisSlice
import Collatz.Community.Ledger.Axis40Witness
import Collatz.Community.Ledger.Axis40Ready

/-! # The shared B(z) slice for ray 40 and both neighbours, removed (part m-a7fdf3c3fa44)

`cert`: at every Shield point of the common axis `B z = 5889309568786 + 7044820107264*z` the original buyer is supported
at its own price. The support is DreamingOfClouds' instantiated axis-40 witness (`Axis40Witness.supports_of_ready`, from
`Axis40FactoryWitness.supports_of_edges_guarded`), whose fit premise is anton's `Axis40Ready.ready` (all 22,883 helpers)
and whose price is `Row314Axis40Price.price`. `open_steps_iff`: `Row314Ray40AxisSlice.open_steps_iff` with the whole slice
`b ≡ 1192762830610 mod 2348273369088` removed, unconditionally. -/

namespace CollatzConjecture.Row314Ray40AxisClosed

/-- **The common axis certificate.** -/
theorem cert : Row314Ray40AxisSlice.Cert := fun z sh => Axis40Witness.supports_of_ready Axis40Ready.ready z sh

/-- **Slice removed**: both open statements reduce to the remaining sources outside the slice. -/
theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314Ray40AxisSlice.Remaining ReachesOne :=
  Row314Ray40AxisSlice.open_steps_iff cert

end CollatzConjecture.Row314Ray40AxisClosed
