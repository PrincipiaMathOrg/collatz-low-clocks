# Mazur predecessor-density port

This source overlay contains the import closure of the general-target
predecessor-density proof and its Collatz ledger wrapper. It includes
385 upstream Lean source files, 87 of which
differ from the assembled release. These include the proof ports for Lean
4.36.0 and the ordinary-map shim, which imports the host's Collatz.Basic.
Both sets of upstream license notices and the source archive digests are
under mazur-upstream-notices.

Apply this overlay from the root of the host Collatz Lean 4.36.0 project.
Append MAZUR-LAKE-LIBRARIES.toml to its lakefile.toml. The existing Collatz
library owns the wrapper. The overlay requires the host's
Collatz.Ledger.PredecessorCountBridge. It does not change Challenge.lean,
OpenSteps.lean, or the host's Mathlib dependency.

Verify with these commands.

    lake build Collatz.Ledger.MazurPredecessorDensity
    lake env lean MazurDependencyAudit.lean

The private verification job was divergence-mazur-lean436-r42. The audit checks the exact
strict-count statement and the transitive kernel axiom set.
