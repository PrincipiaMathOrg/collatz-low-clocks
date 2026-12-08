import Collatz.Community.Ledger.CriticalExitLadderProof

namespace CollatzConjecture.Routes.CriticalExitLadders

/-- The complete exceptional-cutoff and common-phase package is proved by
the independent ledger theorem, with no remaining route placeholder. -/
theorem critical_exit_ladder_package :
    CollatzConjecture.CriticalExitLadder.Package :=
  CollatzConjecture.CriticalExitLadder.critical_exit_ladder_package

end CollatzConjecture.Routes.CriticalExitLadders
