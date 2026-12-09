import Collatz.Community.Routes.CriticalExitLadders
import Collatz.Community.Ledger.CriticalExitLadderProof

namespace CollatzConjecture.CriticalExitLadderDischarge

/-- Exact registered target, supplied solely by the independent ledger proof.
The route is imported for target comparison; its open proof is not used. -/
theorem package_verified : CollatzConjecture.CriticalExitLadder.Package :=
  CollatzConjecture.CriticalExitLadder.critical_exit_ladder_package

end CollatzConjecture.CriticalExitLadderDischarge
