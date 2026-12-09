import Collatz.Community.Routes.SynchronizedMarkedMergers
import Collatz.Community.Ledger.EscapingSynchronizedMergers

/-! Exact native-goal comparison; the proof uses only the independent ledger theorem. -/

namespace CollatzConjecture.SynchronizedMerger

theorem package_verified : Package :=
  synchronized_escaping_component_mergers

end CollatzConjecture.SynchronizedMerger
