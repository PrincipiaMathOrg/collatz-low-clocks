import Collatz.Community.Ledger.EscapingSynchronizedMergers

/-! Exact all-depth synchronized marked mergers, including actual escaping components. -/

namespace CollatzConjecture.Routes.SynchronizedMarkedMergers

theorem synchronized_marked_merger_package :
    CollatzConjecture.SynchronizedMerger.Package :=
  CollatzConjecture.SynchronizedMerger.synchronized_escaping_component_mergers

end CollatzConjecture.Routes.SynchronizedMarkedMergers
