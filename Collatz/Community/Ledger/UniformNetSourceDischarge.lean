import Collatz.Community.Ledger.UniformNetSourceTruncation
import Collatz.Community.Routes.UniformNetSourceTruncation

namespace CollatzConjecture.UniformNetSourceTruncation

theorem uniform_net_source_truncation_verified :
    Routes.UniformNetSourceTruncation.Package where
  source_tail := fun _p hp R Q hQ => source_tail hp R Q hQ
  arbitrary_cutoff := arbitrary_cutoff
  logarithmic_cutoff := logarithmic_cutoff

#print axioms uniform_net_source_truncation_verified
end CollatzConjecture.UniformNetSourceTruncation
