import Collatz.Community.Ledger.RegistryUntiedSignatureRange000
import Collatz.Community.Ledger.RegistryUntiedSignatureRange050
import Collatz.Community.Ledger.RegistryUntiedSignatureRange100
import Collatz.Community.Ledger.RegistryUntiedSignatureRange150
import Collatz.Community.Ledger.RegistryUntiedSignatureRange200
import Collatz.Community.Ledger.RegistryUntiedSignatureRange250

namespace CollatzConjecture.RegistryUntiedSignatureCertificate
open RegistryUntiedSignatureKernel TriplingMersenneSupport RegistryRunAggregation

theorem replay (i : ℕ) (h : i < 295) : test i=true := by
  by_cases h0 : i < 50
  · exact range_000 i (by omega) h0
  by_cases h50 : i < 100
  · exact range_050 i (by omega) h50
  by_cases h100 : i < 150
  · exact range_100 i (by omega) h100
  by_cases h150 : i < 200
  · exact range_150 i (by omega) h150
  by_cases h200 : i < 250
  · exact range_200 i (by omega) h200
  exact range_250 i (by omega) h

theorem histogram : (paperRequests.tail.filterMap RegistryUntiedSignature.keep).Perm
    (RegistryUntiedSignature.refRuns.flatMap emit) := RegistryUntiedSignatureKernel.registry_perm replay
#print axioms histogram
end CollatzConjecture.RegistryUntiedSignatureCertificate
