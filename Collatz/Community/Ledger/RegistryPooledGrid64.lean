import Collatz.Community.Ledger.RegistryPooledGrid64Range000
import Collatz.Community.Ledger.RegistryPooledGrid64Range005
import Collatz.Community.Ledger.RegistryPooledGrid64Range010
import Collatz.Community.Ledger.RegistryPooledGrid64Range014
import Collatz.Community.Ledger.RegistryPooledGrid64Range018
import Collatz.Community.Ledger.RegistryPooledGrid64Range023
import Collatz.Community.Ledger.RegistryPooledGrid64Range028
import Collatz.Community.Ledger.RegistryPooledGrid64Range032
import Collatz.Community.Ledger.RegistryPooledGrid64Range036
import Collatz.Community.Ledger.RegistryPooledGrid64Range041
import Collatz.Community.Ledger.RegistryPooledGrid64Range047
import Collatz.Community.Ledger.RegistryPooledGrid64Range053
import Collatz.Community.Ledger.RegistryPooledGrid64Range060
import Collatz.Community.Ledger.RegistryPooledGrid64Range071

namespace CollatzConjecture.RegistryPooledGrid64
open RegistryPooledGrid RegistryPooledProxyData RegistryPooledBoxBridge

theorem tested (i : ℕ) (h : i < 81) : test i=true := by
  by_cases h000 : i < 5
  · exact range_000 i (by omega) h000
  by_cases h005 : i < 10
  · exact range_005 i (by omega) h005
  by_cases h010 : i < 14
  · exact range_010 i (by omega) h010
  by_cases h014 : i < 18
  · exact range_014 i (by omega) h014
  by_cases h018 : i < 23
  · exact range_018 i (by omega) h018
  by_cases h023 : i < 28
  · exact range_023 i (by omega) h023
  by_cases h028 : i < 32
  · exact range_028 i (by omega) h028
  by_cases h032 : i < 36
  · exact range_032 i (by omega) h032
  by_cases h036 : i < 41
  · exact range_036 i (by omega) h036
  by_cases h041 : i < 47
  · exact range_041 i (by omega) h041
  by_cases h047 : i < 53
  · exact range_047 i (by omega) h047
  by_cases h053 : i < 60
  · exact range_053 i (by omega) h053
  by_cases h060 : i < 71
  · exact range_060 i (by omega) h060
  exact range_071 i (by omega) h

def boxes : Boxes false 64 6 := boxes_from (last:=last64) (by decide) upper64_ok lower64_ok tested
#print axioms boxes

end CollatzConjecture.RegistryPooledGrid64
