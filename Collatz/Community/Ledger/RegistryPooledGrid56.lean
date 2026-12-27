import Collatz.Community.Ledger.RegistryPooledGrid56Range000
import Collatz.Community.Ledger.RegistryPooledGrid56Range005
import Collatz.Community.Ledger.RegistryPooledGrid56Range010
import Collatz.Community.Ledger.RegistryPooledGrid56Range014
import Collatz.Community.Ledger.RegistryPooledGrid56Range018
import Collatz.Community.Ledger.RegistryPooledGrid56Range024
import Collatz.Community.Ledger.RegistryPooledGrid56Range030
import Collatz.Community.Ledger.RegistryPooledGrid56Range036
import Collatz.Community.Ledger.RegistryPooledGrid56Range044
import Collatz.Community.Ledger.RegistryPooledGrid56Range052
import Collatz.Community.Ledger.RegistryPooledGrid56Range062
import Collatz.Community.Ledger.RegistryPooledGrid56Range073

namespace CollatzConjecture.RegistryPooledGrid56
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
  by_cases h018 : i < 24
  · exact range_018 i (by omega) h018
  by_cases h024 : i < 30
  · exact range_024 i (by omega) h024
  by_cases h030 : i < 36
  · exact range_030 i (by omega) h030
  by_cases h036 : i < 44
  · exact range_036 i (by omega) h036
  by_cases h044 : i < 52
  · exact range_044 i (by omega) h044
  by_cases h052 : i < 62
  · exact range_052 i (by omega) h052
  by_cases h062 : i < 73
  · exact range_062 i (by omega) h062
  exact range_073 i (by omega) h

def boxes : Boxes true 56 3 := boxes_from (last:=last56) (by decide) upper56_ok lower56_ok tested
#print axioms boxes

end CollatzConjecture.RegistryPooledGrid56
