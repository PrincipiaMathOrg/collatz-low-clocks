import Collatz.Community.Ledger.RegistryIntegerPrices
import Collatz.Community.Ledger.RegistryTransferNumerics
import Collatz.Community.Ledger.RegistryWeightTable
namespace CollatzConjecture.RegistryPriceGroup7
open RegistryWeightTable RegistryTransferNumerics
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem part_300 : ((entries.drop 300).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_310 : ((entries.drop 310).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_320 : ((entries.drop 320).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_330 : ((entries.drop 330).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_340 : ((entries.drop 340).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
end CollatzConjecture.RegistryPriceGroup7
