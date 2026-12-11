import Collatz.Community.Ledger.RegistryIntegerPrices
import Collatz.Community.Ledger.RegistryTransferNumerics
import Collatz.Community.Ledger.RegistryWeightTable
namespace CollatzConjecture.RegistryPriceGroup2
open RegistryWeightTable RegistryTransferNumerics
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem part_050 : ((entries.drop 50).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_060 : ((entries.drop 60).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_070 : ((entries.drop 70).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_080 : ((entries.drop 80).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_090 : ((entries.drop 90).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
end CollatzConjecture.RegistryPriceGroup2
