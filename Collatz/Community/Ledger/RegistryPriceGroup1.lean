import Collatz.Community.Ledger.RegistryIntegerPrices
import Collatz.Community.Ledger.RegistryTransferNumerics
import Collatz.Community.Ledger.RegistryWeightTable
namespace CollatzConjecture.RegistryPriceGroup1
open RegistryWeightTable RegistryTransferNumerics
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem part_000 : ((entries.drop 0).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_010 : ((entries.drop 10).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_020 : ((entries.drop 20).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_030 : ((entries.drop 30).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_040 : ((entries.drop 40).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
end CollatzConjecture.RegistryPriceGroup1
