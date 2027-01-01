import Collatz.Community.Ledger.RegistryIntegerPrices
import Collatz.Community.Ledger.RegistryTransferNumerics
import Collatz.Community.Ledger.RegistryWeightTable
namespace CollatzConjecture.RegistryPriceGroup4
open RegistryWeightTable RegistryTransferNumerics
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem part_150 : ((entries.drop 150).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_160 : ((entries.drop 160).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_170 : ((entries.drop 170).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_180 : ((entries.drop 180).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_190 : ((entries.drop 190).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
end CollatzConjecture.RegistryPriceGroup4
