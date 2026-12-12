import Collatz.Community.Ledger.RegistryIntegerPrices
import Collatz.Community.Ledger.RegistryTransferNumerics
import Collatz.Community.Ledger.RegistryWeightTable
namespace CollatzConjecture.RegistryPriceGroup6
open RegistryWeightTable RegistryTransferNumerics
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem part_250 : ((entries.drop 250).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_260 : ((entries.drop 260).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_270 : ((entries.drop 270).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_280 : ((entries.drop 280).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
theorem part_290 : ((entries.drop 290).take 10).all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by decide +kernel
end CollatzConjecture.RegistryPriceGroup6
