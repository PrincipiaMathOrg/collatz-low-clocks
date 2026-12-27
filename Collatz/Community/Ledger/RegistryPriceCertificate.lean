import Collatz.Community.Ledger.RegistryPriceGroup1
import Collatz.Community.Ledger.RegistryPriceGroup2
import Collatz.Community.Ledger.RegistryPriceGroup3
import Collatz.Community.Ledger.RegistryPriceGroup4
import Collatz.Community.Ledger.RegistryPriceGroup5
import Collatz.Community.Ledger.RegistryPriceGroup6
import Collatz.Community.Ledger.RegistryPriceGroup7
namespace CollatzConjecture.RegistryPriceCertificate
open RegistryWeightTable RegistryTransferNumerics
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem approved {e : Entry} (mem : e ∈ entries) : checkPrice e.a e.b e.o (tailLength e.b) e.micro=true := by
  have pieces : entries=((entries.drop 0).take 10)++((entries.drop 10).take 10)++((entries.drop 20).take 10)++((entries.drop 30).take 10)++((entries.drop 40).take 10)++((entries.drop 50).take 10)++((entries.drop 60).take 10)++((entries.drop 70).take 10)++((entries.drop 80).take 10)++((entries.drop 90).take 10)++((entries.drop 100).take 10)++((entries.drop 110).take 10)++((entries.drop 120).take 10)++((entries.drop 130).take 10)++((entries.drop 140).take 10)++((entries.drop 150).take 10)++((entries.drop 160).take 10)++((entries.drop 170).take 10)++((entries.drop 180).take 10)++((entries.drop 190).take 10)++((entries.drop 200).take 10)++((entries.drop 210).take 10)++((entries.drop 220).take 10)++((entries.drop 230).take 10)++((entries.drop 240).take 10)++((entries.drop 250).take 10)++((entries.drop 260).take 10)++((entries.drop 270).take 10)++((entries.drop 280).take 10)++((entries.drop 290).take 10)++((entries.drop 300).take 10)++((entries.drop 310).take 10)++((entries.drop 320).take 10)++((entries.drop 330).take 10)++((entries.drop 340).take 10) := by decide +kernel
  have check : entries.all (fun e : Entry => RegistryHeadCache.check e.a e.b e.o (tailLength e.b) e.micro)=true := by
    rw [pieces]
    simp only [List.all_append,RegistryPriceGroup1.part_000,RegistryPriceGroup1.part_010,RegistryPriceGroup1.part_020,RegistryPriceGroup1.part_030,RegistryPriceGroup1.part_040,RegistryPriceGroup2.part_050,RegistryPriceGroup2.part_060,RegistryPriceGroup2.part_070,RegistryPriceGroup2.part_080,RegistryPriceGroup2.part_090,RegistryPriceGroup3.part_100,RegistryPriceGroup3.part_110,RegistryPriceGroup3.part_120,RegistryPriceGroup3.part_130,RegistryPriceGroup3.part_140,RegistryPriceGroup4.part_150,RegistryPriceGroup4.part_160,RegistryPriceGroup4.part_170,RegistryPriceGroup4.part_180,RegistryPriceGroup4.part_190,RegistryPriceGroup5.part_200,RegistryPriceGroup5.part_210,RegistryPriceGroup5.part_220,RegistryPriceGroup5.part_230,RegistryPriceGroup5.part_240,RegistryPriceGroup6.part_250,RegistryPriceGroup6.part_260,RegistryPriceGroup6.part_270,RegistryPriceGroup6.part_280,RegistryPriceGroup6.part_290,RegistryPriceGroup7.part_300,RegistryPriceGroup7.part_310,RegistryPriceGroup7.part_320,RegistryPriceGroup7.part_330,RegistryPriceGroup7.part_340,Bool.and_self]
  rw [RegistryHeadCache.equivalent]
  exact List.all_eq_true.mp check e mem
end CollatzConjecture.RegistryPriceCertificate
