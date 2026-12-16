import Collatz.Community.Ledger.RegistryTiedCensusRange000
import Collatz.Community.Ledger.RegistryTiedCensusRange050
import Collatz.Community.Ledger.RegistryTiedCensusRange100
import Collatz.Community.Ledger.RegistryTiedCensusRange150
import Collatz.Community.Ledger.RegistryTiedCensusRange200
import Collatz.Community.Ledger.RegistryTiedCensusRange250

/-! Assemble the individually verified 295 decoded chunk tallies. -/
namespace CollatzConjecture.RegistryTiedCensusCertificate
open RegistryTiedCensusCore
set_option cbv.warning false
set_option maxRecDepth 100000

private theorem verifiedBlocks (block : ℕ) (small : block < 30) :
    testBlock (block*10) (min 10 (295-block*10))=true := by
  interval_cases block
  · exact checked_000
  · exact checked_010
  · exact checked_020
  · exact checked_030
  · exact checked_040
  · exact checked_050
  · exact checked_060
  · exact checked_070
  · exact checked_080
  · exact checked_090
  · exact checked_100
  · exact checked_110
  · exact checked_120
  · exact checked_130
  · exact checked_140
  · exact checked_150
  · exact checked_160
  · exact checked_170
  · exact checked_180
  · exact checked_190
  · exact checked_200
  · exact checked_210
  · exact checked_220
  · exact checked_230
  · exact checked_240
  · exact checked_250
  · exact checked_260
  · exact checked_270
  · exact checked_280
  · exact checked_290

private theorem verifiedChunks (i : ℕ) (small : i < 295) : testChunk i expected[i]! = true := by
  have b : i/10 < 30 := by omega
  have check := verifiedBlocks (i/10) b
  exact member_block check (by omega) (by omega)

private theorem expected_size : expected.size=295 := by decide +kernel

private theorem expected_indexed : (List.range 295).map (fun i => expected[i]!)=expected.toList := by
  apply List.ext_getElem
  · simp [expected_size]
  · intro i hl hr
    have iSize : i < expected.size := by simpa [expected_size] using hr
    rw [List.getElem_map,List.getElem_range,getElem!_pos _ i iSize,Array.getElem_toList]

private theorem total_expected : sumTally ((1,5260635)::expected.toList)=(10518,50802743) := by
  decide +kernel

theorem totals :
    sumTally (TriplingMersenneSupport.paperRequests.tail.map item)=(10518,50802743) :=
  (aggregate (fun i => expected[i]!) verifiedChunks).trans
    ((congrArg (fun xs => sumTally ((1,5260635)::xs)) expected_indexed).trans total_expected)

#print axioms totals
end CollatzConjecture.RegistryTiedCensusCertificate
