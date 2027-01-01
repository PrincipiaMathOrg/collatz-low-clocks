import Collatz.Community.Ledger.FiniteAffineBudget
namespace CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data005
open FiniteAffineDescent
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private abbrev L := Tree.leaf
private abbrev P := Tree.point
private abbrev B := Tree.split
private theorem good0 : Good ⟨4096,2527,59049,36449,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good1 : Good ⟨4096,1503,19683,7229,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good2 : Good ⟨4096,3551,6561,5690,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good3 : Good ⟨4096,991,19683,4769,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good4 : Good ⟨4096,3039,6561,4870,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good5 : Good ⟨4096,2015,6561,3230,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good6 : Good ⟨4096,4063,2187,2170,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good7 : Good ⟨4096,63,6561,103,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good8 : Good ⟨4096,2111,19683,10151,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good9 : Good ⟨4096,1087,2187,581,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good10 : Good ⟨4096,3135,6561,5024,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good11 : Good ⟨4096,319,59049,4616,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good12 : Good ⟨4096,2367,19683,11380,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good13 : Good ⟨4096,1343,6561,2153,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good14 : Good ⟨4096,3391,19683,16301,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good15 : Good ⟨4096,831,6561,1333,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good16 : Good ⟨4096,2879,19683,13841,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good17 : Good ⟨4096,1855,2187,991,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good18 : Good ⟨4096,3903,6561,6254,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good19 : Good ⟨4096,191,6561,308,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good20 : Good ⟨4096,2239,2187,1196,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good21 : Good ⟨4096,1215,6561,1948,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good22 : Good ⟨4096,3263,19683,15686,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good23 : Good ⟨4096,703,59049,10151,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good24 : Good ⟨4096,2751,19683,13225,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good25 : Good ⟨4096,1727,6561,2768,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good26 : Good ⟨4096,3775,19683,18146,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good27 : Good ⟨4096,447,19683,2153,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good28 : Good ⟨4096,2495,59049,35984,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good29 : Good ⟨4096,1471,177147,63665,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good30 : Good ⟨4096,3519,59049,50746,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good31 : Good ⟨4096,959,59049,13841,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good32 : Good ⟨4096,3007,19683,14455,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good33 : Good ⟨4096,1983,6561,3178,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good34 : Good ⟨4096,4031,19683,19376,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good35 : Good ⟨4096,127,6561,205,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private def states : Array State := #[⟨4096,2527,59049,36449,0,4095⟩,⟨4096,1503,19683,7229,0,4095⟩,⟨4096,3551,6561,5690,0,4095⟩,⟨4096,991,19683,4769,0,4095⟩,⟨4096,3039,6561,4870,0,4095⟩,⟨4096,2015,6561,3230,0,4095⟩,⟨4096,4063,2187,2170,0,4095⟩,⟨4096,63,6561,103,0,4095⟩,⟨4096,2111,19683,10151,0,4095⟩,⟨4096,1087,2187,581,0,4095⟩,⟨4096,3135,6561,5024,0,4095⟩,⟨4096,319,59049,4616,0,4095⟩,⟨4096,2367,19683,11380,0,4095⟩,⟨4096,1343,6561,2153,0,4095⟩,⟨4096,3391,19683,16301,0,4095⟩,⟨4096,831,6561,1333,0,4095⟩,⟨4096,2879,19683,13841,0,4095⟩,⟨4096,1855,2187,991,0,4095⟩,⟨4096,3903,6561,6254,0,4095⟩,⟨4096,191,6561,308,0,4095⟩,⟨4096,2239,2187,1196,0,4095⟩,⟨4096,1215,6561,1948,0,4095⟩,⟨4096,3263,19683,15686,0,4095⟩,⟨4096,703,59049,10151,0,4095⟩,⟨4096,2751,19683,13225,0,4095⟩,⟨4096,1727,6561,2768,0,4095⟩,⟨4096,3775,19683,18146,0,4095⟩,⟨4096,447,19683,2153,0,4095⟩,⟨4096,2495,59049,35984,0,4095⟩,⟨4096,1471,177147,63665,0,4095⟩,⟨4096,3519,59049,50746,0,4095⟩,⟨4096,959,59049,13841,0,4095⟩,⟨4096,3007,19683,14455,0,4095⟩,⟨4096,1983,6561,3178,0,4095⟩,⟨4096,4031,19683,19376,0,4095⟩,⟨4096,127,6561,205,0,4095⟩]
theorem good (i : Fin 36) : Good (states[i]) := by
  fin_cases i
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
#print axioms good
end CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data005
