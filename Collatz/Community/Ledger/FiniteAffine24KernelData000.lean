import Collatz.Community.Ledger.FiniteAffineBudget
namespace CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data000
open FiniteAffineDescent
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private abbrev L := Tree.leaf
private abbrev P := Tree.point
private abbrev B := Tree.split
private theorem good0 : Good ⟨4096,27,19683,137,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good1 : Good ⟨4096,2075,6561,3326,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good2 : Good ⟨4096,1051,59049,15173,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good3 : Good ⟨4096,3099,19683,14899,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good4 : Good ⟨4096,539,6561,866,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good5 : Good ⟨4096,2587,2187,1382,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good6 : Good ⟨4096,1563,6561,2506,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good7 : Good ⟨4096,3611,19683,17360,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good8 : Good ⟨4096,283,19683,1367,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good9 : Good ⟨4096,2331,6561,3736,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good10 : Good ⟨4096,1307,59049,18863,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good11 : Good ⟨4096,3355,19683,16129,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good12 : Good ⟨4096,795,19683,3827,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good13 : Good ⟨4096,2843,59049,41006,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good14 : Good ⟨4096,1819,177147,78731,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good15 : Good ⟨4096,3867,59049,55768,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good16 : Good ⟨4096,155,6561,251,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good17 : Good ⟨4096,2203,2187,1177,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good18 : Good ⟨4096,1179,6561,1891,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good19 : Good ⟨4096,3227,19683,15515,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good20 : Good ⟨4096,667,59049,9638,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good21 : Good ⟨4096,2715,19683,13054,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good22 : Good ⟨4096,1691,6561,2711,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good23 : Good ⟨4096,3739,19683,17975,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good24 : Good ⟨4096,411,6561,661,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good25 : Good ⟨4096,2459,19683,11825,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good26 : Good ⟨4096,1435,2187,767,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good27 : Good ⟨4096,3483,6561,5582,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good28 : Good ⟨4096,91,19683,445,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good29 : Good ⟨4096,2139,59049,30860,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good30 : Good ⟨4096,1115,19683,5366,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good31 : Good ⟨4096,3163,6561,5069,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good32 : Good ⟨4096,603,19683,2906,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private def states : Array State := #[⟨4096,27,19683,137,0,4095⟩,⟨4096,2075,6561,3326,0,4095⟩,⟨4096,1051,59049,15173,0,4095⟩,⟨4096,3099,19683,14899,0,4095⟩,⟨4096,539,6561,866,0,4095⟩,⟨4096,2587,2187,1382,0,4095⟩,⟨4096,1563,6561,2506,0,4095⟩,⟨4096,3611,19683,17360,0,4095⟩,⟨4096,283,19683,1367,0,4095⟩,⟨4096,2331,6561,3736,0,4095⟩,⟨4096,1307,59049,18863,0,4095⟩,⟨4096,3355,19683,16129,0,4095⟩,⟨4096,795,19683,3827,0,4095⟩,⟨4096,2843,59049,41006,0,4095⟩,⟨4096,1819,177147,78731,0,4095⟩,⟨4096,3867,59049,55768,0,4095⟩,⟨4096,155,6561,251,0,4095⟩,⟨4096,2203,2187,1177,0,4095⟩,⟨4096,1179,6561,1891,0,4095⟩,⟨4096,3227,19683,15515,0,4095⟩,⟨4096,667,59049,9638,0,4095⟩,⟨4096,2715,19683,13054,0,4095⟩,⟨4096,1691,6561,2711,0,4095⟩,⟨4096,3739,19683,17975,0,4095⟩,⟨4096,411,6561,661,0,4095⟩,⟨4096,2459,19683,11825,0,4095⟩,⟨4096,1435,2187,767,0,4095⟩,⟨4096,3483,6561,5582,0,4095⟩,⟨4096,91,19683,445,0,4095⟩,⟨4096,2139,59049,30860,0,4095⟩,⟨4096,1115,19683,5366,0,4095⟩,⟨4096,3163,6561,5069,0,4095⟩,⟨4096,603,19683,2906,0,4095⟩]
theorem good (i : Fin 33) : Good (states[i]) := by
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
#print axioms good
end CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data000
