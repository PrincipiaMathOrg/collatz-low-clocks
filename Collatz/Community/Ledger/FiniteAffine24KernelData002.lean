import Collatz.Community.Ledger.FiniteAffineBudget
namespace CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data002
open FiniteAffineDescent
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private abbrev L := Tree.leaf
private abbrev P := Tree.point
private abbrev B := Tree.split
private theorem good0 : Good ⟨4096,2663,6561,4268,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good1 : Good ⟨4096,1639,19683,7883,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good2 : Good ⟨4096,3687,6561,5908,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good3 : Good ⟨4096,359,6561,577,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good4 : Good ⟨4096,2407,19683,11573,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good5 : Good ⟨4096,1383,19683,6652,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good6 : Good ⟨4096,3431,59049,49481,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good7 : Good ⟨4096,871,59049,12575,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good8 : Good ⟨4096,2919,19683,14033,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good9 : Good ⟨4096,1895,59049,27337,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good10 : Good ⟨4096,3943,177147,170585,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good11 : Good ⟨4096,231,2187,124,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good12 : Good ⟨4096,2279,6561,3653,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good13 : Good ⟨4096,1255,19683,6038,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good14 : Good ⟨4096,3303,6561,5293,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good15 : Good ⟨4096,743,19683,3577,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good16 : Good ⟨4096,2791,59049,40256,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good17 : Good ⟨4096,1767,19683,8498,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good18 : Good ⟨4096,3815,6561,6113,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good19 : Good ⟨4096,487,19683,2348,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good20 : Good ⟨4096,2535,6561,4063,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good21 : Good ⟨4096,1511,6561,2423,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good22 : Good ⟨4096,3559,2187,1901,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good23 : Good ⟨4096,207,6561,334,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good24 : Good ⟨4096,2255,19683,10844,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good25 : Good ⟨4096,1231,2187,658,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good26 : Good ⟨4096,3279,6561,5255,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good27 : Good ⟨4096,719,6561,1154,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good28 : Good ⟨4096,2767,19683,13304,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good29 : Good ⟨4096,1743,19683,8383,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good30 : Good ⟨4096,3791,59049,54674,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good31 : Good ⟨4096,463,2187,248,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good32 : Good ⟨4096,2511,6561,4025,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good33 : Good ⟨4096,1487,19683,7154,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good34 : Good ⟨4096,3535,6561,5665,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good35 : Good ⟨4096,47,19683,233,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good36 : Good ⟨4096,2095,6561,3358,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good37 : Good ⟨4096,1071,6561,1718,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good38 : Good ⟨4096,3119,2187,1666,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private def states : Array State := #[⟨4096,2663,6561,4268,0,4095⟩,⟨4096,1639,19683,7883,0,4095⟩,⟨4096,3687,6561,5908,0,4095⟩,⟨4096,359,6561,577,0,4095⟩,⟨4096,2407,19683,11573,0,4095⟩,⟨4096,1383,19683,6652,0,4095⟩,⟨4096,3431,59049,49481,0,4095⟩,⟨4096,871,59049,12575,0,4095⟩,⟨4096,2919,19683,14033,0,4095⟩,⟨4096,1895,59049,27337,0,4095⟩,⟨4096,3943,177147,170585,0,4095⟩,⟨4096,231,2187,124,0,4095⟩,⟨4096,2279,6561,3653,0,4095⟩,⟨4096,1255,19683,6038,0,4095⟩,⟨4096,3303,6561,5293,0,4095⟩,⟨4096,743,19683,3577,0,4095⟩,⟨4096,2791,59049,40256,0,4095⟩,⟨4096,1767,19683,8498,0,4095⟩,⟨4096,3815,6561,6113,0,4095⟩,⟨4096,487,19683,2348,0,4095⟩,⟨4096,2535,6561,4063,0,4095⟩,⟨4096,1511,6561,2423,0,4095⟩,⟨4096,3559,2187,1901,0,4095⟩,⟨4096,207,6561,334,0,4095⟩,⟨4096,2255,19683,10844,0,4095⟩,⟨4096,1231,2187,658,0,4095⟩,⟨4096,3279,6561,5255,0,4095⟩,⟨4096,719,6561,1154,0,4095⟩,⟨4096,2767,19683,13304,0,4095⟩,⟨4096,1743,19683,8383,0,4095⟩,⟨4096,3791,59049,54674,0,4095⟩,⟨4096,463,2187,248,0,4095⟩,⟨4096,2511,6561,4025,0,4095⟩,⟨4096,1487,19683,7154,0,4095⟩,⟨4096,3535,6561,5665,0,4095⟩,⟨4096,47,19683,233,0,4095⟩,⟨4096,2095,6561,3358,0,4095⟩,⟨4096,1071,6561,1718,0,4095⟩,⟨4096,3119,2187,1666,0,4095⟩]
theorem good (i : Fin 39) : Good (states[i]) := by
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
  · exact good36
  · exact good37
  · exact good38
#print axioms good
end CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data002
