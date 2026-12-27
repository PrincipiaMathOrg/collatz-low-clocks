import Collatz.Community.Ledger.FiniteAffineBudget
namespace CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data004
open FiniteAffineDescent
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private abbrev L := Tree.leaf
private abbrev P := Tree.point
private abbrev B := Tree.split
private theorem good0 : Good ⟨4096,3055,19683,14687,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good1 : Good ⟨4096,2031,2187,1085,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good2 : Good ⟨4096,4079,6561,6536,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good3 : Good ⟨4096,31,19683,155,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good4 : Good ⟨4096,2079,6561,3332,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good5 : Good ⟨4096,1055,59049,15227,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good6 : Good ⟨4096,3103,19683,14917,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good7 : Good ⟨4096,543,6561,872,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good8 : Good ⟨4096,2591,2187,1384,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good9 : Good ⟨4096,1567,6561,2512,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good10 : Good ⟨4096,3615,19683,17378,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good11 : Good ⟨4096,799,6561,1282,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good12 : Good ⟨4096,2847,19683,13688,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good13 : Good ⟨4096,1823,2187,974,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good14 : Good ⟨4096,3871,6561,6203,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good15 : Good ⟨4096,159,59049,2308,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good16 : Good ⟨4096,2207,177147,95498,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good17 : Good ⟨4096,1183,19683,5690,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good18 : Good ⟨4096,3231,59049,46595,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good19 : Good ⟨4096,671,19683,3230,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good20 : Good ⟨4096,2719,6561,4357,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good21 : Good ⟨4096,1695,59049,24452,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good22 : Good ⟨4096,3743,19683,17992,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good23 : Good ⟨4096,415,19683,2000,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good24 : Good ⟨4096,2463,6561,3947,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good25 : Good ⟨4096,1439,59049,20762,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good26 : Good ⟨4096,3487,19683,16762,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good27 : Good ⟨4096,927,6561,1487,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good28 : Good ⟨4096,2975,2187,1589,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good29 : Good ⟨4096,1951,6561,3127,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good30 : Good ⟨4096,3999,19683,19223,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good31 : Good ⟨4096,223,19683,1079,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good32 : Good ⟨4096,2271,6561,3640,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good33 : Good ⟨4096,1247,6561,2000,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good34 : Good ⟨4096,3295,2187,1760,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good35 : Good ⟨4096,479,19683,2308,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private def states : Array State := #[⟨4096,3055,19683,14687,0,4095⟩,⟨4096,2031,2187,1085,0,4095⟩,⟨4096,4079,6561,6536,0,4095⟩,⟨4096,31,19683,155,0,4095⟩,⟨4096,2079,6561,3332,0,4095⟩,⟨4096,1055,59049,15227,0,4095⟩,⟨4096,3103,19683,14917,0,4095⟩,⟨4096,543,6561,872,0,4095⟩,⟨4096,2591,2187,1384,0,4095⟩,⟨4096,1567,6561,2512,0,4095⟩,⟨4096,3615,19683,17378,0,4095⟩,⟨4096,799,6561,1282,0,4095⟩,⟨4096,2847,19683,13688,0,4095⟩,⟨4096,1823,2187,974,0,4095⟩,⟨4096,3871,6561,6203,0,4095⟩,⟨4096,159,59049,2308,0,4095⟩,⟨4096,2207,177147,95498,0,4095⟩,⟨4096,1183,19683,5690,0,4095⟩,⟨4096,3231,59049,46595,0,4095⟩,⟨4096,671,19683,3230,0,4095⟩,⟨4096,2719,6561,4357,0,4095⟩,⟨4096,1695,59049,24452,0,4095⟩,⟨4096,3743,19683,17992,0,4095⟩,⟨4096,415,19683,2000,0,4095⟩,⟨4096,2463,6561,3947,0,4095⟩,⟨4096,1439,59049,20762,0,4095⟩,⟨4096,3487,19683,16762,0,4095⟩,⟨4096,927,6561,1487,0,4095⟩,⟨4096,2975,2187,1589,0,4095⟩,⟨4096,1951,6561,3127,0,4095⟩,⟨4096,3999,19683,19223,0,4095⟩,⟨4096,223,19683,1079,0,4095⟩,⟨4096,2271,6561,3640,0,4095⟩,⟨4096,1247,6561,2000,0,4095⟩,⟨4096,3295,2187,1760,0,4095⟩,⟨4096,479,19683,2308,0,4095⟩]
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
end CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data004
