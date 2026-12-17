import Collatz.Community.Ledger.FiniteAffineBudget
namespace CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data001
open FiniteAffineDescent
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private abbrev L := Tree.leaf
private abbrev P := Tree.point
private abbrev B := Tree.split
private theorem good0 : Good ⟨4096,2651,6561,4249,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good1 : Good ⟨4096,1627,6561,2609,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good2 : Good ⟨4096,3675,2187,1963,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good3 : Good ⟨4096,859,6561,1379,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good4 : Good ⟨4096,2907,2187,1553,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good5 : Good ⟨4096,1883,6561,3019,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good6 : Good ⟨4096,3931,19683,18899,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good7 : Good ⟨4096,251,59049,3644,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good8 : Good ⟨4096,2299,19683,11056,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good9 : Good ⟨4096,1275,6561,2045,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good10 : Good ⟨4096,3323,19683,15977,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good11 : Good ⟨4096,763,6561,1225,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good12 : Good ⟨4096,2811,19683,13517,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good13 : Good ⟨4096,1787,2187,955,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good14 : Good ⟨4096,3835,6561,6146,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good15 : Good ⟨4096,1019,2187,545,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good16 : Good ⟨4096,3067,6561,4916,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good17 : Good ⟨4096,2043,19683,9827,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good18 : Good ⟨4096,4091,6561,6556,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good19 : Good ⟨4096,71,19683,350,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good20 : Good ⟨4096,2119,6561,3397,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good21 : Good ⟨4096,1095,6561,1757,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good22 : Good ⟨4096,3143,2187,1679,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good23 : Good ⟨4096,327,19683,1579,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good24 : Good ⟨4096,2375,59049,34262,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good25 : Good ⟨4096,1351,19683,6500,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good26 : Good ⟨4096,3399,6561,5447,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good27 : Good ⟨4096,839,19683,4040,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good28 : Good ⟨4096,2887,6561,4627,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good29 : Good ⟨4096,1863,6561,2987,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good30 : Good ⟨4096,3911,2187,2089,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good31 : Good ⟨4096,167,59049,2429,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good32 : Good ⟨4096,2215,19683,10651,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good33 : Good ⟨4096,1191,6561,1910,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good34 : Good ⟨4096,3239,19683,15572,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good35 : Good ⟨4096,679,6561,1090,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good36 : Good ⟨4096,2727,19683,13112,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good37 : Good ⟨4096,1703,2187,910,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good38 : Good ⟨4096,3751,6561,6011,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good39 : Good ⟨4096,935,2187,500,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good40 : Good ⟨4096,2983,6561,4781,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good41 : Good ⟨4096,1959,19683,9422,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good42 : Good ⟨4096,4007,6561,6421,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good43 : Good ⟨4096,103,6561,167,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good44 : Good ⟨4096,2151,19683,10343,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good45 : Good ⟨4096,1127,19683,5422,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good46 : Good ⟨4096,3175,59049,45791,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good47 : Good ⟨4096,615,2187,329,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private def states : Array State := #[⟨4096,2651,6561,4249,0,4095⟩,⟨4096,1627,6561,2609,0,4095⟩,⟨4096,3675,2187,1963,0,4095⟩,⟨4096,859,6561,1379,0,4095⟩,⟨4096,2907,2187,1553,0,4095⟩,⟨4096,1883,6561,3019,0,4095⟩,⟨4096,3931,19683,18899,0,4095⟩,⟨4096,251,59049,3644,0,4095⟩,⟨4096,2299,19683,11056,0,4095⟩,⟨4096,1275,6561,2045,0,4095⟩,⟨4096,3323,19683,15977,0,4095⟩,⟨4096,763,6561,1225,0,4095⟩,⟨4096,2811,19683,13517,0,4095⟩,⟨4096,1787,2187,955,0,4095⟩,⟨4096,3835,6561,6146,0,4095⟩,⟨4096,1019,2187,545,0,4095⟩,⟨4096,3067,6561,4916,0,4095⟩,⟨4096,2043,19683,9827,0,4095⟩,⟨4096,4091,6561,6556,0,4095⟩,⟨4096,71,19683,350,0,4095⟩,⟨4096,2119,6561,3397,0,4095⟩,⟨4096,1095,6561,1757,0,4095⟩,⟨4096,3143,2187,1679,0,4095⟩,⟨4096,327,19683,1579,0,4095⟩,⟨4096,2375,59049,34262,0,4095⟩,⟨4096,1351,19683,6500,0,4095⟩,⟨4096,3399,6561,5447,0,4095⟩,⟨4096,839,19683,4040,0,4095⟩,⟨4096,2887,6561,4627,0,4095⟩,⟨4096,1863,6561,2987,0,4095⟩,⟨4096,3911,2187,2089,0,4095⟩,⟨4096,167,59049,2429,0,4095⟩,⟨4096,2215,19683,10651,0,4095⟩,⟨4096,1191,6561,1910,0,4095⟩,⟨4096,3239,19683,15572,0,4095⟩,⟨4096,679,6561,1090,0,4095⟩,⟨4096,2727,19683,13112,0,4095⟩,⟨4096,1703,2187,910,0,4095⟩,⟨4096,3751,6561,6011,0,4095⟩,⟨4096,935,2187,500,0,4095⟩,⟨4096,2983,6561,4781,0,4095⟩,⟨4096,1959,19683,9422,0,4095⟩,⟨4096,4007,6561,6421,0,4095⟩,⟨4096,103,6561,167,0,4095⟩,⟨4096,2151,19683,10343,0,4095⟩,⟨4096,1127,19683,5422,0,4095⟩,⟨4096,3175,59049,45791,0,4095⟩,⟨4096,615,2187,329,0,4095⟩]
theorem good (i : Fin 48) : Good (states[i]) := by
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
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
#print axioms good
end CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data001
