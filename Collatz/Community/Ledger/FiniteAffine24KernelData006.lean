import Collatz.Community.Ledger.FiniteAffineBudget
namespace CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data006
open FiniteAffineDescent
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private abbrev L := Tree.leaf
private abbrev P := Tree.point
private abbrev B := Tree.split
private theorem good0 : Good ⟨4096,2175,19683,10457,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good1 : Good ⟨4096,1151,19683,5536,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good2 : Good ⟨4096,3199,59049,46133,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good3 : Good ⟨4096,639,59049,9227,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good4 : Good ⟨4096,2687,19683,12917,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good5 : Good ⟨4096,1663,59049,23989,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good6 : Good ⟨4096,3711,177147,160541,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good7 : Good ⟨4096,383,2187,205,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good8 : Good ⟨4096,2431,6561,3896,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good9 : Good ⟨4096,1407,19683,6767,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good10 : Good ⟨4096,3455,6561,5536,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good11 : Good ⟨4096,895,19683,4306,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good12 : Good ⟨4096,2943,59049,42443,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good13 : Good ⟨4096,1919,19683,9227,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good14 : Good ⟨4096,3967,6561,6356,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good15 : Good ⟨4096,255,6561,410,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good16 : Good ⟨4096,2303,19683,11072,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good17 : Good ⟨4096,1279,19683,6151,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good18 : Good ⟨4096,3327,59049,47978,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good19 : Good ⟨4096,767,59049,11072,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good20 : Good ⟨4096,2815,19683,13532,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good21 : Good ⟨4096,1791,59049,25834,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good22 : Good ⟨4096,3839,177147,166076,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good23 : Good ⟨4096,511,59049,7381,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private def states : Array State := #[⟨4096,2175,19683,10457,0,4095⟩,⟨4096,1151,19683,5536,0,4095⟩,⟨4096,3199,59049,46133,0,4095⟩,⟨4096,639,59049,9227,0,4095⟩,⟨4096,2687,19683,12917,0,4095⟩,⟨4096,1663,59049,23989,0,4095⟩,⟨4096,3711,177147,160541,0,4095⟩,⟨4096,383,2187,205,0,4095⟩,⟨4096,2431,6561,3896,0,4095⟩,⟨4096,1407,19683,6767,0,4095⟩,⟨4096,3455,6561,5536,0,4095⟩,⟨4096,895,19683,4306,0,4095⟩,⟨4096,2943,59049,42443,0,4095⟩,⟨4096,1919,19683,9227,0,4095⟩,⟨4096,3967,6561,6356,0,4095⟩,⟨4096,255,6561,410,0,4095⟩,⟨4096,2303,19683,11072,0,4095⟩,⟨4096,1279,19683,6151,0,4095⟩,⟨4096,3327,59049,47978,0,4095⟩,⟨4096,767,59049,11072,0,4095⟩,⟨4096,2815,19683,13532,0,4095⟩,⟨4096,1791,59049,25834,0,4095⟩,⟨4096,3839,177147,166076,0,4095⟩,⟨4096,511,59049,7381,0,4095⟩]
theorem good (i : Fin 24) : Good (states[i]) := by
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
#print axioms good
end CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data006
