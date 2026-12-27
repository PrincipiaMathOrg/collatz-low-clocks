import Collatz.Community.Ledger.FiniteAffineBudget
namespace CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data007
open FiniteAffineDescent
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private abbrev L := Tree.leaf
private abbrev P := Tree.point
private abbrev B := Tree.split
private theorem good0 : Good ⟨4096,2559,177147,110717,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good1 : Good ⟨4096,1535,19683,7381,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good2 : Good ⟨4096,3583,59049,51668,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good3 : Good ⟨4096,1023,59049,14762,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good4 : Good ⟨4096,3071,177147,132860,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good5 : Good ⟨4096,2047,177147,88573,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good6 : Good ⟨4096,4095,531441,531440,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private def states : Array State := #[⟨4096,2559,177147,110717,0,4095⟩,⟨4096,1535,19683,7381,0,4095⟩,⟨4096,3583,59049,51668,0,4095⟩,⟨4096,1023,59049,14762,0,4095⟩,⟨4096,3071,177147,132860,0,4095⟩,⟨4096,2047,177147,88573,0,4095⟩,⟨4096,4095,531441,531440,0,4095⟩]
theorem good (i : Fin 7) : Good (states[i]) := by
  fin_cases i
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
#print axioms good
end CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data007
