import Collatz.Community.Ledger.FiniteAffineBudget
namespace CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data003
open FiniteAffineDescent
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private abbrev L := Tree.leaf
private abbrev P := Tree.point
private abbrev B := Tree.split
private theorem good0 : Good ⟨4096,559,19683,2693,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good1 : Good ⟨4096,2607,6561,4178,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good2 : Good ⟨4096,1583,59049,22841,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good3 : Good ⟨4096,3631,19683,17455,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good4 : Good ⟨4096,303,6561,488,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good5 : Good ⟨4096,2351,2187,1256,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good6 : Good ⟨4096,1327,6561,2128,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good7 : Good ⟨4096,3375,19683,16226,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good8 : Good ⟨4096,111,59049,1619,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good9 : Good ⟨4096,2159,19683,10381,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good10 : Good ⟨4096,1135,6561,1820,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good11 : Good ⟨4096,3183,19683,15302,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good12 : Good ⟨4096,623,6561,1000,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good13 : Good ⟨4096,2671,19683,12842,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good14 : Good ⟨4096,1647,2187,880,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good15 : Good ⟨4096,3695,6561,5921,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good16 : Good ⟨4096,879,2187,470,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good17 : Good ⟨4096,2927,6561,4691,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good18 : Good ⟨4096,1903,19683,9152,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good19 : Good ⟨4096,3951,6561,6331,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good20 : Good ⟨4096,239,19683,1154,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good21 : Good ⟨4096,2287,59049,32987,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good22 : Good ⟨4096,1263,177147,54674,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good23 : Good ⟨4096,3311,59049,47749,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good24 : Good ⟨4096,751,59049,10844,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good25 : Good ⟨4096,2799,19683,13456,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good26 : Good ⟨4096,1775,6561,2845,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good27 : Good ⟨4096,3823,19683,18377,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good28 : Good ⟨4096,495,59049,7154,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good29 : Good ⟨4096,2543,19683,12226,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good30 : Good ⟨4096,1519,6561,2435,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good31 : Good ⟨4096,3567,19683,17147,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private theorem good32 : Good ⟨4096,1007,6561,1615,0,4095⟩ :=
  Budget.verify_sound 12 600 _ (by decide +kernel)
private def states : Array State := #[⟨4096,559,19683,2693,0,4095⟩,⟨4096,2607,6561,4178,0,4095⟩,⟨4096,1583,59049,22841,0,4095⟩,⟨4096,3631,19683,17455,0,4095⟩,⟨4096,303,6561,488,0,4095⟩,⟨4096,2351,2187,1256,0,4095⟩,⟨4096,1327,6561,2128,0,4095⟩,⟨4096,3375,19683,16226,0,4095⟩,⟨4096,111,59049,1619,0,4095⟩,⟨4096,2159,19683,10381,0,4095⟩,⟨4096,1135,6561,1820,0,4095⟩,⟨4096,3183,19683,15302,0,4095⟩,⟨4096,623,6561,1000,0,4095⟩,⟨4096,2671,19683,12842,0,4095⟩,⟨4096,1647,2187,880,0,4095⟩,⟨4096,3695,6561,5921,0,4095⟩,⟨4096,879,2187,470,0,4095⟩,⟨4096,2927,6561,4691,0,4095⟩,⟨4096,1903,19683,9152,0,4095⟩,⟨4096,3951,6561,6331,0,4095⟩,⟨4096,239,19683,1154,0,4095⟩,⟨4096,2287,59049,32987,0,4095⟩,⟨4096,1263,177147,54674,0,4095⟩,⟨4096,3311,59049,47749,0,4095⟩,⟨4096,751,59049,10844,0,4095⟩,⟨4096,2799,19683,13456,0,4095⟩,⟨4096,1775,6561,2845,0,4095⟩,⟨4096,3823,19683,18377,0,4095⟩,⟨4096,495,59049,7154,0,4095⟩,⟨4096,2543,19683,12226,0,4095⟩,⟨4096,1519,6561,2435,0,4095⟩,⟨4096,3567,19683,17147,0,4095⟩,⟨4096,1007,6561,1615,0,4095⟩]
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
end CollatzConjecture.FiniteAffineDescent.Interval24Kernel.Data003
