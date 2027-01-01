import Collatz.Community.Ledger.OneFamilyTowerSupportCore

namespace CollatzConjecture.OneFamilyTowerSupport.Table00
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem checked_0 : deepCheck 0=true := by decide +kernel
private theorem checked_1 : deepCheck 1=true := by decide +kernel
private theorem checked_2 : deepCheck 2=true := by decide +kernel
private theorem checked_3 : deepCheck 3=true := by decide +kernel
private theorem checked_4 : deepCheck 4=true := by decide +kernel
private theorem checked_5 : deepCheck 5=true := by decide +kernel
private theorem checked_6 : deepCheck 6=true := by decide +kernel
private theorem checked_7 : deepCheck 7=true := by decide +kernel
private theorem checked_8 : deepCheck 8=true := by decide +kernel
private theorem checked_9 : deepCheck 9=true := by decide +kernel
private theorem checked_10 : deepCheck 10=true := by decide +kernel
private theorem checked_11 : deepCheck 11=true := by decide +kernel
private theorem checked_12 : deepCheck 12=true := by decide +kernel
private theorem checked_13 : deepCheck 13=true := by decide +kernel
private theorem checked_14 : deepCheck 14=true := by decide +kernel
private theorem checked_15 : deepCheck 15=true := by decide +kernel
private theorem checked_16 : deepCheck 16=true := by decide +kernel
private theorem checked_17 : deepCheck 17=true := by decide +kernel
private theorem checked_18 : deepCheck 18=true := by decide +kernel
private theorem checked_19 : deepCheck 19=true := by decide +kernel
private theorem checked_20 : deepCheck 20=true := by decide +kernel
private theorem checked_21 : deepCheck 21=true := by decide +kernel
private theorem checked_22 : deepCheck 22=true := by decide +kernel
private theorem checked_23 : deepCheck 23=true := by decide +kernel

/-- The original Huffman chunks numbered 0 through 23 satisfy the affine test. -/
theorem checked (i : Fin 24) : deepCheck (0+i.val)=true := by
  fin_cases i
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23

end CollatzConjecture.OneFamilyTowerSupport.Table00
