import Collatz.Community.Ledger.OneFamilyTowerSupportCore

namespace CollatzConjecture.OneFamilyTowerSupport.Table01
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem checked_24 : deepCheck 24=true := by decide +kernel
private theorem checked_25 : deepCheck 25=true := by decide +kernel
private theorem checked_26 : deepCheck 26=true := by decide +kernel
private theorem checked_27 : deepCheck 27=true := by decide +kernel
private theorem checked_28 : deepCheck 28=true := by decide +kernel
private theorem checked_29 : deepCheck 29=true := by decide +kernel
private theorem checked_30 : deepCheck 30=true := by decide +kernel
private theorem checked_31 : deepCheck 31=true := by decide +kernel
private theorem checked_32 : deepCheck 32=true := by decide +kernel
private theorem checked_33 : deepCheck 33=true := by decide +kernel
private theorem checked_34 : deepCheck 34=true := by decide +kernel
private theorem checked_35 : deepCheck 35=true := by decide +kernel
private theorem checked_36 : deepCheck 36=true := by decide +kernel
private theorem checked_37 : deepCheck 37=true := by decide +kernel
private theorem checked_38 : deepCheck 38=true := by decide +kernel
private theorem checked_39 : deepCheck 39=true := by decide +kernel
private theorem checked_40 : deepCheck 40=true := by decide +kernel
private theorem checked_41 : deepCheck 41=true := by decide +kernel
private theorem checked_42 : deepCheck 42=true := by decide +kernel
private theorem checked_43 : deepCheck 43=true := by decide +kernel
private theorem checked_44 : deepCheck 44=true := by decide +kernel
private theorem checked_45 : deepCheck 45=true := by decide +kernel
private theorem checked_46 : deepCheck 46=true := by decide +kernel
private theorem checked_47 : deepCheck 47=true := by decide +kernel

/-- The original Huffman chunks numbered 24 through 47 satisfy the affine test. -/
theorem checked (i : Fin 24) : deepCheck (24+i.val)=true := by
  fin_cases i
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34
  · exact checked_35
  · exact checked_36
  · exact checked_37
  · exact checked_38
  · exact checked_39
  · exact checked_40
  · exact checked_41
  · exact checked_42
  · exact checked_43
  · exact checked_44
  · exact checked_45
  · exact checked_46
  · exact checked_47

end CollatzConjecture.OneFamilyTowerSupport.Table01
