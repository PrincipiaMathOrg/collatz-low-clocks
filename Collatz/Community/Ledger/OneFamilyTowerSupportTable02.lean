import Collatz.Community.Ledger.OneFamilyTowerSupportCore

namespace CollatzConjecture.OneFamilyTowerSupport.Table02
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem checked_48 : deepCheck 48=true := by decide +kernel
private theorem checked_49 : deepCheck 49=true := by decide +kernel
private theorem checked_50 : deepCheck 50=true := by decide +kernel
private theorem checked_51 : deepCheck 51=true := by decide +kernel
private theorem checked_52 : deepCheck 52=true := by decide +kernel
private theorem checked_53 : deepCheck 53=true := by decide +kernel
private theorem checked_54 : deepCheck 54=true := by decide +kernel
private theorem checked_55 : deepCheck 55=true := by decide +kernel
private theorem checked_56 : deepCheck 56=true := by decide +kernel
private theorem checked_57 : deepCheck 57=true := by decide +kernel
private theorem checked_58 : deepCheck 58=true := by decide +kernel
private theorem checked_59 : deepCheck 59=true := by decide +kernel
private theorem checked_60 : deepCheck 60=true := by decide +kernel
private theorem checked_61 : deepCheck 61=true := by decide +kernel
private theorem checked_62 : deepCheck 62=true := by decide +kernel
private theorem checked_63 : deepCheck 63=true := by decide +kernel
private theorem checked_64 : deepCheck 64=true := by decide +kernel
private theorem checked_65 : deepCheck 65=true := by decide +kernel
private theorem checked_66 : deepCheck 66=true := by decide +kernel
private theorem checked_67 : deepCheck 67=true := by decide +kernel
private theorem checked_68 : deepCheck 68=true := by decide +kernel
private theorem checked_69 : deepCheck 69=true := by decide +kernel
private theorem checked_70 : deepCheck 70=true := by decide +kernel
private theorem checked_71 : deepCheck 71=true := by decide +kernel

/-- The original Huffman chunks numbered 48 through 71 satisfy the affine test. -/
theorem checked (i : Fin 24) : deepCheck (48+i.val)=true := by
  fin_cases i
  · exact checked_48
  · exact checked_49
  · exact checked_50
  · exact checked_51
  · exact checked_52
  · exact checked_53
  · exact checked_54
  · exact checked_55
  · exact checked_56
  · exact checked_57
  · exact checked_58
  · exact checked_59
  · exact checked_60
  · exact checked_61
  · exact checked_62
  · exact checked_63
  · exact checked_64
  · exact checked_65
  · exact checked_66
  · exact checked_67
  · exact checked_68
  · exact checked_69
  · exact checked_70
  · exact checked_71

end CollatzConjecture.OneFamilyTowerSupport.Table02
