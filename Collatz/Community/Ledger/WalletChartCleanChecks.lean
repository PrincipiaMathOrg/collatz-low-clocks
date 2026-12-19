import Collatz.Community.Ledger.WalletChartProbe
namespace CollatzConjecture.WalletChartCleanChecks
open WalletChartProbe (page)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
theorem p000:page false false 0=true:=by decide +kernel
theorem p001:page false false 1=true:=by decide +kernel
theorem p002:page false false 2=true:=by decide +kernel
theorem p003:page false false 3=true:=by decide +kernel
theorem p004:page false false 4=true:=by decide +kernel
theorem p005:page false false 5=true:=by decide +kernel
theorem p006:page false false 6=true:=by decide +kernel
theorem p010:page false true 0=true:=by decide +kernel
theorem p011:page false true 1=true:=by decide +kernel
theorem p012:page false true 2=true:=by decide +kernel
theorem p013:page false true 3=true:=by decide +kernel
theorem p014:page false true 4=true:=by decide +kernel
theorem p015:page false true 5=true:=by decide +kernel
theorem p016:page false true 6=true:=by decide +kernel
theorem p100:page true false 0=true:=by decide +kernel
theorem p101:page true false 1=true:=by decide +kernel
theorem p102:page true false 2=true:=by decide +kernel
theorem p103:page true false 3=true:=by decide +kernel
theorem p104:page true false 4=true:=by decide +kernel
theorem p105:page true false 5=true:=by decide +kernel
theorem p106:page true false 6=true:=by decide +kernel
theorem p110:page true true 0=true:=by decide +kernel
theorem p111:page true true 1=true:=by decide +kernel
theorem p112:page true true 2=true:=by decide +kernel
theorem p113:page true true 3=true:=by decide +kernel
theorem p114:page true true 4=true:=by decide +kernel
theorem p115:page true true 5=true:=by decide +kernel
theorem p116:page true true 6=true:=by decide +kernel
theorem verified (a l:Bool) {g:ℕ} (bound:g<7):page a l g=true:=by
  cases a <;> cases l
  · interval_cases g
    · exact p000
    · exact p001
    · exact p002
    · exact p003
    · exact p004
    · exact p005
    · exact p006
  · interval_cases g
    · exact p010
    · exact p011
    · exact p012
    · exact p013
    · exact p014
    · exact p015
    · exact p016
  · interval_cases g
    · exact p100
    · exact p101
    · exact p102
    · exact p103
    · exact p104
    · exact p105
    · exact p106
  · interval_cases g
    · exact p110
    · exact p111
    · exact p112
    · exact p113
    · exact p114
    · exact p115
    · exact p116
#print axioms verified
end CollatzConjecture.WalletChartCleanChecks
