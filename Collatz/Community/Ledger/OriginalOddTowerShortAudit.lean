import Collatz.Community.Ledger.OriginalDyadicFourthPriceBarrier

/-! # A fixed short-path audit 144 steps into the physical odd run -/
namespace CollatzConjecture.OriginalOddTowerShortAudit

open Function
open private excludes excludes_sound from Collatz.Community.Ledger.OriginalSharedTowerPaidWitness
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 1600

abbrev anchor : ℕ :=
  164293808665859689754222091284065277367389392924925405999508347495461026696767296013990566305693118584896
abbrev price : ℕ := 25483686688032268393863594606723
abbrev mass : ℕ := 19*3^56+1341647*2^53

theorem address : 2^217*anchor ≡ 3^144*mass-2^217 [MOD 3^219] := by decide +kernel

private theorem audit : excludes (anchor/price) 217 anchor=true := by decide +kernel

theorem missing {z j : ℕ} (cheap : z≤anchor/price) (time : j≤217) : T^[j] z≠anchor :=
  excludes_sound audit cheap time

#print axioms missing
end CollatzConjecture.OriginalOddTowerShortAudit
