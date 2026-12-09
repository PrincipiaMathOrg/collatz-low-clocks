import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.TriplingClockThirteenEarlierGateWord
open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Fourteen initial odd shortcuts, followed by the fixed 24-symbol suffix.
    The output has residue one modulo 3^14 for every cofactor. -/
theorem steering38 (j : ℕ) :
    shortcutStep^[38] (247352410111+2^38*j) = 9412882993 + 3^21*j := by
  rw [shortcutIterate_add_pow,
      show shortcutStep^[38] 247352410111=9412882993 by decide +kernel,
      show shortcutSlope 38 247352410111=3^21 by decide +kernel]

theorem ternaryTarget (j : ℕ) :
    (shortcutStep^[38] (247352410111+2^38*j))%4782969=1 := by
  rw [steering38]
  change (9412882993+10460353203*j)%4782969=1
  omega

/-- On the indicated binary input class the output ranges inside the actual
    depth-24 gate progression, including every ternary condition. -/
theorem depthTwentyFourTarget (k : ℕ) :
    shortcutStep^[38] (247352410111+2^38*(123509752969+2^37*k)) =
      230951267109699580+657366253849018368*(1965+2187*k) := by
  rw [steering38]
  ring

theorem depthThirtyEightTarget (k : ℕ) :
    shortcutStep^[38] (247352410111+2^38*(1439696127345801+2^51*k)) =
      2866390147235707879420+10770288703062316941312*(1398+2187*k) := by
  rw [steering38]
  ring

#print axioms steering38
#print axioms ternaryTarget
#print axioms depthTwentyFourTarget
#print axioms depthThirtyEightTarget
end CollatzConjecture.TriplingClockThirteenEarlierGateWord
