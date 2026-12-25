import Collatz.Community.Ledger.PureDyadicShiftedDonor

namespace CollatzConjecture.PureDyadicGapTwelveContact
open Function PureDyadicShiftedDonor
open private OffsetCheck from Collatz.Community.Ledger.PureDyadicBetweenGrades24

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

private theorem shiftValid : shift54.Valid := by decide +kernel

private theorem lowCheck :
    OffsetCheck 31 (808+66*168179920+54) (66*(168179921-168179920)-54) 1 1 := by
  decide +kernel

private theorem highCheck :
    OffsetCheck 32 (517+42*168179920+35) (42*(168179921-168179920)-35) 34 17 := by
  decide +kernel

theorem atPhase (v : ℕ) :
    let j := 168179920+2^29*v
    let k := 168179921+2^29*v
    shortcutStep^[31+(54+clock j)] (source j shift54.i)=shortcutStep^[31+clock k] (source k 0) ∧
    shortcutStep^[32+(54+clock j)] (9*source j shift54.i-1)=shortcutStep^[32+clock k] (9*source k 0-1) :=
  contacts shift54 shiftValid 168179920 168179921 31 32 29
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) lowCheck highCheck v

#print axioms atPhase
end CollatzConjecture.PureDyadicGapTwelveContact
