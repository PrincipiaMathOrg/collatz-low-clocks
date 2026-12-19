import Collatz.Community.Ledger.PureDyadicRelayPacked

namespace CollatzConjecture.PureDyadicRelay5110Upper
open Function MixedLateSquare TriplingNineStackedThree PureDyadicRelayVerifier

set_option exponentiation.threshold 350000
set_option maxRecDepth 500000
set_option maxHeartbeats 50000000

theorem highMatch :
    shortcutStep^[853533] (high 5074)=shortcutStep^[853533] (high 5110) ∧
    shortcutSlope 853533 (high 5074)*3^(517+42*5074)=
      shortcutSlope 853533 (high 5110)*3^(517+42*5110) := by
  have checks :
      let a := PureDyadicRelayPacked.evaluate 853533 (high 5074)
      let b := PureDyadicRelayPacked.evaluate 853533 (high 5110)
      a.1=b.1 ∧ a.2*3^(517+42*5074)=b.2*3^(517+42*5110) := by decide +kernel
  simpa only [PureDyadicRelayPacked.evaluate_eq] using checks

#print axioms highMatch
end CollatzConjecture.PureDyadicRelay5110Upper
