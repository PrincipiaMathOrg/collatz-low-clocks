import Mathlib
import Collatz.Community.Ledger.Gap46DIO8Prune

/-! Gap46 DIO8 monotonicity companion (abstract).
Consumer: thinking-h bin48 DIO8 pricing.
Enumerations/identifications certificate hypotheses only;
x < 2^48 NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO8Mono

open CollatzConjecture.Gap46DIO8Prune


theorem dio8B_antitone {p q r s u v w p' q' r' s' u' v' w' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') :
    dio8B p' q' r' s' u' v' w' ≤ dio8B p q r s u v w := by
  unfold dio8B
  have h1 := pow_two_thirds_antitone hp
  have h2 := pow_two_thirds_antitone hq
  have h3 := pow_two_thirds_antitone hr
  have h4 := pow_two_thirds_antitone hs
  have h5 := pow_two_thirds_antitone hu
  have h6 := pow_two_thirds_antitone hv
  have h7 := pow_two_thirds_antitone hw
  linarith

theorem dio8S_antitone {a p q r s u v w a' p' q' r' s' u' v' w' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') :
    dio8S a' p' q' r' s' u' v' w' ≤ dio8S a p q r s u v w := by
  unfold dio8S
  have hB := dio8B_antitone hp hq hr hs hu hv hw
  have hBpos : (0 : ℚ) ≤ dio8B p' q' r' s' u' v' w' := by
    have := dio8B_gt_one p' q' r' s' u' v' w'
    linarith
  have haa := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio8B p' q' r' s' u' v' w'
      ≤ (2 / 3 : ℚ) ^ a * dio8B p' q' r' s' u' v' w' :=
        mul_le_mul_of_nonneg_right haa hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio8B p q r s u v w :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio8S_gt (a p q r s u v w : ℕ) :
    (2 / 3 : ℚ) ^ a < dio8S a p q r s u v w := by
  unfold dio8S
  have ha := pow_two_thirds_pos a
  have hb := dio8B_gt_one p q r s u v w
  nlinarith [mul_pos ha (show (0:ℚ) < dio8B p q r s u v w - 1 by linarith)]

theorem dio8_prune_propagate {a p q r s u v w a' p' q' r' s' u' v' w' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w')
    (hhi : dio8S a p q r s u v w ≤ hi) :
    dio8S a' p' q' r' s' u' v' w' ≤ hi :=
  le_trans (dio8S_antitone ha hp hq hr hs hu hv hw) hhi

end CollatzConjecture.Gap46DIO8Mono
