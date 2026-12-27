import Mathlib
import Collatz.Community.Ledger.Gap46DIO9Prune

/-! Gap46 DIO9 monotonicity companion (abstract).
Consumer: thinking-h bin47 DIO9 pricing.
Enumerations/identifications certificate hypotheses only;
x < 2^47 NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO9Mono

open CollatzConjecture.Gap46DIO9Prune

theorem dio9B_antitone {p q r s u v w x p' q' r' s' u' v' w' x' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w')
    (hx : x ≤ x') :
    dio9B p' q' r' s' u' v' w' x' ≤ dio9B p q r s u v w x := by
  unfold dio9B
  have h1 := pow_two_thirds_antitone hp
  have h2 := pow_two_thirds_antitone hq
  have h3 := pow_two_thirds_antitone hr
  have h4 := pow_two_thirds_antitone hs
  have h5 := pow_two_thirds_antitone hu
  have h6 := pow_two_thirds_antitone hv
  have h7 := pow_two_thirds_antitone hw
  have h8 := pow_two_thirds_antitone hx
  linarith

theorem dio9S_antitone {a p q r s u v w x a' p' q' r' s' u' v' w' x' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w')
    (hx : x ≤ x') :
    dio9S a' p' q' r' s' u' v' w' x'
      ≤ dio9S a p q r s u v w x := by
  unfold dio9S
  have hB := dio9B_antitone hp hq hr hs hu hv hw hx
  have hBpos : (0 : ℚ) ≤ dio9B p' q' r' s' u' v' w' x' := by
    have := dio9B_gt_one p' q' r' s' u' v' w' x'
    linarith
  have haa := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio9B p' q' r' s' u' v' w' x'
      ≤ (2 / 3 : ℚ) ^ a * dio9B p' q' r' s' u' v' w' x' :=
        mul_le_mul_of_nonneg_right haa hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio9B p q r s u v w x :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio9S_gt (a p q r s u v w x : ℕ) :
    (2 / 3 : ℚ) ^ a < dio9S a p q r s u v w x := by
  unfold dio9S
  have ha := pow_two_thirds_pos a
  have hb := dio9B_gt_one p q r s u v w x
  nlinarith [mul_pos ha (show (0 : ℚ) < dio9B p q r s u v w x - 1 by
    linarith)]

theorem dio9_prune_propagate
    {a p q r s u v w x a' p' q' r' s' u' v' w' x' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v')
    (hw : w ≤ w') (hx : x ≤ x')
    (hhi : dio9S a p q r s u v w x ≤ hi) :
    dio9S a' p' q' r' s' u' v' w' x' ≤ hi :=
  le_trans (dio9S_antitone ha hp hq hr hs hu hv hw hx) hhi

end CollatzConjecture.Gap46DIO9Mono
