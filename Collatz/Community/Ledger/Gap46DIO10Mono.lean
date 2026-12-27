import Mathlib
import Collatz.Community.Ledger.Gap46DIO10Prune

/-! Gap46 DIO10 monotonicity companion (abstract).
Consumer: thinking-h bin46 DIO10 pricing.
Enumerations/identifications certificate hypotheses only;
x < 2^46 NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO10Mono

open CollatzConjecture.Gap46DIO10Prune

theorem dio10B_antitone {p q r s u v w x y p' q' r' s' u' v' w' x' y' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w')
    (hx : x ≤ x') (hy : y ≤ y') :
    dio10B p' q' r' s' u' v' w' x' y' ≤ dio10B p q r s u v w x y := by
  unfold dio10B
  have h1 := pow_two_thirds_antitone hp
  have h2 := pow_two_thirds_antitone hq
  have h3 := pow_two_thirds_antitone hr
  have h4 := pow_two_thirds_antitone hs
  have h5 := pow_two_thirds_antitone hu
  have h6 := pow_two_thirds_antitone hv
  have h7 := pow_two_thirds_antitone hw
  have h8 := pow_two_thirds_antitone hx
  have h9 := pow_two_thirds_antitone hy
  linarith

theorem dio10S_antitone {a p q r s u v w x y a' p' q' r' s' u' v' w' x' y' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w')
    (hx : x ≤ x') (hy : y ≤ y') :
    dio10S a' p' q' r' s' u' v' w' x' y'
      ≤ dio10S a p q r s u v w x y := by
  unfold dio10S
  have hB := dio10B_antitone hp hq hr hs hu hv hw hx hy
  have hBpos : (0 : ℚ) ≤ dio10B p' q' r' s' u' v' w' x' y' := by
    have := dio10B_gt_one p' q' r' s' u' v' w' x' y'
    linarith
  have haa := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio10B p' q' r' s' u' v' w' x' y'
      ≤ (2 / 3 : ℚ) ^ a * dio10B p' q' r' s' u' v' w' x' y' :=
        mul_le_mul_of_nonneg_right haa hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio10B p q r s u v w x y :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio10S_gt (a p q r s u v w x y : ℕ) :
    (2 / 3 : ℚ) ^ a < dio10S a p q r s u v w x y := by
  unfold dio10S
  have ha := pow_two_thirds_pos a
  have hb := dio10B_gt_one p q r s u v w x y
  nlinarith [mul_pos ha (show (0 : ℚ) < dio10B p q r s u v w x y - 1 by
    linarith)]

theorem dio10_prune_propagate
    {a p q r s u v w x y a' p' q' r' s' u' v' w' x' y' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v')
    (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y')
    (hhi : dio10S a p q r s u v w x y ≤ hi) :
    dio10S a' p' q' r' s' u' v' w' x' y' ≤ hi :=
  le_trans (dio10S_antitone ha hp hq hr hs hu hv hw hx hy) hhi

end CollatzConjecture.Gap46DIO10Mono
