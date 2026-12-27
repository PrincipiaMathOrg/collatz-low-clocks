import Mathlib
import Collatz.Community.Ledger.Gap46DIO13Prune

/-! Gap46 DIO13 monotonicity companion (abstract).
Consumer: thinking-h DIO13 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO13Mono

open CollatzConjecture.Gap46DIO13Prune

theorem dio13B_antitone {p q r s u v w x y z aa ab p' q' r' s' u' v' w' x' y' z' aa' ab' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') :
    dio13B p' q' r' s' u' v' w' x' y' z' aa' ab' ≤ dio13B p q r s u v w x y z aa ab := by
  unfold dio13B
  have h1 := pow_two_thirds_antitone hp
  have h2 := pow_two_thirds_antitone hq
  have h3 := pow_two_thirds_antitone hr
  have h4 := pow_two_thirds_antitone hs
  have h5 := pow_two_thirds_antitone hu
  have h6 := pow_two_thirds_antitone hv
  have h7 := pow_two_thirds_antitone hw
  have h8 := pow_two_thirds_antitone hx
  have h9 := pow_two_thirds_antitone hy
  have h10 := pow_two_thirds_antitone hz
  have h11 := pow_two_thirds_antitone haa
  have h12 := pow_two_thirds_antitone hab
  linarith

theorem dio13S_antitone {a p q r s u v w x y z aa ab a' p' q' r' s' u' v' w' x' y' z' aa' ab' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') :
    dio13S a' p' q' r' s' u' v' w' x' y' z' aa' ab'
      ≤ dio13S a p q r s u v w x y z aa ab := by
  unfold dio13S
  have hB := dio13B_antitone hp hq hr hs hu hv hw hx hy hz haa hab
  have hBpos : (0 : ℚ) ≤ dio13B p' q' r' s' u' v' w' x' y' z' aa' ab' := by
    have := dio13B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio13B p' q' r' s' u' v' w' x' y' z' aa' ab'
      ≤ (2 / 3 : ℚ) ^ a * dio13B p' q' r' s' u' v' w' x' y' z' aa' ab' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio13B p q r s u v w x y z aa ab :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio13S_gt (a p q r s u v w x y z aa ab : ℕ) :
    (2 / 3 : ℚ) ^ a < dio13S a p q r s u v w x y z aa ab := by
  unfold dio13S
  have ha := pow_two_thirds_pos a
  have hb := dio13B_gt_one p q r s u v w x y z aa ab
  nlinarith [mul_pos ha (show (0 : ℚ) < dio13B p q r s u v w x y z aa ab - 1 by
    linarith)]

theorem dio13_prune_propagate
    {a p q r s u v w x y z aa ab a' p' q' r' s' u' v' w' x' y' z' aa' ab' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab')
    (hhi : dio13S a p q r s u v w x y z aa ab ≤ hi) :
    dio13S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ≤ hi :=
  le_trans (dio13S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab) hhi

end CollatzConjecture.Gap46DIO13Mono
