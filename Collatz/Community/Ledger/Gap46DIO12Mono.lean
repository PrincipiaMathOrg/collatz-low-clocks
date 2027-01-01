import Mathlib
import Collatz.Community.Ledger.Gap46DIO12Prune

/-! Gap46 DIO12 monotonicity companion (abstract).
Consumer: thinking-h DIO12 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO12Mono

open CollatzConjecture.Gap46DIO12Prune

theorem dio12B_antitone {p q r s u v w x y z aa p' q' r' s' u' v' w' x' y' z' aa' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') :
    dio12B p' q' r' s' u' v' w' x' y' z' aa' ≤ dio12B p q r s u v w x y z aa := by
  unfold dio12B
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
  linarith

theorem dio12S_antitone {a p q r s u v w x y z aa a' p' q' r' s' u' v' w' x' y' z' aa' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') :
    dio12S a' p' q' r' s' u' v' w' x' y' z' aa'
      ≤ dio12S a p q r s u v w x y z aa := by
  unfold dio12S
  have hB := dio12B_antitone hp hq hr hs hu hv hw hx hy hz haa
  have hBpos : (0 : ℚ) ≤ dio12B p' q' r' s' u' v' w' x' y' z' aa' := by
    have := dio12B_gt_one p' q' r' s' u' v' w' x' y' z' aa'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio12B p' q' r' s' u' v' w' x' y' z' aa'
      ≤ (2 / 3 : ℚ) ^ a * dio12B p' q' r' s' u' v' w' x' y' z' aa' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio12B p q r s u v w x y z aa :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio12S_gt (a p q r s u v w x y z aa : ℕ) :
    (2 / 3 : ℚ) ^ a < dio12S a p q r s u v w x y z aa := by
  unfold dio12S
  have ha := pow_two_thirds_pos a
  have hb := dio12B_gt_one p q r s u v w x y z aa
  nlinarith [mul_pos ha (show (0 : ℚ) < dio12B p q r s u v w x y z aa - 1 by
    linarith)]

theorem dio12_prune_propagate
    {a p q r s u v w x y z aa a' p' q' r' s' u' v' w' x' y' z' aa' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa')
    (hhi : dio12S a p q r s u v w x y z aa ≤ hi) :
    dio12S a' p' q' r' s' u' v' w' x' y' z' aa' ≤ hi :=
  le_trans (dio12S_antitone ha hp hq hr hs hu hv hw hx hy hz haa) hhi

end CollatzConjecture.Gap46DIO12Mono
