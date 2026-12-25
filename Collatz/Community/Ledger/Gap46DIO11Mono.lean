import Mathlib
import Collatz.Community.Ledger.Gap46DIO11Prune

/-! Gap46 DIO11 monotonicity companion (abstract).
Consumer: thinking-h DIO11 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO11Mono

open CollatzConjecture.Gap46DIO11Prune

theorem dio11B_antitone {p q r s u v w x y z p' q' r' s' u' v' w' x' y' z' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w')
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    dio11B p' q' r' s' u' v' w' x' y' z' ≤ dio11B p q r s u v w x y z := by
  unfold dio11B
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
  linarith

theorem dio11S_antitone {a p q r s u v w x y z a' p' q' r' s' u' v' w' x' y' z' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w')
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    dio11S a' p' q' r' s' u' v' w' x' y' z'
      ≤ dio11S a p q r s u v w x y z := by
  unfold dio11S
  have hB := dio11B_antitone hp hq hr hs hu hv hw hx hy hz
  have hBpos : (0 : ℚ) ≤ dio11B p' q' r' s' u' v' w' x' y' z' := by
    have := dio11B_gt_one p' q' r' s' u' v' w' x' y' z'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio11B p' q' r' s' u' v' w' x' y' z'
      ≤ (2 / 3 : ℚ) ^ a * dio11B p' q' r' s' u' v' w' x' y' z' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio11B p q r s u v w x y z :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio11S_gt (a p q r s u v w x y z : ℕ) :
    (2 / 3 : ℚ) ^ a < dio11S a p q r s u v w x y z := by
  unfold dio11S
  have ha := pow_two_thirds_pos a
  have hb := dio11B_gt_one p q r s u v w x y z
  nlinarith [mul_pos ha (show (0 : ℚ) < dio11B p q r s u v w x y z - 1 by
    linarith)]

theorem dio11_prune_propagate
    {a p q r s u v w x y z a' p' q' r' s' u' v' w' x' y' z' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v')
    (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hhi : dio11S a p q r s u v w x y z ≤ hi) :
    dio11S a' p' q' r' s' u' v' w' x' y' z' ≤ hi :=
  le_trans (dio11S_antitone ha hp hq hr hs hu hv hw hx hy hz) hhi

end CollatzConjecture.Gap46DIO11Mono
