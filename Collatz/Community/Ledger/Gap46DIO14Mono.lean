import Mathlib
import Collatz.Community.Ledger.Gap46DIO14Prune

/-! Gap46 DIO14 monotonicity companion (abstract).
Consumer: thinking-h DIO14 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO14Mono

open CollatzConjecture.Gap46DIO14Prune

theorem dio14B_antitone {p q r s u v w x y z aa ab ac p' q' r' s' u' v' w' x' y' z' aa' ab' ac' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') :
    dio14B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ≤ dio14B p q r s u v w x y z aa ab ac := by
  unfold dio14B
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
  have h13 := pow_two_thirds_antitone hac
  linarith

theorem dio14S_antitone {a p q r s u v w x y z aa ab ac a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') :
    dio14S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac'
      ≤ dio14S a p q r s u v w x y z aa ab ac := by
  unfold dio14S
  have hB := dio14B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac
  have hBpos : (0 : ℚ) ≤ dio14B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' := by
    have := dio14B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio14B p' q' r' s' u' v' w' x' y' z' aa' ab' ac'
      ≤ (2 / 3 : ℚ) ^ a * dio14B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio14B p q r s u v w x y z aa ab ac :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio14S_gt (a p q r s u v w x y z aa ab ac : ℕ) :
    (2 / 3 : ℚ) ^ a < dio14S a p q r s u v w x y z aa ab ac := by
  unfold dio14S
  have ha := pow_two_thirds_pos a
  have hb := dio14B_gt_one p q r s u v w x y z aa ab ac
  nlinarith [mul_pos ha (show (0 : ℚ) < dio14B p q r s u v w x y z aa ab ac - 1 by
    linarith)]

theorem dio14_prune_propagate
    {a p q r s u v w x y z aa ab ac a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac')
    (hhi : dio14S a p q r s u v w x y z aa ab ac ≤ hi) :
    dio14S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ≤ hi :=
  le_trans (dio14S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac) hhi

end CollatzConjecture.Gap46DIO14Mono
