import Mathlib
import Collatz.Community.Ledger.Gap46DIO16Prune

/-! Gap46 DIO16 monotonicity companion (abstract).
Consumer: thinking-h DIO16 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO16Mono

open CollatzConjecture.Gap46DIO16Prune

theorem dio16B_antitone {p q r s u v w x y z aa ab ac ad ae p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') :
    dio16B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' ≤ dio16B p q r s u v w x y z aa ab ac ad ae := by
  unfold dio16B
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
  have h14 := pow_two_thirds_antitone had
  have h15 := pow_two_thirds_antitone hae
  linarith

theorem dio16S_antitone {a p q r s u v w x y z aa ab ac ad ae a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') :
    dio16S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae'
      ≤ dio16S a p q r s u v w x y z aa ab ac ad ae := by
  unfold dio16S
  have hB := dio16B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had hae
  have hBpos : (0 : ℚ) ≤ dio16B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' := by
    have := dio16B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio16B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae'
      ≤ (2 / 3 : ℚ) ^ a * dio16B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio16B p q r s u v w x y z aa ab ac ad ae :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio16S_gt (a p q r s u v w x y z aa ab ac ad ae : ℕ) :
    (2 / 3 : ℚ) ^ a < dio16S a p q r s u v w x y z aa ab ac ad ae := by
  unfold dio16S
  have ha := pow_two_thirds_pos a
  have hb := dio16B_gt_one p q r s u v w x y z aa ab ac ad ae
  nlinarith [mul_pos ha (show (0 : ℚ) < dio16B p q r s u v w x y z aa ab ac ad ae - 1 by
    linarith)]

theorem dio16_prune_propagate
    {a p q r s u v w x y z aa ab ac ad ae a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae')
    (hhi : dio16S a p q r s u v w x y z aa ab ac ad ae ≤ hi) :
    dio16S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' ≤ hi :=
  le_trans (dio16S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had hae) hhi

end CollatzConjecture.Gap46DIO16Mono
