import Mathlib
import Collatz.Community.Ledger.Gap46DIO18Prune

/-! Gap46 DIO18 monotonicity companion (abstract).
Consumer: thinking-h DIO18 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO18Mono

open CollatzConjecture.Gap46DIO18Prune

theorem dio18B_antitone {p q r s u v w x y z aa ab ac ad ae af ag p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') :
    dio18B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ≤ dio18B p q r s u v w x y z aa ab ac ad ae af ag := by
  unfold dio18B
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
  have h16 := pow_two_thirds_antitone haf
  have h17 := pow_two_thirds_antitone hag
  linarith

theorem dio18S_antitone {a p q r s u v w x y z aa ab ac ad ae af ag a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') :
    dio18S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag'
      ≤ dio18S a p q r s u v w x y z aa ab ac ad ae af ag := by
  unfold dio18S
  have hB := dio18B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag
  have hBpos : (0 : ℚ) ≤ dio18B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' := by
    have := dio18B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio18B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag'
      ≤ (2 / 3 : ℚ) ^ a * dio18B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio18B p q r s u v w x y z aa ab ac ad ae af ag :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio18S_gt (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ) :
    (2 / 3 : ℚ) ^ a < dio18S a p q r s u v w x y z aa ab ac ad ae af ag := by
  unfold dio18S
  have ha := pow_two_thirds_pos a
  have hb := dio18B_gt_one p q r s u v w x y z aa ab ac ad ae af ag
  nlinarith [mul_pos ha (show (0 : ℚ) < dio18B p q r s u v w x y z aa ab ac ad ae af ag - 1 by
    linarith)]

theorem dio18_prune_propagate
    {a p q r s u v w x y z aa ab ac ad ae af ag a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag')
    (hhi : dio18S a p q r s u v w x y z aa ab ac ad ae af ag ≤ hi) :
    dio18S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ≤ hi :=
  le_trans (dio18S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag) hhi

end CollatzConjecture.Gap46DIO18Mono
