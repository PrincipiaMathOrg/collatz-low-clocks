import Mathlib
import Collatz.Community.Ledger.Gap46DIO15Prune

/-! Gap46 DIO15 monotonicity companion (abstract).
Consumer: thinking-h DIO15 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO15Mono

open CollatzConjecture.Gap46DIO15Prune

theorem dio15B_antitone {p q r s u v w x y z aa ab ac ad p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') :
    dio15B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ≤ dio15B p q r s u v w x y z aa ab ac ad := by
  unfold dio15B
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
  linarith

theorem dio15S_antitone {a p q r s u v w x y z aa ab ac ad a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') :
    dio15S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad'
      ≤ dio15S a p q r s u v w x y z aa ab ac ad := by
  unfold dio15S
  have hB := dio15B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had
  have hBpos : (0 : ℚ) ≤ dio15B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' := by
    have := dio15B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio15B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad'
      ≤ (2 / 3 : ℚ) ^ a * dio15B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio15B p q r s u v w x y z aa ab ac ad :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio15S_gt (a p q r s u v w x y z aa ab ac ad : ℕ) :
    (2 / 3 : ℚ) ^ a < dio15S a p q r s u v w x y z aa ab ac ad := by
  unfold dio15S
  have ha := pow_two_thirds_pos a
  have hb := dio15B_gt_one p q r s u v w x y z aa ab ac ad
  nlinarith [mul_pos ha (show (0 : ℚ) < dio15B p q r s u v w x y z aa ab ac ad - 1 by
    linarith)]

theorem dio15_prune_propagate
    {a p q r s u v w x y z aa ab ac ad a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad')
    (hhi : dio15S a p q r s u v w x y z aa ab ac ad ≤ hi) :
    dio15S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ≤ hi :=
  le_trans (dio15S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had) hhi

end CollatzConjecture.Gap46DIO15Mono
