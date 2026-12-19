import Mathlib
import Collatz.Community.Ledger.Gap46DIO20Prune

/-! Gap46 DIO20 monotonicity companion (abstract).
Consumer: thinking-h DIO20 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO20Mono

open CollatzConjecture.Gap46DIO20Prune

theorem dio20B_antitone {p q r s u v w x y z aa ab ac ad ae af ag ah ai p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') :
    dio20B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' ≤ dio20B p q r s u v w x y z aa ab ac ad ae af ag ah ai := by
  unfold dio20B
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
  have h18 := pow_two_thirds_antitone hah
  have h19 := pow_two_thirds_antitone hai
  linarith

theorem dio20S_antitone {a p q r s u v w x y z aa ab ac ad ae af ag ah ai a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') :
    dio20S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai'
      ≤ dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai := by
  unfold dio20S
  have hB := dio20B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah hai
  have hBpos : (0 : ℚ) ≤ dio20B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' := by
    have := dio20B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio20B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai'
      ≤ (2 / 3 : ℚ) ^ a * dio20B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio20B p q r s u v w x y z aa ab ac ad ae af ag ah ai :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio20S_gt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai : ℕ) :
    (2 / 3 : ℚ) ^ a < dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai := by
  unfold dio20S
  have ha := pow_two_thirds_pos a
  have hb := dio20B_gt_one p q r s u v w x y z aa ab ac ad ae af ag ah ai
  nlinarith [mul_pos ha (show (0 : ℚ) < dio20B p q r s u v w x y z aa ab ac ad ae af ag ah ai - 1 by
    linarith)]

theorem dio20_prune_propagate
    {a p q r s u v w x y z aa ab ac ad ae af ag ah ai a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai')
    (hhi : dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai ≤ hi) :
    dio20S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' ≤ hi :=
  le_trans (dio20S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah hai) hhi

end CollatzConjecture.Gap46DIO20Mono
