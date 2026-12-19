import Mathlib
import Collatz.Community.Ledger.Gap46DIO23Prune

/-! Gap46 DIO23 monotonicity companion (abstract).
Consumer: thinking-h DIO23 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO23Mono

open CollatzConjecture.Gap46DIO23Prune

theorem dio23B_antitone {p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj') (hak : ak ≤ ak') (hal : al ≤ al') :
    dio23B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' ≤ dio23B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al := by
  unfold dio23B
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
  have h20 := pow_two_thirds_antitone haj
  have h21 := pow_two_thirds_antitone hak
  have h22 := pow_two_thirds_antitone hal
  linarith

theorem dio23S_antitone {a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj') (hak : ak ≤ ak') (hal : al ≤ al') :
    dio23S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al'
      ≤ dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al := by
  unfold dio23S
  have hB := dio23B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah hai haj hak hal
  have hBpos : (0 : ℚ) ≤ dio23B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' := by
    have := dio23B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio23B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al'
      ≤ (2 / 3 : ℚ) ^ a * dio23B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio23B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio23S_gt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al : ℕ) :
    (2 / 3 : ℚ) ^ a < dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al := by
  unfold dio23S
  have ha := pow_two_thirds_pos a
  have hb := dio23B_gt_one p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al
  nlinarith [mul_pos ha (show (0 : ℚ) < dio23B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al - 1 by
    linarith)]

theorem dio23_prune_propagate
    {a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj') (hak : ak ≤ ak') (hal : al ≤ al')
    (hhi : dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al ≤ hi) :
    dio23S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' ≤ hi :=
  le_trans (dio23S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah hai haj hak hal) hhi

end CollatzConjecture.Gap46DIO23Mono
