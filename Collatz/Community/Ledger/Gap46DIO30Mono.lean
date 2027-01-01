import Mathlib
import Collatz.Community.Ledger.Gap46DIO30Prune

/-! Gap46 DIO30 monotonicity companion (abstract).
Consumer: thinking-h DIO30 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO30Mono

open CollatzConjecture.Gap46DIO30Prune

theorem dio30B_antitone {p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj') (hak : ak ≤ ak') (hal : al ≤ al') (ham : am ≤ am') (han : an ≤ an') (hao : ao ≤ ao') (hap : ap ≤ ap') (haq : aq ≤ aq') (har : ar ≤ ar') (has : as ≤ as') :
    dio30B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as' ≤ dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as := by
  unfold dio30B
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
  have h23 := pow_two_thirds_antitone ham
  have h24 := pow_two_thirds_antitone han
  have h25 := pow_two_thirds_antitone hao
  have h26 := pow_two_thirds_antitone hap
  have h27 := pow_two_thirds_antitone haq
  have h28 := pow_two_thirds_antitone har
  have h29 := pow_two_thirds_antitone has
  linarith

theorem dio30S_antitone {a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj') (hak : ak ≤ ak') (hal : al ≤ al') (ham : am ≤ am') (han : an ≤ an') (hao : ao ≤ ao') (hap : ap ≤ ap') (haq : aq ≤ aq') (har : ar ≤ ar') (has : as ≤ as') :
    dio30S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as'
      ≤ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as := by
  unfold dio30S
  have hB := dio30B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah hai haj hak hal ham han hao hap haq har has
  have hBpos : (0 : ℚ) ≤ dio30B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as' := by
    have := dio30B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio30B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as'
      ≤ (2 / 3 : ℚ) ^ a * dio30B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio30S_gt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) :
    (2 / 3 : ℚ) ^ a < dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as := by
  unfold dio30S
  have ha := pow_two_thirds_pos a
  have hb := dio30B_gt_one p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
  nlinarith [mul_pos ha (show (0 : ℚ) < dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as - 1 by
    linarith)]

theorem dio30_prune_propagate
    {a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj') (hak : ak ≤ ak') (hal : al ≤ al') (ham : am ≤ am') (han : an ≤ an') (hao : ao ≤ ao') (hap : ap ≤ ap') (haq : aq ≤ aq') (har : ar ≤ ar') (has : as ≤ as')
    (hhi : dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ hi) :
    dio30S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ak' al' am' an' ao' ap' aq' ar' as' ≤ hi :=
  le_trans (dio30S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah hai haj hak hal ham han hao hap haq har has) hhi

end CollatzConjecture.Gap46DIO30Mono
