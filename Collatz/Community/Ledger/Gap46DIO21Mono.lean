import Mathlib
import Collatz.Community.Ledger.Gap46DIO21Prune

/-! Gap46 DIO21 monotonicity companion (abstract).
Consumer: thinking-h DIO21 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO21Mono

open CollatzConjecture.Gap46DIO21Prune

theorem dio21B_antitone {p q r s u v w x y z aa ab ac ad ae af ag ah ai aj p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj') :
    dio21B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ≤ dio21B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj := by
  unfold dio21B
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
  linarith

theorem dio21S_antitone {a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj') :
    dio21S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj'
      ≤ dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj := by
  unfold dio21S
  have hB := dio21B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah hai haj
  have hBpos : (0 : ℚ) ≤ dio21B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' := by
    have := dio21B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio21B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj'
      ≤ (2 / 3 : ℚ) ^ a * dio21B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio21B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio21S_gt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj : ℕ) :
    (2 / 3 : ℚ) ^ a < dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj := by
  unfold dio21S
  have ha := pow_two_thirds_pos a
  have hb := dio21B_gt_one p q r s u v w x y z aa ab ac ad ae af ag ah ai aj
  nlinarith [mul_pos ha (show (0 : ℚ) < dio21B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj - 1 by
    linarith)]

theorem dio21_prune_propagate
    {a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') (hai : ai ≤ ai') (haj : aj ≤ aj')
    (hhi : dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ≤ hi) :
    dio21S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ai' aj' ≤ hi :=
  le_trans (dio21S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah hai haj) hhi

end CollatzConjecture.Gap46DIO21Mono
