import Mathlib
import Collatz.Community.Ledger.Gap46DIO19Prune

/-! Gap46 DIO19 monotonicity companion (abstract).
Consumer: thinking-h DIO19 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO19Mono

open CollatzConjecture.Gap46DIO19Prune

theorem dio19B_antitone {p q r s u v w x y z aa ab ac ad ae af ag ah p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') :
    dio19B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ≤ dio19B p q r s u v w x y z aa ab ac ad ae af ag ah := by
  unfold dio19B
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
  linarith

theorem dio19S_antitone {a p q r s u v w x y z aa ab ac ad ae af ag ah a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah') :
    dio19S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah'
      ≤ dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah := by
  unfold dio19S
  have hB := dio19B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah
  have hBpos : (0 : ℚ) ≤ dio19B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' := by
    have := dio19B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio19B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah'
      ≤ (2 / 3 : ℚ) ^ a * dio19B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio19B p q r s u v w x y z aa ab ac ad ae af ag ah :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio19S_gt (a p q r s u v w x y z aa ab ac ad ae af ag ah : ℕ) :
    (2 / 3 : ℚ) ^ a < dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah := by
  unfold dio19S
  have ha := pow_two_thirds_pos a
  have hb := dio19B_gt_one p q r s u v w x y z aa ab ac ad ae af ag ah
  nlinarith [mul_pos ha (show (0 : ℚ) < dio19B p q r s u v w x y z aa ab ac ad ae af ag ah - 1 by
    linarith)]

theorem dio19_prune_propagate
    {a p q r s u v w x y z aa ab ac ad ae af ag ah a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') (hag : ag ≤ ag') (hah : ah ≤ ah')
    (hhi : dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah ≤ hi) :
    dio19S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ag' ah' ≤ hi :=
  le_trans (dio19S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf hag hah) hhi

end CollatzConjecture.Gap46DIO19Mono
