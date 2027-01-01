import Mathlib
import Collatz.Community.Ledger.Gap46DIO17Prune

/-! Gap46 DIO17 monotonicity companion (abstract).
Consumer: thinking-h DIO17 pricing.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO17Mono

open CollatzConjecture.Gap46DIO17Prune

theorem dio17B_antitone {p q r s u v w x y z aa ab ac ad ae af p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') :
    dio17B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ≤ dio17B p q r s u v w x y z aa ab ac ad ae af := by
  unfold dio17B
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
  linarith

theorem dio17S_antitone {a p q r s u v w x y z aa ab ac ad ae af a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af') :
    dio17S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af'
      ≤ dio17S a p q r s u v w x y z aa ab ac ad ae af := by
  unfold dio17S
  have hB := dio17B_antitone hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf
  have hBpos : (0 : ℚ) ≤ dio17B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' := by
    have := dio17B_gt_one p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af'
    linarith
  have hpow := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio17B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af'
      ≤ (2 / 3 : ℚ) ^ a * dio17B p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' :=
        mul_le_mul_of_nonneg_right hpow hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio17B p q r s u v w x y z aa ab ac ad ae af :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

theorem dio17S_gt (a p q r s u v w x y z aa ab ac ad ae af : ℕ) :
    (2 / 3 : ℚ) ^ a < dio17S a p q r s u v w x y z aa ab ac ad ae af := by
  unfold dio17S
  have ha := pow_two_thirds_pos a
  have hb := dio17B_gt_one p q r s u v w x y z aa ab ac ad ae af
  nlinarith [mul_pos ha (show (0 : ℚ) < dio17B p q r s u v w x y z aa ab ac ad ae af - 1 by
    linarith)]

theorem dio17_prune_propagate
    {a p q r s u v w x y z aa ab ac ad ae af a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (haa : aa ≤ aa') (hab : ab ≤ ab') (hac : ac ≤ ac') (had : ad ≤ ad') (hae : ae ≤ ae') (haf : af ≤ af')
    (hhi : dio17S a p q r s u v w x y z aa ab ac ad ae af ≤ hi) :
    dio17S a' p' q' r' s' u' v' w' x' y' z' aa' ab' ac' ad' ae' af' ≤ hi :=
  le_trans (dio17S_antitone ha hp hq hr hs hu hv hw hx hy hz haa hab hac had hae haf) hhi

end CollatzConjecture.Gap46DIO17Mono
