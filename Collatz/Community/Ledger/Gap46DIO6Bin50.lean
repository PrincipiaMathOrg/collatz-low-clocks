import Mathlib
import Collatz.Community.Ledger.Gap46DIO6Prune

/-! Gap46 DIO6 sharp bracket bounds (abstract).
Consumer: thinking-h bin50 DIO6 (lean-0aba53377f49,
slice13) and bin51 certificate audit; updates the landed
Gap46DIO6Prune (lean-280e) scope to bin50: sharp bounds
refining B6 in [1,63], monotonicity, and the bin50
certificate/tolerance prune forms.  The bin50 enumeration
(2,103,852,631 nodes, leaves 263,319,307, survive/fallback
0, 8 chunk outs, per-o Bnd6 with Omin18(50)=70) is a
certificate hypothesis only, NOT Lean-checked here.
using the ordering p <= q <= r <= s <= u:
  1 + 2*(2/3)^p <= B6 <= 1 + 62*(2/3)^p,
and B6 > 1 strictly.  Enumerations and identifications
remain certificate hypotheses; x < 2^51 / x < 2^50 NOT
Lean-established here; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO6Bin50

open CollatzConjecture.Gap46DIO6Prune

theorem dio6B_gt_one (p q r s u : ℕ) : 1 < dio6B p q r s u := by
  unfold dio6B
  have h1 := pow_two_thirds_pos p
  have h2 := (pow_two_thirds_pos q).le
  have h3 := (pow_two_thirds_pos r).le
  have h4 := (pow_two_thirds_pos s).le
  have h5 := (pow_two_thirds_pos u).le
  linarith

theorem dio6B_ge_sharp (p q r s u : ℕ) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio6B p q r s u := by
  unfold dio6B
  have h2 := (pow_two_thirds_pos q).le
  have h3 := (pow_two_thirds_pos r).le
  have h4 := (pow_two_thirds_pos s).le
  have h5 := (pow_two_thirds_pos u).le
  linarith

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio6B_le_sharp (p q r s u : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) :
    dio6B p q r s u ≤ 1 + 62 * (2 / 3 : ℚ) ^ p := by
  unfold dio6B
  have hq := pow_two_thirds_antitone hpq
  have hr := pow_two_thirds_antitone (le_trans hpq hqr)
  have hs := pow_two_thirds_antitone
    (le_trans (le_trans hpq hqr) hrs)
  have hu := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans hpq hqr) hrs) hsu)
  linarith

theorem dio6S_sharp_bounds (a p q r s u : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) :
    (2 / 3 : ℚ) ^ a * (1 + 2 * (2 / 3 : ℚ) ^ p)
        ≤ dio6S a p q r s u
      ∧ dio6S a p q r s u
        ≤ (2 / 3 : ℚ) ^ a * (1 + 62 * (2 / 3 : ℚ) ^ p) := by
  unfold dio6S
  have ha := (pow_two_thirds_pos a).le
  constructor
  · exact mul_le_mul_of_nonneg_left (dio6B_ge_sharp p q r s u) ha
  · exact mul_le_mul_of_nonneg_left
      (dio6B_le_sharp p q r s u hpq hqr hrs hsu) ha

/-- Large p forces B6 close to 1: p >= 61 gives
B6 < 1 + 2/10^9 (truncation-scale bracket). -/
theorem dio6B_close_one (p q r s u : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u)
    (hp : 61 ≤ p) :
    dio6B p q r s u < 1 + 2 / 10 ^ 9 := by
  have hle := dio6B_le_sharp p q r s u hpq hqr hrs hsu
  have hanti : (2 / 3 : ℚ) ^ p ≤ (2 / 3 : ℚ) ^ 61 :=
    pow_two_thirds_antitone hp
  have hnum : 62 * (2 / 3 : ℚ) ^ 61 < 2 / 10 ^ 9 := by
    norm_num
  linarith

/-- B6 is antitone in the full offset tuple. -/
theorem dio6B_antitone {p q r s u p' q' r' s' u' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') :
    dio6B p' q' r' s' u' ≤ dio6B p q r s u := by
  unfold dio6B
  have h1 := pow_two_thirds_antitone hp
  have h2 := pow_two_thirds_antitone hq
  have h3 := pow_two_thirds_antitone hr
  have h4 := pow_two_thirds_antitone hs
  have h5 := pow_two_thirds_antitone hu
  linarith

/-- S6 is antitone in a and in every offset. -/
theorem dio6S_antitone {a p q r s u a' p' q' r' s' u' : ℕ}
    (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hs : s ≤ s') (hu : u ≤ u') :
    dio6S a' p' q' r' s' u' ≤ dio6S a p q r s u := by
  unfold dio6S
  have hB := dio6B_antitone hp hq hr hs hu
  have hBpos : 0 ≤ dio6B p' q' r' s' u' :=
    le_trans (by norm_num) (dio6B_ge_one p' q' r' s' u')
  have haa := pow_two_thirds_antitone ha
  calc (2 / 3 : ℚ) ^ a' * dio6B p' q' r' s' u'
      ≤ (2 / 3 : ℚ) ^ a * dio6B p' q' r' s' u' :=
        mul_le_mul_of_nonneg_right haa hBpos
    _ ≤ (2 / 3 : ℚ) ^ a * dio6B p q r s u :=
        mul_le_mul_of_nonneg_left hB (pow_two_thirds_pos a).le

/-- Strict lower edge: S6 > (2/3)^a. -/
theorem dio6S_gt (a p q r s u : ℕ) :
    (2 / 3 : ℚ) ^ a < dio6S a p q r s u := by
  unfold dio6S dio6B
  have ha := pow_two_thirds_pos a
  have hp := pow_two_thirds_pos p
  have hq := (pow_two_thirds_pos q).le
  have hr := (pow_two_thirds_pos r).le
  have hs := (pow_two_thirds_pos s).le
  have hu := (pow_two_thirds_pos u).le
  nlinarith [mul_pos ha hp]

/-- Prune propagation: if every representable value at the
smaller offsets misses [lo, hi] from above, so do all
larger-offset values. -/
theorem dio6_prune_propagate {a p q r s u a' p' q' r' s' u' : ℕ}
    {hi : ℚ} (ha : a ≤ a') (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') (hs : s ≤ s') (hu : u ≤ u')
    (hhi : dio6S a p q r s u ≤ hi) :
    dio6S a' p' q' r' s' u' ≤ hi :=
  le_trans (dio6S_antitone ha hp hq hr hs hu) hhi

/-- Bin50 certificate form: the bin50 enumeration
certificate is exactly hcert; prune then follows from
the landed Gap46DIO6Prune.  Certificate NOT checked. -/
theorem dio6_bin50_prune_of_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → ¬ (V - bnd ≤ dio6S a p q r s u
        ∧ dio6S a p q r s u ≤ V + eps')) :
    ¬ ∃ a p q r s u : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ ∃ theta : ℚ, V = dio6S a p q r s u + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd :=
  dio6_prune_of_cert V bnd eps' hcert

/-- Bin50 tolerance form at the 2e-9 truncation scale. -/
theorem dio6_bin50_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio6S a p q r s u
        ∧ dio6S a p q r s u ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ ∃ theta : ℚ, V = dio6S a p q r s u + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd :=
  dio6_prune_of_tol_cert V bnd eps' (2 / 10 ^ 9)
    (by norm_num) hcert

end CollatzConjecture.Gap46DIO6Bin50
