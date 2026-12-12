import Collatz.Community.Ledger.Row314FloorPrime226

namespace CollatzConjecture.Row314RetainedCycle
open Row314TariffBottom (parent)
open Row314TwoFamilyIndependentFootprints (Shield)

/-- Clause-2 receiver and its 226-buyer. -/
def B (t : ℕ) : ℕ := 36658 + 82944 * t
def A (t : ℕ) : ℕ := 65170 + 147456 * t

theorem B_eq_parent (t : ℕ) : B t = parent (127 + 288 * t) := by
  unfold B parent; omega

theorem A_eq_parent (t : ℕ) : A t = parent (226 + 512 * t) := by
  unfold A parent; omega

theorem bounds (t : ℕ) : B t < A t ∧ A t < 2 * B t := by
  unfold B A; omega

/-- No weight whatsoever can make both directed comparisons strict:
this is the source226 / Kept-via-A 2-cycle. -/
theorem no_weight_cycle {W : ℕ → ℕ} {x y : ℕ} :
    ¬(W x < W y ∧ W y < W x) := by
  rintro ⟨h1, h2⟩
  omega

/-- Retained clause-2 form: under `Shield (A t)` the source226 edge
needs `W (B t) < W (A t)`, while paying the Kept row `B t` via its
buyer `A t` needs the reverse. Both cannot hold for any weight `W`,
so retained rows need a different helper or a non-Swapped transfer;
no rank/fusion repricing can break the cycle. (The Shield hypothesis
is what makes both edges relevant; the obstruction itself is
unconditional.) -/
theorem retained_cycle {W : ℕ → ℕ} {t : ℕ}
    (_shield : Shield (parent (226 + 512 * t))) :
    ¬(W (B t) < W (A t) ∧ W (A t) < W (B t)) :=
  no_weight_cycle

/-- Fee form: repricing `B t` to fee `F` (buyer fee `2^30`) would need
`F * B t > 2^30 * A t` to leave Kept via the tariff and
`F * B t < 2^30 * A t` to keep the source226 edge. Impossible. -/
theorem fee_cycle {F t : ℕ} :
    ¬(2 ^ 30 * A t < F * B t ∧ F * B t < 2 ^ 30 * A t) := by
  rintro ⟨h1, h2⟩
  omega

#print axioms retained_cycle
#print axioms fee_cycle
end CollatzConjecture.Row314RetainedCycle
