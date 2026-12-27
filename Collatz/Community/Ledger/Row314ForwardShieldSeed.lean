import Collatz.Community.Ledger.Row314ShieldForwardOriginal
import Collatz.Community.Ledger.Row314OriginalShieldSeed

namespace CollatzConjecture.Row314ForwardShieldSeed

open Row314CommonRank (parent Below)
open Row314ShieldPeriodData (ownP)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314PositiveSeedNeighborhoods (Ready)
open Row314SeedLapDescent (buyer helper)
open Row314CrossedFloorBatchCriterion (weight)
open Axis36ShortReturn (Unmarked)
open ThreeLowPairRank (Q)

set_option autoImplicit false

/-- 288 contributes five factors of two and two factors of three. -/
theorem period_factor : 288 * 2^59 * 3^34 = ownP := by decide +kernel

theorem period_dvd {j r : ℕ} (hj : 59 ≤ j) (hr : 34 ≤ r) :
    ownP ∣ 288 * 2^j * 3^r := by
  obtain ⟨u, rfl⟩ : ∃ u, j = 59 + u := ⟨j - 59, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, r = 34 + v := ⟨r - 34, by omega⟩
  refine ⟨2^u * 3^v, ?_⟩
  rw [pow_add (2 : ℕ) 59 u, pow_add (3 : ℕ) 34 v]
  calc
    288 * (2^59 * 2^u) * (3^34 * 3^v)
        = (288 * 2^59 * 3^34) * (2^u * 3^v) := by ac_rfl
    _ = ownP * (2^u * 3^v) := by rw [period_factor]

/-- Forward persistence starts at the seed itself. -/
theorem helper_shield {a j r : ℕ} (hj : 59 ≤ j) (hr : 34 ≤ r)
    (stock : Shield (parent a)) (t : ℕ) : Shield (parent (helper a j r t)) :=
  Row314OriginalShieldSeed.on_ray (a := a) (j := j) (r := r) (t := t) (base := parent a) (step := ownP)
    ⟨0, by simp⟩ (period_dvd hj hr)
    (fun k => Row314ShieldForwardOriginal.all_lifts (parent a) k stock)

/-- Every lift may use the actual earlier price, including a discounted buyer. -/
theorem whole865 {a j : ℕ} (even : a % 2 = 0) (hj : 59 ≤ j)
    (ready : Ready a j) (size : parent a ≤ 288 * 2^j)
    (stock : Shield (parent a)) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (parent (buyer a j 865 t))) :
    Q P (parent (buyer a j 865 t)) :=
  Row314OriginalShieldSeed.whole865 (a := a) (j := j) (base := parent a) (step := ownP)
    even (by omega) ready size ⟨0, by simp⟩ (period_dvd (r := 865) hj (by decide))
    (fun k => Row314ShieldForwardOriginal.all_lifts (parent a) k stock) t inv below

/-- An unmarked buyer admits the smaller displacement with 34 laps. -/
theorem whole34_of_unmarked {a j : ℕ} (even : a % 2 = 0) (hj : 59 ≤ j)
    (ready : Ready a j) (stock : Shield (parent a)) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (unmarked : Unmarked (parent (buyer a j 34 t)))
    (below : Below weight P (parent (buyer a j 34 t))) :
    Q P (parent (buyer a j 34 t)) := by
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst t
    simpa [buyer] using Row314PositiveSeedNeighborhoods.centre ready inv
  · exact Row314CommonRank.pay inv
      (Row314OriginalShieldSeed.short_paid (a := a) (j := j) (r := 34) (t := t) even (by omega) ready (by decide) ht
        (helper_shield (a := a) (r := 34) hj (by decide) stock t) unmarked) below

#print axioms period_factor
#print axioms period_dvd
#print axioms helper_shield
#print axioms whole865
#print axioms whole34_of_unmarked
end CollatzConjecture.Row314ForwardShieldSeed
