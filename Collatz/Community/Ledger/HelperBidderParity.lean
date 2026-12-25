import Mathlib
import Collatz.Community.Ledger.Row314OwnTwoLift

/-! Helper/bidder parity disjointness (delegate lean-792e2545c5de,
source thinking-h n-6556483851).

Every tariff helper `c` is odd (a `c % 9 = 1` contact), while the
landed `Row314OwnTwoLift.OwnOne` residue is `b % 576 = 82` (even).
Hence an odd helper is never `OwnOne`. The five bid stages
(Half/Quarter/Eighth/Sixteenth/ThirtySecond) and the key/cost
recurrence live in the PowerDirectBid/PowerRayPrice chain, whose
direct Community import currently duplicates Ledger definitions
and blocks the Community aggregate build (n-bbacaac78c); a concrete
standalone proof exists there (check e226aafd). Here `Active`,
`key`, `cost` and the stage multipliers enter as explicit
variables with the exact hypothesis shapes used:

* an Active bidder at any stage has residue `82 % 288`;
* a non-OwnOne buyer receives no offer, so its key is exactly the
  stay bid `M * cost`.

What remains unproved / to identify concretely: instantiating
`Active`/`key`/`cost` with the PowerDirectBid definitions and
discharging those two hypotheses, once the upstream duplicate is
resolved. Below is unproved; helper depth `r >= 15` is not
established here. Nothing here proves S-cover or Collatz. -/

namespace CollatzConjecture.HelperBidderParity

open Row314OwnTwoLift (OwnOne)

/-- An odd number is never `OwnOne`: the OwnOne residue
`82 % 576` is even. -/
theorem not_ownOne_of_odd {c : ℕ} (hc : Odd c) : ¬ OwnOne c := by
  intro h
  unfold OwnOne at h
  obtain ⟨k, hk⟩ := hc
  omega

/-- Residue form: helpers with `c % 288 ∈ {217, 1}` (in particular
`c % 9 = 1` contacts in those classes) are never `OwnOne`. -/
theorem not_ownOne_of_residue {c : ℕ}
    (hc : c % 288 = 217 ∨ c % 288 = 1) : ¬ OwnOne c := by
  apply not_ownOne_of_odd
  rcases hc with h | h
  · exact ⟨144 * (c / 288) + 108, by omega⟩
  · exact ⟨144 * (c / 288), by omega⟩

variable {Stage : Type} {Active : Stage → ℕ → Prop}
  {key cost : Stage → ℕ → ℕ} {M : Stage → ℕ}

/-- An odd helper is Active at no bid stage, given that Active
bidders have residue `82 % 288`. -/
theorem not_active_of_odd
    (hactive : ∀ (s : Stage) (v : ℕ), Active s v → v % 288 = 82)
    {c : ℕ} (hc : Odd c) (s : Stage) : ¬ Active s c := by
  intro h
  have h82 := hactive s c h
  obtain ⟨k, hk⟩ := hc
  omega

/-- An odd helper can never be an offer bidder for any buyer at
any stage: offer bidders are Active, hence even-residue. -/
theorem never_offer_bidder
    (hactive : ∀ (s : Stage) (v : ℕ), Active s v → v % 288 = 82)
    {c : ℕ} (hc : Odd c) (s : Stage) :
    ¬ OwnOne c ∧ ¬ Active s c :=
  ⟨not_ownOne_of_odd hc, not_active_of_odd hactive hc s⟩

/-- Stay-bid key exactness: a non-OwnOne buyer receives no offer,
so an odd helper's key at every stage is exactly `M * cost`
(no discount at any stage, hence no stage-split purchase). -/
theorem key_eq_stay_of_odd
    (hstay : ∀ (s : Stage) (c : ℕ), ¬ OwnOne c →
      key s c = M s * cost s c)
    {c : ℕ} (hc : Odd c) (s : Stage) :
    key s c = M s * cost s c :=
  hstay s c (not_ownOne_of_odd hc)

/-- Combined two-helper eligibility package for one odd helper:
never OwnOne, never Active, key is the stay bid at every stage. -/
theorem helper_eligibility
    (hactive : ∀ (s : Stage) (v : ℕ), Active s v → v % 288 = 82)
    (hstay : ∀ (s : Stage) (c : ℕ), ¬ OwnOne c →
      key s c = M s * cost s c)
    {c : ℕ} (hc : Odd c) (s : Stage) :
    ¬ OwnOne c ∧ ¬ Active s c ∧ key s c = M s * cost s c :=
  ⟨not_ownOne_of_odd hc, not_active_of_odd hactive hc s,
    key_eq_stay_of_odd hstay hc s⟩

end CollatzConjecture.HelperBidderParity
