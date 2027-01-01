import Collatz.Community.Ledger.Thin43Transport

namespace CollatzConjecture.Row314GuardedMarkSelectedWitness

open Row314CommonRank (parent Guard)
open Row314OwnTwoLift (OwnOne)
open Row314CompFiveLocate (pick)
open Row314CostedPointed (Residual oldWeight terminal)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- The guarded-bridge buyer `B(t) = parent (2^24 * t)`. -/
abbrev B (t : ℕ) : ℕ := 82 + 4831838208 * t

theorem B_eq_parent (t : ℕ) : B t = parent (2 ^ 24 * t) := by
  unfold parent B
  ring

/-- Guard holds at every bridge index `2^24 * t`: the first two clauses
fail modulo 64 and 128 respectively, and the third clause would require
`3 * B(t) - 278 = 32 * (-1 + 452984832 * t)`, of exact 2-adic valuation 5,
to be divisible by `4 ^ 11`. -/
theorem guard_bridge (t : ℕ) : Guard (2 ^ 24 * t) := by
  intro bad
  rcases bad with bad | bad | ⟨g, w, eq, _⟩
  · omega
  · omega
  · have dvd : (64 : ℕ) ∣ 4 ^ (g + 11) * w := by
      have h : (4 : ℕ) ^ 3 ∣ 4 ^ (g + 11) := Nat.pow_dvd_pow 4 (by omega)
      exact Dvd.dvd.mul_right h w
    obtain ⟨k, hk⟩ := dvd
    -- `eq` uses `Row314SeedContraction.parent`, while the opened `parent`
    -- is `Row314CommonRank.parent`; both are the same abbrev formula, so
    -- restate `eq` arithmetically instead of unfolding the wrong `parent`.
    have eq' : 3 * (82 + 288 * (2 ^ 24 * t)) =
        278 + 4 ^ (g + 11) * w := eq
    rw [hk] at eq'
    omega

/-- OwnOne is automatic on the whole bridge. -/
theorem ownOne_bridge (t : ℕ) : OwnOne (B t) := by
  unfold OwnOne B
  omega

/-- Exact selected-witness characterization of `Thin43Transport.Mark` on the
guarded bridge, unfolding `Discounted`/`Costly`/`terminal` exactly with
`h = 8 * s + 7` and `parent h = 2098 + 2304 * s`. -/
theorem mark_iff (t : ℕ) :
    Thin43Transport.Mark (B t) ↔
      ∃ s z, pick s = some z ∧ Guard (8 * s + 7) ∧
        Residual Row314FootRank.high fee Shield Keep Extra (8 * s + 7) ∧
        Row314CompFiveGraph.Used z.index z.parameter (B t) ∧
        B t ≤ z.claim.fee * (2098 + 2304 * s) ∧
        oldWeight Row314FootRank.high fee (2098 + 2304 * s) ≤
          oldWeight Row314FootRank.high fee (B t) := by
  constructor
  · rintro ⟨_own, h, guard, res, comp, ⟨z, picked, used, size⟩, price⟩
    refine ⟨h / 8, z, picked, ?_, ?_, used, ?_, ?_⟩
    · have hh : h = 8 * (h / 8) + 7 := by omega
      rw [← hh]
      exact guard
    · have hh : h = 8 * (h / 8) + 7 := by omega
      rw [← hh]
      exact res
    · have hp : parent h = 2098 + 2304 * (h / 8) := by
        unfold parent
        omega
      rw [hp] at size
      exact size
    · have hp : parent h = 2098 + 2304 * (h / 8) := by
        unfold parent
        omega
      rw [hp] at price
      exact price
  · rintro ⟨s, z, picked, guard, res, used, size, price⟩
    refine ⟨ownOne_bridge t, 8 * s + 7, guard, res, by omega, ⟨z, ?_, used, ?_⟩, ?_⟩
    · have : (8 * s + 7) / 8 = s := by omega
      rw [this]
      exact picked
    · have hp : parent (8 * s + 7) = 2098 + 2304 * s := by
        unfold parent
        ring
      rw [hp]
      exact size
    · have hp : parent (8 * s + 7) = 2098 + 2304 * s := by
        unfold parent
        ring
      rw [hp]
      exact price

private theorem live_parent {h : ℕ} (guard : Guard h) :
    ThreeRow224Price.Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by unfold parent; omega)⟩

/-- Price forms at the selected caller and at the bridge buyer, via
`ThreeRow314Price.at_open314` (both are Live row-314 points). -/
theorem price_forms {s t : ℕ} (guard : Guard (8 * s + 7)) :
    oldWeight Row314FootRank.high fee (2098 + 2304 * s) =
        fee (2098 + 2304 * s) * (2098 + 2304 * s) ∧
      oldWeight Row314FootRank.high fee (B t) = fee (B t) * B t := by
  constructor
  · have hp : (2098 + 2304 * s) = parent (8 * s + 7) := by
      unfold parent
      ring
    rw [hp]
    exact ThreeRow314Price.at_open314 (live_parent guard) (by unfold parent; omega)
  · rw [B_eq_parent]
    exact ThreeRow314Price.at_open314 (live_parent (guard_bridge t))
      (by unfold parent; omega)

#print axioms guard_bridge
#print axioms ownOne_bridge
#print axioms mark_iff
#print axioms price_forms

end CollatzConjecture.Row314GuardedMarkSelectedWitness
