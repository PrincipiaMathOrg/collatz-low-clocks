import Mathlib
import Collatz.Community.Ledger.AffineSyncSlope
import Collatz.Community.Ledger.Row314CommonRank

/-!
Instantiation of `AffineSync.sync` on the ray4 Shield donor
(n-b936d3a7e4 / n-b0966b6adc), conditional assembly.

Buyer chart hypotheses are explicit: on the donor chart
`z ↦ (h z, c z)`, the first physical contact
`T^[s] (parent (h z)) = c z` holds; after `s + 29` ordinary
shortcut steps on the upper arm `9 * parent (h z) - 1` the chart
is the affine progression `x + G * 3^a * z`, and after `29` steps
on `9 * c z - 1` it is `y + G * 3^b * z`, with `G` odd; and the
strict original-price comparison `W (c z) < W (parent (h z))`
holds with `0 < c z`, `c z % 9 = 1`.

Then `AffineSync.sync` gives a synchronized refinement
`r + 2^j * z` on which the second physical contact holds, the
odd-step counts balance (`AffineSyncSlope.odd_count_balance`),
and the native `Row314CommonRank.Paid W` predicate holds at
every refined parameter.

Honest scope: the buyer chart identities, first contact, and
price comparison are explicit hypotheses (the native chart
verification for the literal h=2 template is the unproved link
here).  No Source exclusion or final-closure claim is made.
-/

namespace CollatzConjecture.Ray4AffineSyncPaid

open CollatzConjecture Row314CommonRank

/-- Synchronized refinement of the ray4 donor chart yields both
physical contacts, balanced odd-step counts, and native `Paid`. -/
theorem ray4_paid_of_charts
    {W h c : ℕ → ℕ} {s G a b x y : ℕ} (hG : G % 2 = 1)
    (hfirst : ∀ z, shortcutStep^[s] (parent (h z)) = c z)
    (hA : ∀ z, shortcutStep^[s + 29] (9 * parent (h z) - 1) =
      x + G * 3 ^ a * z)
    (hB : ∀ z, shortcutStep^[29] (9 * c z - 1) = y + G * 3 ^ b * z)
    (hcpos : ∀ z, 0 < c z) (hcmod : ∀ z, c z % 9 = 1)
    (hprice : ∀ z, W (c z) < W (parent (h z))) :
    ∃ r j, r < 2 ^ j ∧
      (∃ e f, shortcutSlope j (x + G * 3 ^ a * r) = 3 ^ e ∧
        shortcutSlope j (y + G * 3 ^ b * r) = 3 ^ f ∧ a + e = b + f) ∧
      ∀ z, Paid W (h (r + 2 ^ j * z)) := by
  obtain ⟨r, j, hr, hsync⟩ := AffineSync.sync G a b x y hG
  refine ⟨r, j, hr, AffineSyncSlope.odd_count_balance (by omega) hsync,
    fun z => ?_⟩
  set w := r + 2 ^ j * z with hw
  have hsecond :
      shortcutStep^[j + (s + 29)] (9 * parent (h w) - 1) =
        shortcutStep^[j + 29] (9 * c w - 1) := by
    calc shortcutStep^[j + (s + 29)] (9 * parent (h w) - 1)
        = shortcutStep^[j] (x + G * 3 ^ a * w) := by
          rw [Function.iterate_add_apply, hA w]
      _ = shortcutStep^[j] (y + G * 3 ^ b * w) := hsync z
      _ = shortcutStep^[j + 29] (9 * c w - 1) := by
          rw [Function.iterate_add_apply, hB w]
  exact Or.inr (Or.inr (Or.inl ⟨c w, hcpos w, hcmod w, hprice w,
    ⟨s, 0, by simpa using hfirst w⟩,
    ⟨j + (s + 29), j + 29, hsecond⟩⟩))

end CollatzConjecture.Ray4AffineSyncPaid
