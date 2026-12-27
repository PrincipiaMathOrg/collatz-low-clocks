import Collatz.Community.Ledger.FifthCarryAxis
import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.FifthCarryFreeMerge

open Function
open FifthCarryAxis (b d h)

def parameter (z : ℕ) : ℕ := 283226195 + 2^29*z

private theorem lower_form (z : ℕ) :
    d (parameter z) = 445254578679553657554613685069458 + 2^65*(3^28*z) := by
  unfold d parameter
  rw [Nat.mul_add, ← Nat.mul_assoc,
    show 1572081206902992767287296 * 2^29 = (2 : ℕ)^65*3^28 by decide +kernel,
    Nat.mul_assoc, ← Nat.add_assoc,
    show 217411281963312367150738 + 1572081206902992767287296 * 283226195 =
      445254578679553657554613685069458 by decide +kernel]

private theorem upper_form (z : ℕ) :
    9*d (parameter z)-1 = 4007291208115982917991523165625121 + 2^65*(3^30*z) := by
  rw [lower_form, Nat.mul_add]
  have scaled : 9*(2^65*(3^28*z)) = 2^65*(3^30*z) := by
    calc
      _ = 2^65*((9*3^28)*z) := by ac_rfl
      _ = _ := by rw [show 9*(3 : ℕ)^28=3^30 by decide +kernel]
  rw [scaled, Nat.add_comm (9*445254578679553657554613685069458),
    Nat.add_sub_assoc (by decide : 1 ≤ 9*445254578679553657554613685069458)]
  exact Nat.add_comm _ _

/-- The target donor's two comparison arms meet without any further purchase. -/
theorem donor_merges (z : ℕ) :
    shortcutStep^[65] (d (parameter z)) = shortcutStep^[65] (9*d (parameter z)-1) := by
  rw [upper_form, lower_form, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[65] 445254578679553657554613685069458=30676887854307087022660376 by decide +kernel,
    show shortcutStep^[65] 4007291208115982917991523165625121=30676887854307087022660376 by decide +kernel,
    show shortcutSlope 65 445254578679553657554613685069458=3^26 by decide +kernel,
    show shortcutSlope 65 4007291208115982917991523165625121=3^24 by decide +kernel]
  simp only [← Nat.mul_assoc, ← pow_add]

/-- The two 42-step contacts transport the free donor merge to the original caller. -/
theorem caller_merges (z : ℕ) :
    shortcutStep^[107] (b (parameter z)) = shortcutStep^[107] (9*b (parameter z)-1) := by
  rw [show (107 : ℕ) = 65+42 from rfl]
  simp only [iterate_add_apply, FifthCarryAxis.lower, FifthCarryAxis.upper]
  exact (donor_merges z).symm

theorem caller_paid (W : ℕ → ℕ) (z : ℕ) :
    Row314CommonRank.Paid W (h (parameter z)) := by
  refine Or.inl ⟨107, ?_⟩
  change shortcutStep^[107] (82+288*h (parameter z)) =
    shortcutStep^[107] (9*(82+288*h (parameter z))-1)
  rw [← (FifthCarryAxis.source (parameter z)).1]
  exact caller_merges z

#print axioms donor_merges
#print axioms caller_paid
end CollatzConjecture.FifthCarryFreeMerge
