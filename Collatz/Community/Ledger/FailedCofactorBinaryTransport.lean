import Collatz.Community.Ledger.FailedCofactorRequestTransfer
import Collatz.Community.Ledger.EvenFourTowerGap

/-!
# Two cheap ordinary representatives on the failed-helper progression

Following the route's row-one and row-189 coordinates, both exact
representatives come directly from the two physical arms. This transport
applies to every invariant label and every parameter.
-/
namespace CollatzConjecture.FailedCofactorAlternatePurchase

open Function
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V label_iterate)



/-- A short ordinary representative of the lower terminal's label. -/
def cheapLower (t : ℕ) : ℕ := 275503615+362797056*t

theorem residual_shapes (t : ℕ) :
    cheapLower t=2^9*twinCofactor t-1 ∧
    terminal t=11664*twinCofactor t-1 ∧
    targetSource t=2^13*twinCofactor t-1 := by
  unfold cheapLower terminal targetSource twinCofactor
  norm_num; omega

theorem cheap_lower_meeting (t : ℕ) :
    shortcutStep^[11] (cheapLower t)=shortcutStep^[6] (terminal t) := by
  rw [show cheapLower t=275503615+2^11*(177147*t) by unfold cheapLower; ring,
      shortcutIterate_add_pow,show shortcutStep^[11] 275503615=7943463389 by decide,
      show shortcutSlope 11 275503615=59049 by decide,
      show terminal t=6276316751+2^6*(129140163*t) by unfold terminal; ring,
      shortcutIterate_add_pow,show shortcutStep^[6] 6276316751=7943463389 by decide,
      show shortcutSlope 6 6276316751=81 by decide]
  ring

theorem alternate_meets_source (t : ℕ) :
    shortcutStep^[4] (alternate t)=shortcutStep (targetSource t) := by
  rw [show alternate t=35264462842+2^4*(2902376448*t) by unfold alternate; ring,
      shortcutIterate_add_pow,show shortcutStep^[4] 35264462842=6612086783 by decide,
      show shortcutSlope 4 35264462842=3 by decide,
      show shortcutStep (targetSource t)=shortcutStep^[1] (targetSource t) by rfl,
      show targetSource t=4408057855+2^1*(2902376448*t) by unfold targetSource; ring,
      shortcutIterate_add_pow,show shortcutStep^[1] 4408057855=6612086783 by decide,
      show shortcutSlope 1 4408057855=3 by decide]

/-- Exact sizes of the replacement arms against the physical target. -/
theorem cheap_residual_prices (t : ℕ) :
    512*cheapLower t+478=3*target t ∧ 243*alternateSource t+259=16*target t := by
  unfold cheapLower alternateSource target
  omega

theorem cheap_residual_sizes (t : ℕ) :
    0< cheapLower t ∧ 0< alternateSource t ∧
    170*cheapLower t< target t ∧ 15*alternateSource t< target t := by
  unfold cheapLower alternateSource target
  omega


/-- Transport from the two physical arms to the small pair needs only
ordinary shortcuts. The row-189 source represents the left physical arm. -/
theorem callback_iff_cheap_pair {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (target t) ↔ P (9*target t-1)) ↔ (P (cheapLower t) ↔ P (alternateSource t)) := by
  have lo : P (target t) ↔ P (alternateSource t) := by
    have a := label_iterate inv 6 (target t)
    have c := label_iterate inv 1 (targetSource t)
    have d := label_iterate inv 9 (alternateSource t)
    rw [←lower_merger t,alternate_meets_source] at a
    rw [alternate_source_orbit] at d
    exact (a.trans c.symm).trans d.symm
  have hi : P (9*target t-1) ↔ P (cheapLower t) := by
    have a := label_iterate inv 14 (9*target t-1)
    rw [(upper_endpoints t).1] at a
    have b := label_iterate inv 6 (terminal t)
    have c := label_iterate inv 11 (cheapLower t)
    rw [cheap_lower_meeting] at c
    exact (a.trans b).trans c.symm
  exact (iff_congr lo hi).trans ⟨Iff.symm,Iff.symm⟩

/-- Each original callback is one binary gap of four, on the explicit
single cofactor, at heights nine and thirteen. -/
theorem callback_iff_physical_four_gap {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (target t) ↔ P (9*target t-1)) ↔
      (P (2^9*twinCofactor t-1) ↔ P (2^13*twinCofactor t-1)) := by
  have source := label_iterate inv 9 (alternateSource t)
  rw [alternate_source_orbit] at source
  obtain ⟨lo,_,hi⟩ := residual_shapes t
  rw [←lo,←hi]
  exact (callback_iff_cheap_pair inv t).trans (iff_congr Iff.rfl source)

/-- The global two-way gap of four specializes at the exact price-free
index of this progression. -/
theorem callback_of_binary_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (four : EvenFourTowerGap.BinaryFour P) (t : ℕ) : P (target t) ↔ P (9*target t-1) := by
  apply (callback_iff_physical_four_gap inv t).mpr
  have pos : 0 < twinCofactor t := by unfold twinCofactor; omega
  have h := four (128*twinCofactor t) (by omega)
  norm_num [←Nat.mul_assoc] at h ⊢
  exact h

#print axioms cheap_residual_sizes
#print axioms callback_iff_cheap_pair
#print axioms callback_iff_physical_four_gap
#print axioms callback_of_binary_four

end CollatzConjecture.FailedCofactorAlternatePurchase
