import Collatz.Community.Ledger.Row314FloorPrimePromotion
import Collatz.Community.Ledger.Row314MiddleCrossed2533
import Collatz.Community.Ledger.Row314MiddleFull19

namespace CollatzConjecture.Row314RetainedRankCycle
open Row314Floor127PromotionAudit (buyer caller buyer_chart caller_chart)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314MiddleFootprints (Allowed)
open Row314FloorPrimePromotion (rank)

/-- The literal 127 caller is smaller than its 226 buyer. -/
theorem physical_order (t : ℕ) : caller t < buyer t ∧ buyer t < 2 * caller t := by
  rw [buyer_chart, caller_chart]
  omega

/-- Keeping the original 226 comparison excludes its reverse on the same pair. -/
theorem no_two_edges (W : ℕ → ℕ) (t : ℕ) :
    ¬ (W (caller t) < W (buyer t) ∧ W (buyer t) < W (caller t)) :=
  fun ⟨forward, reverse⟩ => (Nat.lt_asymm forward) reverse

/-- A smaller helper for the retained caller must differ from the 226 buyer. -/
theorem helper_ne_buyer {W : ℕ → ℕ} {t c : ℕ}
    (forward : W (caller t) < W (buyer t)) (helper : W c < W (caller t)) : c ≠ buyer t := by
  rintro rfl
  exact no_two_edges W t ⟨forward, helper⟩

/-- With the Shield buyer's fee fixed at 2^30, the original edge gives
    the strict lower bound on the caller's integer fee. -/
theorem fee_forward_iff (t F : ℕ) :
    2^30 * buyer t / caller t < F ↔ 2^30 * buyer t < F * caller t := by
  apply Nat.div_lt_iff_lt_mul
  rw [caller_chart]
  omega

theorem no_two_fees (t F : ℕ) :
    ¬ (2^30 * buyer t / caller t < F ∧ F * caller t < 2^30 * buyer t) :=
  fun ⟨forward, reverse⟩ => (Nat.lt_asymm ((fee_forward_iff t F).mp forward)) reverse

/-- On the actual successor rank a Shield 226 buyer retains fee 2^30,
    while its literal 127 comparison retains fee 1. -/
theorem shield_weights {t : ℕ} (shell : Shield (buyer t)) (L : ℕ) :
    rank L (caller t) = caller t ∧ rank L (buyer t) = 2^30 * buyer t := by
  have foot := Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shell)
  have notOld : ¬Row314MiddleRaise.Promoted Allowed (caller t) :=
    fun hit => hit.2.2.2.1 (Row314Floor127PromotionAudit.previous_floor foot)
  have notNew := (Row314FloorPrime226.floor'_and_not_promoted'_of_shield (E:=Allowed) shell).2
  constructor
  · calc
      rank L (caller t) = Row314TwoFamilyIndependentFootprints.weight L (caller t) :=
        Row314FloorPrimePromotion.weight_eq notNew L
      _ = Row314MiddleFootprints.weight L (caller t) :=
        (Row314MiddleRaise.weight_eq notOld L).symm
      _ = caller t := Row314Floor127PromotionAudit.old_weight foot L
  · have one : buyer t % 576 = 82 := by rw [buyer_chart]; omega
    have row : buyer t % 288 = 82 := by omega
    have notFive : buyer t % 2304 ≠ 2098 := by omega
    have live := Row314MiddleFull19.live_one one
    have fee := Row314MiddleCrossed2533.helper_fee one shell
    rw [Row314MiddleRaise.non_five notFive] at fee
    change ThreeRow314Price.weight L (Row314FloorPrimePromotion.price' Allowed) _ (buyer t) = _
    rw [ThreeRow314Price.at_open314 live row, Row314FloorPrimePromotion.non_five notFive]
    change Row314MiddleRaise.old (buyer t) * buyer t = 2^30 * buyer t
    exact congrArg (fun n : ℕ => n * buyer t) fee

/-- The actual source226 comparison has the original direction. -/
theorem source226_edge {t : ℕ} (shell : Shield (buyer t)) (L : ℕ) :
    rank L (caller t) < rank L (buyer t) := by
  obtain ⟨target, source⟩ := shield_weights shell L
  rw [target, source]
  exact (physical_order t).1.trans_le (Nat.le_mul_of_pos_left _ (by decide))

theorem successor_no_reverse {t : ℕ} (shell : Shield (buyer t)) (L : ℕ) :
    ¬ rank L (buyer t) < rank L (caller t) :=
  Nat.lt_asymm (source226_edge shell L)

#print axioms physical_order
#print axioms no_two_edges
#print axioms helper_ne_buyer
#print axioms fee_forward_iff
#print axioms no_two_fees
#print axioms shield_weights
#print axioms source226_edge
#print axioms successor_no_reverse
end CollatzConjecture.Row314RetainedRankCycle
