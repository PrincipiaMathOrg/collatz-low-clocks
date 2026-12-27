import Collatz.Community.Ledger.Row314IndependentMiddleRay
import Collatz.Community.Ledger.Row314MiddleRaise

namespace CollatzConjecture.Row314IndependentMiddleRayPromoted

open Row314CommonRank (Paid parent)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (value)
open Row314IndependentMiddleRay (B C hB hC oldFee oldWeight size caller_exact_fee)
open private B_address C_address guard live donor_fee low_meets high_meets from Collatz.Community.Ledger.Row314IndependentMiddleRay

set_option maxRecDepth 20000

theorem paid_at_promoted_weight {E : ℕ → Prop} {L : ℕ} (v : ℕ) :
    Paid (Row314MiddleRaise.weight E L) (hB v) := by
  have cLive : Live (value C v) := by
    rw [C_address]
    exact live (guard (Or.inl (by unfold hC; omega)))
  have bLive : Live (value B v) := by
    rw [B_address]
    exact live (guard (Or.inr (by unfold hB; omega)))
  have pos : 0 < value C v := by simp only [C, value]; omega
  have unit : value C v % 9 = 1 := by simp only [C, value]; omega
  have cOff : ¬Row314MiddleRaise.Promoted E (value C v) := by
    intro hit
    have five := hit.1
    simp only [C, value] at five
    omega
  have oldSmaller : oldWeight L (value C v) < oldWeight L (value B v) := by
    change ThreeRow314Price.weight L oldFee _ (value C v) <
      ThreeRow314Price.weight L oldFee _ (value B v)
    rw [ThreeRow314Price.at_open314 cLive (by simp only [C, value]; omega),
      ThreeRow314Price.at_open314 bLive (by simp only [B, value]; omega),
      donor_fee, caller_exact_fee]
    calc
      (2 : ℕ)^30 * value C v ≤ 2^30 * (51 * value B v) :=
        Nat.mul_le_mul_left _ (size v)
      _ = (2^30 * 51) * value B v := by rw [← Nat.mul_assoc]
      _ < 2^65 * value B v :=
        Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by simp only [B, value]; omega)
  have smaller : Row314MiddleRaise.weight E L (value C v) <
      Row314MiddleRaise.weight E L (value B v) := by
    rw [Row314MiddleRaise.weight_eq cOff L]
    exact oldSmaller.trans_le (Row314MiddleRaise.weight_le E L _)
  refine Or.inr (Or.inr (Or.inl ⟨value C v, pos, unit, ?_, ?_, ?_⟩))
  · rw [← B_address]
    exact smaller
  · rw [← B_address]
    exact low_meets v
  · rw [← B_address]
    exact high_meets v

end CollatzConjecture.Row314IndependentMiddleRayPromoted
