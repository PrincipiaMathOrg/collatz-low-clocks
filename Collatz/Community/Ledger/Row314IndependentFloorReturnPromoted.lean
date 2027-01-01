import Collatz.Community.Ledger.Row314IndependentFloorReturn
import Collatz.Community.Ledger.Row314MiddleRaise

namespace CollatzConjecture.Row314IndependentFloorReturnPromoted

open Row314CommonRank (Paid parent)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (value)
open Row314IndependentFloorReturn (B C hB hC source_fee receiver_fee returns)
open private B_address C_address source_donor receiver_donor live fee from Collatz.Community.Ledger.Row314IndependentFloorReturn

set_option maxRecDepth 20000

theorem paid_at_promoted_weight {E : ℕ → Prop} {L : ℕ} (v : ℕ) :
    Paid (Row314MiddleRaise.weight E L) (hB v) := by
  have cLive : Live (value C v) := by
    rw [C_address]
    exact live (by unfold hC; omega)
  have bLive : Live (value B v) := by
    rw [B_address]
    exact live (by unfold hB; omega)
  have cOff : ¬Row314MiddleRaise.Promoted E (value C v) :=
    fun hit => hit.2.2.2.1 (Or.inl (receiver_donor v))
  have bOff : ¬Row314MiddleRaise.Promoted E (value B v) :=
    fun hit => hit.2.2.2.1 (Or.inl (source_donor v))
  have smaller : Row314MiddleRaise.weight E L (value C v) <
      Row314MiddleRaise.weight E L (value B v) := by
    rw [Row314MiddleRaise.weight_eq cOff L, Row314MiddleRaise.weight_eq bOff L]
    change ThreeRow314Price.weight L fee _ (value C v) <
      ThreeRow314Price.weight L fee _ (value B v)
    rw [ThreeRow314Price.at_open314 cLive (by simp only [C, value]; omega),
      ThreeRow314Price.at_open314 bLive (by simp only [B, value]; omega),
      source_fee, receiver_fee]
    simp only [B, C, value]
    omega
  refine Or.inr (Or.inr (Or.inl ⟨value C v,
    by simp only [C, value]; omega, by simp only [C, value]; omega, ?_, ?_, ?_⟩))
  · rw [← B_address]
    exact smaller
  · rw [← B_address]
    exact ⟨24,0,(returns v).1⟩
  · rw [← B_address]
    exact ⟨24,0,(returns v).2⟩

end CollatzConjecture.Row314IndependentFloorReturnPromoted
