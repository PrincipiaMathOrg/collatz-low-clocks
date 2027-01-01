import Collatz.Community.Ledger.Row314MiddleRaise
namespace CollatzConjecture.Row314MiddleRaise
open Row314TariffBottom (parent)
open Row314StratifiedPrice (highCharge middleCharge)
open ThreeRow224Price (Live)
set_option exponentiation.threshold 2048

def gain : ℕ := 2^567

theorem weight_cases (E : ℕ → Prop) (L b : ℕ) :
    weight E L b=Row314TwoFamilyIndependentFootprints.weight L b ∨
    weight E L b=gain*Row314TwoFamilyIndependentFootprints.weight L b := by
  classical
  by_cases active : Live b ∧ b%288=82
  · by_cases hit : Promoted E b
    · apply Or.inr
      simp only [weight,Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,
        Row314TariffBottom.weight,ThreeRow314Price.at_open314 active.1 active.2,on hit,←Nat.mul_assoc]
      change highCharge*b=gain*old b*b
      rw [old_middle hit]
      rfl
    exact Or.inl (weight_eq hit L)
  left
  simp only [weight,Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,
    Row314TariffBottom.weight,ThreeRow314Price.at_protected active]

theorem paid_at_raised {E : ℕ → Prop} {L h : ℕ}
    (raised : Row314TwoFamilyIndependentFootprints.weight L (parent h)<weight E L (parent h))
    (oldPaid : Row314CommonRank.Paid (Row314TwoFamilyIndependentFootprints.weight L) h) :
    Row314CommonRank.Paid (weight E L) h := by
  apply Row314GradedTransport.paid_of_order _ oldPaid
  intro c lt
  rcases weight_cases E L (parent h) with e|e
  · omega
  rw [e]
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left lt (by decide : 0<gain))
  rcases weight_cases E L c with e|e
  · rw [e]
    exact Nat.le_mul_of_pos_left _ (by decide : 0<gain)
  exact e.le

theorem paid_below_first {E : ℕ → Prop} {L h : ℕ}
    (small : Row314TwoFamilyIndependentFootprints.weight L (parent h) ≤ middleCharge*2098)
    (oldPaid : Row314CommonRank.Paid (Row314TwoFamilyIndependentFootprints.weight L) h) :
    Row314CommonRank.Paid (weight E L) h := by
  apply Row314GradedTransport.paid_of_order _ oldPaid
  intro c lt
  apply lt_of_lt_of_le _ (weight_le E L (parent h))
  by_cases active : Live c ∧ c%288=82
  · have fixed : ¬Promoted E c := by
      intro hit
      have cost := lt.trans_le small
      change ThreeRow314Price.weight L old Row314StratifiedPrice.ceiling c < _ at cost
      rw [ThreeRow314Price.at_open314 active.1 active.2,old_middle hit] at cost
      have min : 2098≤c := by have := hit.1; omega
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left middleCharge min)) cost
    rwa [weight_eq fixed L]
  simpa only [weight,Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,
    Row314TariffBottom.weight,ThreeRow314Price.at_protected active] using lt

#print axioms paid_at_raised
#print axioms paid_below_first
end CollatzConjecture.Row314MiddleRaise
