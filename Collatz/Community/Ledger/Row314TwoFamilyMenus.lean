import Collatz.Community.Ledger.Row314TwoFamilyPrice

namespace CollatzConjecture.Row314TwoFamilyMenus
open ThreeRow224Price (Live)
open Row314TwoFamilyPrice (weight)
theorem at_off {R S A X : ℕ → Prop} {G : ℕ → ℕ} {L b : ℕ} (off : b%4608≠946) :
    weight R S A X G L b=Row314FlexiblePrice.weight S A X G L b := by
  by_cases act : Live b ∧ b%288=82
  · simp only [weight,Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 act.1 act.2,
      Row314TwoFamilyPrice.off_six G off]
  simp only [weight,Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_protected act]
theorem cheap {R S A X : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ) (called : ∀ b, Row314FootCallerCheap.Called b → A b) :
    Row314CheapFlex.Menu (weight R S A X G L) := by
  constructor
  intro b c one bl hit cl five nr size
  rw [at_off (b:=b) (by omega),at_off (b:=c) (by omega)]
  exact (Row314CheapFlex.flexible_menu G L called).buy b c one bl hit cl five nr size
theorem interior {R S A X : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ)
    (closed : ∀ b c, S b → Row314ConditionalInterior.Transition b c → S c)
    (included : ∀ b, Row314JointInterior.Donors b → A b) :
    Row314ConditionalInterior.Menu S (weight R S A X G L) := by
  have old := Row314FlexibleLowerMenus.interior (G:=G) (X:=X) (L:=L) closed included
  constructor
  · intro b c on edge caller lb lc d foot res less
    have own : b%576=82 := by rcases caller with k|k <;> omega
    have hc := edge.1
    rw [at_off (b:=c) (by omega),at_off (b:=b) (by omega)]
    exact old.smaller_one b c on edge caller lb lc d foot res less
  · intro b c on caller lb lc d row nr no6 no1 less
    have own : b%576=82 := by rcases caller with k|k <;> omega
    rw [at_off (b:=c) no6,at_off (b:=b) (by omega)]
    exact old.bounded_other b c on caller lb lc d row nr no6 no1 less
end CollatzConjecture.Row314TwoFamilyMenus
