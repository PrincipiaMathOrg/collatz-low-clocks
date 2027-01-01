import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314ConditionalInteriorPaid
import Collatz.Community.Ledger.Row314CarryDirectPlus
import Collatz.Community.Ledger.Row314CarryVirtual

namespace CollatzConjecture.Row314FlexibleLowerMenus
open ThreeRow224Price (Live)
open Row314FootRank (low)
open private source from Collatz.Community.Ledger.Row314FootInterior
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

theorem direct_one {b : ℕ} (h : Row314RepriceLower.DirectImages b) : b%576=82 := by
  cases h <;> omega

theorem non_one (S A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) {b : ℕ} (live : Live b) (off : b%576≠82) :
    Row314FlexiblePrice.weight S A X G L b = Row314StratifiedPrice.weight A X G L b := by
  by_cases row : b%288=82
  · rw [Row314FlexiblePrice.weight,Row314TariffBottom.weight,Row314StratifiedPrice.weight,
      ThreeRow314Price.at_open314 live row,ThreeRow314Price.at_open314 live row,
      Row314FlexiblePrice.at_not_one G off]
  · have no : ¬(Live b ∧ b%288=82) := fun h => row h.2
    rw [Row314FlexiblePrice.weight,Row314TariffBottom.weight,Row314StratifiedPrice.weight,
      ThreeRow314Price.at_protected no,ThreeRow314Price.at_protected no]
    rfl

theorem direct {S A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ}
    (protect : ∀ b, Row314RepriceLower.DirectImages b → S b) :
    Row314RepriceLower.Menu A X G L (Row314FlexiblePrice.weight S A X G L) := by
  refine ⟨fun _ => non_one S A X G L,?_⟩
  intro b live hit
  have own := direct_one hit
  rw [Row314FlexiblePrice.weight,Row314TariffBottom.weight,Row314StratifiedPrice.weight,
      ThreeRow314Price.at_open314 live (by omega),ThreeRow314Price.at_open314 live (by omega),
      Row314FlexiblePrice.at_low G own (protect b hit),Row314StratifiedPrice.at_noncomp5 G (by omega)]
  exact Nat.mul_le_mul_right _ (source own)

theorem interior {S A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ}
    (closed : ∀ b c, S b → Row314ConditionalInterior.Transition b c → S c)
    (included : ∀ b, Row314JointInterior.Donors b → A b) :
    Row314ConditionalInterior.Menu S (Row314FlexiblePrice.weight S A X G L) := by
  constructor
  · intro b c on edge caller liveB liveC _ _ _ less
    have own : b%576=82 := by rcases caller with k|k <;> omega
    have helper := edge.1
    rw [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 liveC (by omega),
      ThreeRow314Price.at_open314 liveB (by omega),Row314FlexiblePrice.at_low G own on,
      Row314FlexiblePrice.at_low G helper (closed _ _ on edge)]
    exact Nat.mul_lt_mul_of_pos_left less (by decide)
  · intro b c on caller liveB liveC donor row no no6 no1 smaller
    classical
    have own : b%576=82 := by rcases caller with k|k <;> omega
    have cOne : Row314StratifiedPrice.price A X G c=1 := by
      by_cases five : c%2304=2098
      · exact Row314StratifiedPrice.of_A G five no (included _ donor)
      rw [Row314StratifiedPrice.at_noncomp5 G five,Row314FootRank.price,if_neg no,if_neg no6,if_neg no1]
    rw [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 liveC row,
      ThreeRow314Price.at_open314 liveB (by omega),Row314FlexiblePrice.at_not_one G no1,cOne,
      Nat.one_mul,Row314FlexiblePrice.at_low G own on]
    exact smaller

#print axioms direct
#print axioms interior
end CollatzConjecture.Row314FlexibleLowerMenus
