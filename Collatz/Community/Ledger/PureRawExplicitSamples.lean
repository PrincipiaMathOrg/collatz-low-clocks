import Collatz.Community.Ledger.PureRawInverseExplicitPhase

namespace CollatzConjecture.PureRawExplicitSamples
open Function TriplingNineStackedThree PureRawInverseComposition PureRawInverseExplicitPhase

set_option exponentiation.threshold 20000
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

def early : Block := ⟨34,23,8702611188,1429941436036,true⟩
def word : List Block := [early]

private theorem wordValid (b : Block) (h : b ∈ word) : Valid b := by
  have eq : b=early := by simpa only [word,List.mem_singleton] using h
  rw [eq]
  constructor <;> decide +kernel

private theorem phaseOfModularPower (exponent modulus target : ℕ)
    (h : Nat.powMod 2 exponent modulus = target % modulus) :
    Nat.ModEq modulus ((2 : ℕ)^exponent) target := by
  simpa only [Nat.ModEq, Nat.powMod_def] using h

private theorem phase : Nat.ModEq (9*scale word)
    ((2:ℕ)^(812+totalClock word+66*579455642)) (deficit word+244*scale word) := by
  have modular : Nat.powMod 2 (812+totalClock word+66*579455642) (9*scale word)=
      (deficit word+244*scale word)%(9*scale word) := by decide +kernel
  exact phaseOfModularPower (812+totalClock word+66*579455642) (9*scale word)
    (deficit word+244*scale word) modular

/-- The earlier retained single-block sample pays with 5*C<B and both raw
donor clocks 34, at the explicit first grade and on its full phase. -/
theorem earlyPurchases (v : ℕ) : ∃ C : ℕ,
    let t := 579455642+94143178827*v
    let B := 2^(812+66*t)-12
    C%576=244 ∧ 5*C<B ∧ Paired 34 C B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  have initial : 579455642 < scale word := by decide +kernel
  have enough : 2 ≤ weightPower word := by decide +kernel
  have dyadic : 64 ∣ deficit word+244*scale word := by decide +kernel
  have bound : deficit word+244*scale word ≤ 2^(812+totalClock word) := by decide +kernel
  have slope : 5 * 2 ^ totalClock word ≤ scale word := by decide +kernel
  have offset : 12*2^totalClock word<deficit word := by decide +kernel
  have result := purchases word wordValid 579455642 5 initial enough dyadic phase bound (by decide) slope offset v
  simpa only [show scale word=94143178827 by decide,show totalClock word=34 by decide] using result

#print axioms earlyPurchases
end CollatzConjecture.PureRawExplicitSamples
