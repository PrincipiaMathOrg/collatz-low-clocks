import Collatz.Community.Ledger.Row314CarrySixCatalog
namespace CollatzConjecture.Row314PartialSix
def Before (K : ℕ → Prop) (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  K b ∧ TriplingAgreementBelowWith W P b
def Order (K : ℕ → Prop) (V W : ℕ → ℕ) : Prop :=
  ∀ b c, Row314CarrySix.Edge b c → ThreeRow224Price.Live b → K b → V c<V b → W c<W b
end CollatzConjecture.Row314PartialSix
