import Collatz.Community.Ledger.SingleBottomPrice

namespace CollatzConjecture.OneBottomPurchase24
open Finset TriplingNineStackedThree EvenCoverActualParent
open OneBottomTransport (d G)

def hit24 (q : ℕ) : Prop :=
  OneBottomTransport.check 17 (q % 2^17) = true

instance (q : ℕ) : Decidable (hit24 q) := by
  unfold hit24
  infer_instance

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B q : ℕ}
    (hit : hit24 q) (fee : 81000 * G q < W B)
    (outer : TriplingAgreementBelowWith W P B) :
    P (d q) ↔ P (9*d q-1) := by
  apply (OneBottomTransport.comparison (h := 17) inv hit rfl).mpr
  apply outer _ (by unfold G; omega) (by unfold G; omega)
  rwa [SingleBottomPrice.bottom_price]

def frontier (B : ℕ) :=
  (SingleBottomPrice.frontier B).filter fun e =>
    ¬(e % 3456 = 298 ∧ hit24 (e / 3456) ∧ 81000 * G (e / 3456) < W B)

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9*n-1))) ↔
    (∀ B, Bottom B → TriplingAgreementBelowWith W P B →
      ∀ e ∈ frontier B, P e ↔ P (9*e-1)) := by
  constructor
  · intro all B bot outer e mem
    exact (SingleBottomPrice.criterion inv).mp all B bot outer e (mem_filter.mp mem).1
  intro all
  apply (SingleBottomPrice.criterion inv).mpr
  intro B bot outer e mem
  by_cases found : e % 3456 = 298 ∧ hit24 (e / 3456) ∧ 81000 * G (e / 3456) < W B
  · have form : e = d (e / 3456) := by unfold d; omega
    exact form ▸ pay inv found.2.1 found.2.2 outer
  · exact all B bot outer e (mem_filter.mpr ⟨mem, found⟩)

theorem count {B : ℕ} (large : WholeParentPowerBlocks.cutoff ≤
    196609 * ScaledOuterTrajectories.top B) :
    (frontier B).card^20 ≤ WholeParentPowerBlocks.constant *
      (196609 * ScaledOuterTrajectories.top B)^19 :=
  (Nat.pow_le_pow_left (card_filter_le ..) 20).trans (SingleBottomPrice.count large)

#print axioms pay
#print axioms criterion
#print axioms count
end CollatzConjecture.OneBottomPurchase24
