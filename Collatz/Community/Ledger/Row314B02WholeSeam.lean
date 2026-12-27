import Collatz.Community.Ledger.Row314B02HighUnmarked
import Collatz.Community.Ledger.Row314B02EvenWallet49
import Collatz.Community.Ledger.Row314B02OddOriginal
import Collatz.Community.Ledger.Row314BatchSiblingCircuits

namespace CollatzConjecture.Row314B02WholeSeam

open Row314B02HeightSeam (seam b02)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open private Extra Discounted stock from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
set_option autoImplicit false

theorem price (j : ℕ) : old (seam j) = L*seam j :=
  Row314B02HeightSeam.retained j (Row314B02HighUnmarked.seam j Extra)

/-- All B02 buyers above the 15th binary threshold have at least the retained low tariff. -/
theorem high_price {k : ℕ} (hh : 32768 ∣ 210+729*k) : L*b02 k ≤ old (b02 k) := by
  classical
  have keep : ¬Discounted (b02 k) := Row314B02HighUnmarked.high hh Extra
  have actual : old (b02 k) = K*stock (b02 k) := Row314CostlyTerminalLift.at_retained keep
  have rate : 2^30 * b02 k ≤ stock (b02 k) :=
    oneLower _ (by unfold b02; omega)
  calc
    L*b02 k = K*(2^30*b02 k) := Nat.mul_assoc _ _ _
    _ ≤ K*stock (b02 k) := Nat.mul_le_mul_left K rate
    _ = old (b02 k) := actual.symm

/-- The price condition for every cofactor follows from its original issuer guard. -/
theorem original (j : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (below : Below old P (seam j)) : Q P (seam j) := by
  have clear : ¬Discounted (seam j) := Row314B02HighUnmarked.seam j Extra
  by_cases e : j%2=0
  · obtain ⟨u,rfl⟩ : ∃ u, j=2*u := ⟨j/2,by omega⟩
    exact Row314B02EvenWallet49.original u inv clear below
  · obtain ⟨u,rfl⟩ : ∃ u, j=1+2*u := ⟨j/2,by omega⟩
    exact Row314B02OddOriginal.original u inv clear below

#print axioms price
#print axioms high_price
#print axioms original
end CollatzConjecture.Row314B02WholeSeam
