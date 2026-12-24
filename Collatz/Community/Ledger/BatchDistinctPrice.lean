import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.BatchDistinctHelpers
namespace CollatzConjecture.BatchDistinctPrice
open TriplingNineStackedThree
open private off_price cap from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
set_option exponentiation.threshold 2048
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem stockFloor (c : ℕ) : c≤ThreeRow303Closed.weight c := by
  classical
  by_cases bot : Bottom c
  · exact floor_old bot
  have wp (i : ℕ) : 0<TriplingNineStackedThree.weight i := by
    unfold TriplingNineStackedThree.weight
    split <;> decide
  have r : c≤rank c := by
    delta rank
    split
    · exact Nat.le_mul_of_pos_left _ (wp _)
    · exact (Nat.le_mul_of_pos_left _ (by decide : 0<152)).trans (Nat.le_mul_of_pos_left _ (wp _))
  have f : 0<ThreeLowPairRank.factor ThreeRow303Closed.budget c := by
    delta ThreeLowPairRank.factor
    split_ifs <;> decide
  change c≤ThreeLowPairRank.factor ThreeRow303Closed.budget c*ThreeHeightSixRank.W c
  rw [off_price _ bot]
  exact (r.trans (Nat.le_mul_of_pos_left _ (by decide : 0<cap))).trans (Nat.le_mul_of_pos_left _ f)

abbrev K := Row314CostedPointed.K
noncomputable abbrev W := Row314BatchPointed.weight
noncomputable abbrev Discounted := Row314BatchPointed.Discounted
noncomputable local instance : DecidablePred Discounted := fun _=>Classical.propDecidable _
private abbrev C := Row314TariffBottom.ceiling Row314FootRank.high
private abbrev L := ThreeRow224Closed.scale

theorem tariff (c : ℕ) : (if Discounted c then 1 else K)*c≤W c := by
  classical
  have kp : 0<K := by decide
  have cp : 0<C := by decide
  have lp : 0<L := by decide
  have left (n : ℕ) (hn : 0<n) : K≤K*n := Nat.le_mul_of_pos_right _ hn
  have cf : K≤K*C := left _ cp
  have maxFee : (if Discounted c then 1 else K)≤K := by split_ifs <;> omega
  change _ ≤ ThreeRow224Price.W _ ((K*C)*L^4) c
  delta ThreeRow224Price.W
  by_cases live : ThreeRow224Price.Live c
  · rw [ite_eq_left live]
    apply Nat.mul_le_mul_right
    delta ThreeRow314Price.coefficient
    by_cases row : c%288=82
    · rw [ite_eq_left row]
      delta Row314OwnTwoLift.subsetFee
      by_cases disc : Discounted c
      · simp only [ite_eq_left disc,le_refl]
      · simpa only [ite_eq_right disc] using left _ (positive c)
    · rw [ite_eq_right row]
      exact maxFee.trans (cf.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp)))
  · rw [ite_eq_right live]
    exact Nat.mul_le_mul (maxFee.trans (cf.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp)))) (stockFloor c)

theorem floor (c : ℕ) : c≤W c := by
  have pos : 0<(if Discounted c then 1 else K) := by classical split_ifs <;> decide
  exact (Nat.le_mul_of_pos_left c pos).trans (tariff c)

theorem cheap_split {c b : ℕ} (lt : W c<W b) :
    (c%576=82 ∧ c%147456≠65170 ∧ c<W b) ∨ K*c<W b := by
  classical
  by_cases hit : Discounted c
  · exact Or.inl ⟨hit.1.1,hit.1.2,(floor c).trans_lt lt⟩
  · exact Or.inr ((by simpa [hit] using tariff c : K*c≤W c).trans_lt lt)

theorem bounded {b x y : ℕ} (u : BatchDistinctHelpers.Uniform shortcutStep W b x y) :
    ∃ p : (BatchDistinctHelpers.graph shortcutStep W b).Walk (.inl x) (.inl y), p.IsPath ∧
      (BatchDistinctHelpers.helpers shortcutStep W b p).Nodup ∧
      (BatchDistinctHelpers.helpers shortcutStep W b p).length≤Fintype.card (BatchDistinctHelpers.Idx W b) ∧
      Fintype.card (BatchDistinctHelpers.Idx W b)≤BatchDistinctHelpers.limit W b :=
  BatchDistinctHelpers.bounded shortcutStep W b
    ((BatchDistinctHelpers.uniform_iff shortcutStep W b (fun c _ _=>floor c) x y).mp u)
#print axioms stockFloor
#print axioms tariff
#print axioms cheap_split
#print axioms bounded
end CollatzConjecture.BatchDistinctPrice
