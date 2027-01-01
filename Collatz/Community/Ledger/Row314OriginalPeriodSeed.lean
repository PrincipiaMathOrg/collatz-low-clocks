import Collatz.Community.Ledger.Axis36ReturnPrice
import Collatz.Community.Ledger.Row314ShieldOwnPeriod

namespace CollatzConjecture.Row314OriginalPeriodSeed

open Row314CommonRank (parent Paid Below)
open Axis36ShortReturn (Unmarked)
open Row314ShieldPeriodData (ownP ownCut)
open Row314CrossedFloorBatchCriterion (weight)
open Row314TwoFamilyIndependentPointed (fee)
open Row314PositiveSeedNeighborhoods (Ready)
open Row314SeedLapDescent (helper buyer)
open ThreeLowPairRank (Q)
open private actual_even from Collatz.Community.Ledger.Axis36ShortReturn
open private rate bounds Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private forms from Collatz.Community.Ledger.Row314SeedLapDescent
open private loop_of_cycle from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods
set_option autoImplicit false

theorem same_fee_cheaper {c b : ℕ} (hc : c % 576 = 82) (hb : b % 576 = 82)
    (same : fee c = fee b) (unmarked : Unmarked b) (smaller : c < b) :
    weight c < weight b := by
  have ub : ¬ Discounted b := unmarked
  have le : rate c ≤ rate b := by
    classical
    by_cases dc : Discounted c
    · have one : rate c = 1 := by simp [rate, Row314OwnTwoLift.subsetFee, dc]
      rw [one]
      exact (bounds b).1
    · simp only [rate, Row314OwnTwoLift.subsetFee, if_neg dc, if_neg ub, same, le_refl]
  rw [actual_even hc, actual_even hb]
  exact (Nat.mul_le_mul_right c le).trans_lt
    (Nat.mul_lt_mul_of_pos_left smaller (bounds b).1)

theorem period_price (a z : ℕ) (ha : a % 576 = 82) (pos : 0 < z)
    (unmarked : Unmarked (a + 4*(ownP*z))) :
    weight (a + 3*(ownP*z)) < weight (a + 4*(ownP*z)) := by
  let c := a + 3*(ownP*z)
  have mp : ownP % 576 = 0 := by decide +kernel
  have hc : c % 576 = 82 := by simp [c, Nat.add_mod, Nat.mul_mod, ha, mp]
  have hb : (a + 4*(ownP*z)) % 576 = 82 := by simp [Nat.add_mod, Nat.mul_mod, ha, mp]
  have pp : 0 < ownP := by decide +kernel
  have pz : 0 < ownP*z := Nat.mul_pos pp pos
  have le : ownP ≤ ownP*z := Nat.le_mul_of_pos_right _ pos
  have large : ownCut ≤ c := (by decide +kernel : ownCut ≤ ownP).trans (by dsimp [c]; omega)
  have eq : a + 4*(ownP*z) = c + ownP*z := by dsimp [c]; ring
  exact same_fee_cheaper hc hb (by rw [eq]; exact (Row314ShieldOwnPeriod.original c z hc large).symm)
    unmarked (by change a + 3*(ownP*z) < a + 4*(ownP*z); omega)

def periodIndex := 2 * (2^58 * 3^34)
theorem scale (j t : ℕ) : 288*2^j*(periodIndex*t) = ownP*(2^j*t) := by
  have eq : 288*periodIndex = ownP := by decide +kernel
  rw [← eq]; ring

theorem punctured {a j t : ℕ} (even : a % 2 = 0) (ready : Ready a j) (pos : 0 < t)
    (unmarked : Unmarked (parent (buyer a j 1 (periodIndex*t)))) :
    Paid weight (buyer a j 1 (periodIndex*t)) := by
  apply Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2) 1 (periodIndex*t) weight
  have hc : parent a % 576 = 82 := by
    obtain ⟨s,hs⟩ : ∃ s, a = 2*s := ⟨a/2, by omega⟩
    rw [hs]; unfold parent; omega
  have endpoints := forms a j 1 (periodIndex*t)
  simp only [endpoints.2, pow_one, scale] at unmarked
  simp only [endpoints.1, endpoints.2, pow_one, scale]
  exact period_price _ _ hc (Nat.mul_pos (by positivity) pos) unmarked

theorem whole {a j t : ℕ} (even : a % 2 = 0) (ready : Ready a j)
    (unmarked : Unmarked (parent (buyer a j 1 (periodIndex*t)))) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (parent (buyer a j 1 (periodIndex*t)))) :
    Q P (parent (buyer a j 1 (periodIndex*t))) := by
  rcases Nat.eq_zero_or_pos t with z|pos
  · subst t
    simpa [buyer] using Row314PositiveSeedNeighborhoods.centre ready inv
  · exact Row314CommonRank.pay inv (punctured even ready pos unmarked) below

#print axioms same_fee_cheaper
#print axioms period_price
#print axioms scale
#print axioms punctured
#print axioms whole
end CollatzConjecture.Row314OriginalPeriodSeed
