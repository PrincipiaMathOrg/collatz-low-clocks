import Collatz.Community.Ledger.Row314RayWord
import Collatz.Community.Ledger.Original54HeightOneRank
import Collatz.Community.Ledger.FifthBatchPhysical
import Collatz.Community.Ledger.DirectFortyReceipts

/-! Original-price purchases for the two ray-40 returns of @kelvinleung
and @tcejvan19. We import DirectFortyReceipts for both 33-step contacts
and the original buyer's actual price. The stock bound adapts the earlier
Row314GlobalLinearPrice.upper_price calculation before the multiplier K. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

namespace CollatzConjecture.Row314Word

open DirectFortyReceipts (buyer helper tOf)
open DirectInteriorWalletPrice (Mark)
open FifthBatchPhysical (cost stock)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048

/-- The return gain pays the terminal's stock bound under the original ray 40 budget. -/
theorem affordable_of_cap {v d g e : ℕ} (bound : g * d ≤ helper v)
    (cap : (2 : ℕ)^e ≤ 2^30 * (5387 * g)) (pr : stock d ≤ 2^e * d)
    (extra : ℕ → Prop) : cost extra d < cost extra (buyer (tOf v)) := by
  classical
  have margin := (DirectFortyReceipts.physical v).2.2
  have kp : 0 < Row314CostedPointed.K := Nat.succ_pos _
  have terminal : cost extra d ≤ Row314CostedPointed.K * (2^e * d) := by
    by_cases marked : Mark extra d
    · rw [show cost extra d = d from Row314CostlyTerminalLift.at_discount marked]
      exact Nat.le_trans (Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide : 0 < (2 : ℕ))))
        (Nat.le_mul_of_pos_left _ kp)
    · rw [show cost extra d = Row314CostedPointed.K * stock d from
        Row314CostlyTerminalLift.at_retained marked]
      exact Nat.mul_le_mul_left _ pr
  have fits : (2 : ℕ)^e * d < 2^30 * buyer (tOf v) := by
    calc
      (2 : ℕ)^e * d ≤ (2^30 * (5387 * g)) * d := Nat.mul_le_mul_right d cap
      _ = 2^30 * (5387 * (g * d)) := by simp only [Nat.mul_assoc]
      _ ≤ 2^30 * (5387 * helper v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
      _ < 2^30 * buyer (tOf v) := Nat.mul_lt_mul_of_pos_left margin (by decide)
  rw [DirectFortyReceipts.buyer_price]
  exact Nat.lt_of_le_of_lt terminal (Nat.mul_lt_mul_of_pos_left fits kp)

theorem affordable {v d g : ℕ} (bound : g * d ≤ helper v) (large : 7^31 ≤ g)
    (pr : stock d ≤ 2^128 * d) (extra : ℕ → Prop) : cost extra d < cost extra (buyer (tOf v)) :=
  affordable_of_cap bound
    (Nat.le_trans (show (2 : ℕ)^128 ≤ 2^30 * (5387 * 7^31) by decide)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ large))) pr extra

theorem affordable_original_of_cap {v d g e : ℕ} (bound : g * d ≤ helper v)
    (cap : (2 : ℕ)^e ≤ 2^30 * (5387 * g)) (pr : stock d ≤ 2^e * d) :
    Row314CrossedFloorBatchCriterion.weight d < Row314CrossedFloorBatchCriterion.weight (buyer (tOf v)) :=
  affordable_of_cap bound cap pr Extra

theorem affordable_original {v d g : ℕ} (bound : g * d ≤ helper v) (large : 7^31 ≤ g)
    (pr : stock d ≤ 2^128 * d) :
    Row314CrossedFloorBatchCriterion.weight d < Row314CrossedFloorBatchCriterion.weight (buyer (tOf v)) :=
  affordable bound large pr Extra

end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word

open Row314FootRank (idx)
open Row314OwnOneFullGradeTable (grade)

/-- The terminal phase of the funded grade-one exit has stock at most
`2^128 * d`, including the case in which its Shield price is lower. -/
theorem grade_stock (d : ℕ) (hit : d % 419904 = 2386) :
    FifthBatchPhysical.stock d ≤ 2^128 * d := by
  have one : d % 576 = 82 := by omega
  have live : ThreeRow224Price.Live d := by
    have eq : d = 82 + 576 * (d / 576) := by omega
    rw [eq]
    exact Original54HeightOneRank.live _
  have index : idx d = 4 := by
    unfold idx
    rw [hit]
  have bound : Row314FootRank.factor (grade (idx d)) ≤ 2^128 := by
    simpa only [index] using (by decide +kernel : Row314FootRank.factor (grade 4) ≤ 2^128)
  change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ d ≤ _
  rw [ThreeRow314Price.at_open314 live (by omega),
    Row314TwoFamilyPrice.off_six grade (by omega)]
  exact Nat.mul_le_mul_right d (Nat.le_trans (Row314FlexiblePrice.own_cap grade one) bound)

#print axioms grade_stock

end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word

open Row314CommonRank (parent)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (weight)
open ThreeRow224Price (Live)

set_option exponentiation.threshold 2048

/-- A terminal parent on this phase lies on the companion-three row. -/
theorem comp_three_phase {d : ℕ} (unit : d % 9 = 1) (phase : d % 256 = 242) :
    d % 2304 = 1522 := by
  omega

theorem comp_three_guard {h : ℕ} (phase : h % 8 = 5) :
    Row314CommonRank.Guard h := by
  unfold Row314CommonRank.Guard Row314SeedContraction.Live314
  rintro (⟨k, eq⟩ | ⟨k, eq⟩ | ⟨g, w, eq, _⟩)
  · omega
  · omega
  · have div : 128 ∣ (4 : ℕ)^(g+11) :=
      Nat.dvd_trans (by decide +kernel : 128 ∣ (4 : ℕ)^11) (Nat.pow_dvd_pow 4 (by omega))
    obtain ⟨k, hk⟩ := div
    rw [hk, Nat.mul_assoc] at eq
    unfold Row314SeedContraction.parent at eq
    omega

theorem comp_three_live {d : ℕ} (phase : d % 2304 = 1522) :
    Live d ∧ d % 288 = 82 := by
  have row : d % 288 = 82 := by omega
  have eq : d = parent (d / 288) := by unfold parent; omega
  have idx : (d / 288) % 8 = 5 := by omega
  refine ⟨⟨?_, Or.inr row⟩, row⟩
  rw [eq]
  exact Or.inr (Or.inr ⟨d / 288, rfl, comp_three_guard idx⟩)

theorem comp_three_stock {d : ℕ} (L : ℕ) (unit : d % 9 = 1) (phase : d % 256 = 242) :
    weight L d = 2^733*d := by
  have row := comp_three_phase unit phase
  obtain ⟨live, base⟩ := comp_three_live row
  have raised : Row314OwnThreeFourFive.Raised d := Or.inl row
  change ThreeRow314Price.weight L (Row314TwoFamilyPrice.price _ _ _ _ grade) _ d = _
  rw [ThreeRow314Price.at_open314 live base, Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega), Row314StratifiedPrice.at_protected grade raised,
    Row314FootRank.price, ite_eq_left raised, Row314CompSixRank.price, ite_eq_left raised,
    Row314OwnThreeFourFive.price, ite_eq_left raised, Row314OwnFourFive.price,
    ite_eq_right (by omega : d % 9216 ≠ 2674),
    ite_eq_right (by omega : d % 9437184 ≠ 6010930),
    ite_eq_right (by omega : d % 4608 ≠ 370)]
  rfl

end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word
open ThreeRow224Closed (scale)
open ThreeRow303Closed (budget)
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 8192

/-- Estimate stock before applying the common K. This adapts the ledger's
Row314GlobalLinearPrice.upper_price argument to the unscaled tariff. -/
theorem universal_stock (d : ℕ) : FifthBatchPhysical.stock d ≤ 2^3768*d := by
  let a := TriplingNineStackedThree.weight 5 * 152
  let b := ThreeLowPairRank.step budget
  let m := Row314TariffBottom.ceiling Row314FootRank.high
  have low : TriplingNineStackedThree.rank d ≤ a*d := by
    unfold TriplingNineStackedThree.rank
    split
    · exact Nat.mul_le_mul_right d ((rank_cap d).trans
        (Nat.le_mul_of_pos_right _ (by decide : 0<152)))
    · exact (Nat.mul_assoc ..).symm.le
  have prior : ThreeRow303Closed.weight d ≤ (b*b*cap*a)*d := by
    refine (Nat.mul_le_mul (factor_bound budget d)
      ((cap_bound d).trans (Nat.mul_le_mul_left _ low))).trans_eq ?_
    simp only [b,Nat.mul_assoc]
  have row : Row224FourHeights.weight scale d ≤ scale^4*ThreeRow303Closed.weight d :=
    bound _ _ (fun u => Nat.pow_le_pow_right (by decide : 0<scale)
      (Row224FourHeights.grade_le u)) d
  calc
    FifthBatchPhysical.stock d ≤ m*Row224FourHeights.weight scale d :=
      ThreeRow314Price.weight_le tariff.bounded d
    _ ≤ m*(scale^4*((b*b*cap*a)*d)) :=
      Nat.mul_le_mul_left _ (row.trans (Nat.mul_le_mul_left _ prior))
    _ = (m*scale^4*(b*b*cap*a))*d := by simp only [Nat.mul_assoc]
    _ ≤ 2^3768*d := Nat.mul_le_mul_right _ (by decide +kernel)

end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word

open Function Letter
open Row314CommonRank (Below Paid parent)
open ThreeLowPairRank (Q)
open DirectFortyReceipts (buyer tOf helper ix)
open Row314CrossedFloorBatchCriterion (weight)

set_option exponentiation.threshold 8192
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

/-- The phase tests are on the output. GGG supplies the ternary address.
The third branch also covers the proposed universal threshold 7^1444. -/
def Exit (w : List Letter) (d : ℕ) : Prop :=
  ((∃ p, w = p ++ [G,G,G]) ∧ d%64=18 ∧ 7^31 ≤ factor w) ∨
  (d%256=242 ∧ 7^246 ≤ factor w) ∨ 7^1328 ≤ factor w

def PaidWord (h : ℕ) : Prop :=
  ∃ v w d, parent h = buyer (tOf v) ∧ Runs w (helper v) d ∧ Exit w d

theorem large_exit {w : List Letter} (g : 7^1444 ≤ factor w) (d : ℕ) : Exit w d :=
  Or.inr (Or.inr ((Nat.pow_le_pow_right (by decide : 0 < (7:ℕ)) (by decide : 1328 ≤ 1444)).trans g))

theorem terminal_price {v w d} (r : Runs w (helper v) d) (exit : Exit w d) :
    weight d < weight (buyer (tOf v)) := by
  obtain ⟨pos,unit,_⟩ := DirectFortyReceipts.physical v
  obtain ⟨_,du,g⟩ := bounds r pos unit
  rcases exit with ⟨⟨p,rfl⟩,phase,rich⟩ | ⟨phase,rich⟩ | rich
  · exact affordable_original g rich (grade_stock d (ggg_own_one r unit phase).1)
  · apply affordable_original_of_cap (e:=733) g
    · exact (show (2:ℕ)^733 ≤ 2^30*(5387*7^246) by decide +kernel).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rich))
    · exact (comp_three_stock ThreeRow224Closed.scale du phase).le
  · exact affordable_original_of_cap g
      ((show (2:ℕ)^3768 ≤ 2^30*(5387*7^1328) by decide +kernel).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rich))) (universal_stock d)

/-- One common clock connects the original buyer and both terminal arms. -/
theorem word_meet {v w d} (r : Runs w (helper v) d) :
    shortcutStep^[clock w + 33] (buyer (tOf v)) = d ∧
    shortcutStep^[clock w + 33] (9*buyer (tOf v)-1) = 9*d-1 := by
  obtain ⟨a,b⟩ := DirectFortyReceipts.second v
  rw [Function.iterate_add_apply,Function.iterate_add_apply,a,b]
  exact arms r

/-- Provide the exact primitive receipt as well as the Paid disjunct. -/
theorem receipt {h : ℕ} (hit : PaidWord h) :
    ∃ d j : ℕ, 0<d ∧ d%9=1 ∧ weight d < weight (parent h) ∧
      shortcutStep^[j] (parent h)=d ∧ shortcutStep^[j] (9*parent h-1)=9*d-1 := by
  obtain ⟨v,w,d,addr,r,exit⟩ := hit
  obtain ⟨pos,unit,_⟩ := DirectFortyReceipts.physical v
  obtain ⟨dp,du,_⟩ := bounds r pos unit
  rw [addr]
  exact ⟨d,clock w+33,dp,du,terminal_price r exit,word_meet r⟩

theorem paid_old {h : ℕ} (hit : PaidWord h) : Paid weight h := by
  obtain ⟨d,j,pos,unit,price,lo,hi⟩ := receipt hit
  exact Or.inr (Or.inr (Or.inl ⟨d,pos,unit,price,⟨j,0,lo⟩,⟨j,0,hi⟩⟩))

theorem original_pay {h : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : PaidWord h) (below : Below weight P (parent h)) : Q P (parent h) :=
  Row314CommonRank.pay inv (paid_old hit) below

theorem g31 (u : ℕ) : PaidWord (ix (tOf (Witness.g31Param u))) := by
  refine ⟨Witness.g31Param u, List.replicate 31 G, Witness.g31Terminal u,
    ?_,Witness.g31_run u, Or.inl ⟨⟨List.replicate 28 G,rfl⟩,Witness.g31_terminal_phase u,?_⟩⟩
  · unfold ix tOf buyer parent
    omega
  · decide +kernel

#print axioms terminal_price
#print axioms paid_old
#print axioms original_pay
#print axioms g31
end CollatzConjecture.Row314Word
