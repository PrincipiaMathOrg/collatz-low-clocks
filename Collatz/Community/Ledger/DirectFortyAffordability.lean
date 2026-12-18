import Collatz.Community.Ledger.DirectFortyReceipts

namespace CollatzConjecture.DirectFortyAffordability
open DirectFortyReceipts (helper buyer tOf)
open FifthBatchPhysical (stock cost)
open DirectInteriorWalletPrice (Mark)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314OwnThreeFourFive (Raised)
open Row314StratifiedPrice (Floor)
open ThreeRow224Price (Live)
open TriplingNineStackedThree (Bottom)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
open private off_price cap from Collatz.Community.Ledger.ThreeHeightSixFullRank

set_option maxRecDepth 28000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

theorem upper_size (v : ℕ) : buyer (tOf v) < 5389*helper v := by
  change 27023769890578+21134460321792*(1+8*v) <
    5389*(8938342108+31381059609*v)
  omega

/-- The two cheap branches within the unchanged stock tariff. -/
def Cheap (b : ℕ) : Prop :=
  (b%576=82 ∧ Shield b) ∨ (b%2304=2098 ∧ ¬Raised b ∧ Floor LowDonors b)

private theorem rank_floor (b : ℕ) : b ≤ TriplingNineStackedThree.rank b := by
  have pos (k : ℕ) : 0 < TriplingNineStackedThree.weight k := by
    unfold TriplingNineStackedThree.weight
    split <;> decide +kernel
  unfold TriplingNineStackedThree.rank
  split
  · exact Nat.le_mul_of_pos_left _ (pos _)
  · exact (Nat.le_mul_of_pos_left b (by decide : 0 < 152)).trans
      (Nat.le_mul_of_pos_left _ (pos 5))

private theorem prior_floor (b : ℕ) : b ≤ ThreeRow303Closed.weight b := by
  by_cases hb : Bottom b
  · exact floor_old hb
  have f : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget b := by
    classical
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide +kernel
  change b ≤ ThreeLowPairRank.factor ThreeRow303Closed.budget b * ThreeHeightSixRank.W b
  rw [off_price b hb]
  exact ((rank_floor b).trans (Nat.le_mul_of_pos_left _ (by decide +kernel : 0 < cap))).trans
    (Nat.le_mul_of_pos_left _ f)

private theorem protected_base (b : ℕ) : b ≤ Row224FourHeights.weight ThreeRow224Closed.scale b := by
  by_cases live : Live b
  · change b ≤ ThreeRow224Price.W (fun n => ThreeRow224Closed.scale^(Row224FourHeights.grade n))
      (ThreeRow224Closed.scale^4) b
    rw [ThreeRow224Price.at_live live]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide +kernel : 0 < ThreeRow224Closed.scale))
  · have q : Row224FourHeights.weight ThreeRow224Closed.scale b =
        ThreeRow224Closed.scale^4 * ThreeRow303Closed.weight b := by
      exact ite_eq_right live
    rw [q]
    exact (prior_floor b).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide +kernel : 0 < ThreeRow224Closed.scale)))

private theorem protected_stock {b : ℕ} (off : ¬(Live b ∧ b%288=82)) : 2^65*b ≤ stock b := by
  change _ ≤ ThreeRow314Price.weight ThreeRow224Closed.scale fee
      (Row314TariffBottom.ceiling Row314FootRank.high) b
  rw [ThreeRow314Price.at_protected off]
  exact Nat.mul_le_mul (by decide +kernel) (protected_base b)

private theorem live_rows {b : ℕ} (live : Live b) (row : b%288=82) :
    b%576=82 ∨ b%4608=946 ∨ b%2304=2098 ∨ Raised b := by
  rcases live.1 with ⟨k,eq,_⟩ | ⟨i,eq,_⟩ | ⟨h,eq,guard⟩
  · omega
  · omega
  · have no25 : h%32≠25 := by
      intro phase
      exact guard (Or.inl (Nat.dvd_of_mod_eq_zero (by omega)))
    have no11 : h%16≠11 := by
      intro phase
      exact guard (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero (by omega))))
    have cases : h%2=0 ∨ h%16=3 ∨ h%8=7 ∨ h%8=5 ∨ h%16=1 ∨ h%32=9 := by omega
    rcases cases with a|a|a|a|a|a
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))

private theorem live_fee {b : ℕ} (live : Live b) (row : b%288=82) (off : ¬Cheap b) :
    2^65 ≤ fee b := by
  change _ ≤ Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade b
  by_cases six : b%4608=946
  · by_cases source : CheapSix b
    · rw [Row314TwoFamilyPrice.low_six grade six source]
      decide +kernel
    · rw [Row314TwoFamilyPrice.high_six grade six source]
      decide +kernel
  rw [Row314TwoFamilyPrice.off_six grade six]
  by_cases one : b%576=82
  · rw [Row314FlexiblePrice.at_grade grade one (fun hit => off (Or.inl ⟨one,hit⟩))]
    exact (by decide +kernel : 2^65 ≤ Row314FootRank.low*Row314CompSixRank.scale).trans
      (Row314FootRank.factor_ge _)
  rw [Row314FlexiblePrice.at_not_one grade one]
  by_cases raised : Raised b
  · rw [Row314StratifiedPrice.at_protected grade raised]
    have e : Row314FootRank.price grade b = Row314FootRank.high*Row314CompSixRank.price b := by
      exact ite_eq_left raised
    rw [e]
    have pos : 0 < Row314CompSixRank.price b := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide +kernel
    exact (by decide +kernel : 2^65 ≤ Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ pos)
  have five : b%2304=2098 := by
    rcases live_rows live row with a|a|a|a
    · exact (one a).elim
    · exact (six a).elim
    · exact a
    · exact (raised a).elim
  have noFloor : ¬Floor LowDonors b := fun hit => off (Or.inr ⟨five,raised,hit⟩)
  classical
  unfold Row314StratifiedPrice.price
  rw [ite_eq_left ⟨five,raised⟩]
  split
  · decide +kernel
  · split <;> decide +kernel

theorem stock_floor {b : ℕ} (off : ¬Cheap b) : 2^65*b ≤ stock b := by
  by_cases openRow : Live b ∧ b%288=82
  · change _ ≤ ThreeRow314Price.weight ThreeRow224Closed.scale fee
      (Row314TariffBottom.ceiling Row314FootRank.high) b
    rw [ThreeRow314Price.at_open314 openRow.1 openRow.2]
    exact Nat.mul_le_mul_right _ (live_fee openRow.1 openRow.2 off)
  · exact protected_stock openRow

theorem affordable_iff (extra : ℕ → Prop) (v : ℕ) :
    cost extra (helper v) < cost extra (buyer (tOf v)) ↔ Mark extra (helper v) ∨ Cheap (helper v) := by
  classical
  have buyerWeight := DirectFortyReceipts.buyer_price extra (tOf v)
  have kp : 0 < Row314CostedPointed.K := Nat.succ_pos _
  have helperSmall : helper v < buyer (tOf v) := by
    have := (DirectFortyReceipts.physical v).2.2
    omega
  rw [buyerWeight]
  by_cases mark : Mark extra (helper v)
  · rw [show cost extra (helper v)=helper v from Row314CostlyTerminalLift.at_discount mark]
    exact ⟨fun _ => Or.inl mark,fun _ =>
      (helperSmall.trans_le (Nat.le_mul_of_pos_left _ (by decide +kernel : 0<(2:ℕ)^30))).trans_le
        (Nat.le_mul_of_pos_left _ kp)⟩
  rw [show cost extra (helper v)=Row314CostedPointed.K*stock (helper v)
    from Row314CostlyTerminalLift.at_retained mark]
  constructor
  · intro less
    apply Or.inr
    by_contra off
    have sep : 2^30*buyer (tOf v) < 2^65*helper v := by
      calc
        _ < 2^30*(5389*helper v) := Nat.mul_lt_mul_of_pos_left (upper_size v) (by decide +kernel)
        _ = (2^30*5389)*helper v := by rw [Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide +kernel)
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ (sep.le.trans (stock_floor off)))) less
  · rintro (bad | ⟨one,shield⟩ | ⟨five,nr,floor⟩)
    · exact (mark bad).elim
    · rw [show stock (helper v) = 2^30*helper v from shield_stock one shield]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left helperSmall (by decide +kernel)) kp
    · rw [DirectInteriorWalletPrice.floor_stock five nr floor]
      exact Nat.mul_lt_mul_of_pos_left
        (helperSmall.trans_le (Nat.le_mul_of_pos_left _ (by decide +kernel))) kp

end CollatzConjecture.DirectFortyAffordability
