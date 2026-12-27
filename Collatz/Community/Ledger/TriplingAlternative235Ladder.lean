import Collatz.Community.Ledger.TriplingAlternativeThreeRank
import Collatz.Community.Ledger.MinusSeventeenLadder
import Collatz.Community.Ledger.TriplingLow0SmallerOrdinaryMeet

/-! A complete, thin row235 progression paid at its original alternative-rank caller.
The ordinary negative-one and minus-seventeen ladders reduce both labels to the
existing Seven interval. The rank is unchanged; no other bottom family is closed. -/

namespace CollatzConjecture.TriplingAlternative235Ladder
open Function
open private rank weight Bottom bottom_data rank_eq_W rank_le_seven
  from Collatz.Community.Ledger.TriplingAlternativeThreeRank

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 12000

private abbrev K : ℕ := 3900998758064948540
private abbrev S := TriplingJoint224225Seven.rank

private theorem seven_bounds (c : ℕ) : c ≤ S c ∧ S c ≤ 152*c := by
  by_cases h : TriplingJoint224225Seven.Free c
  · have e : S c = c := TriplingChargedClassRank.rank_free h
    rw [e]
    omega
  · have e : S c = 152*c := TriplingChargedClassRank.rank_charged h
    rw [e]
    omega

private theorem rank_bound (c : ℕ) : TriplingAlternativeThreeRank.W c ≤ K*S c := by
  simpa only [rank_eq_W, weight, K] using rank_le_seven c

private theorem bottom_rank (w : ℕ) (hw : 0 < w) :
    TriplingAlternativeThreeRank.W (9216*w-8) = 9216*w-8 := by
  have shape : (9216*w-8)%576=568 := by omega
  obtain ⟨free, _, tier⟩ := bottom_data (9216*w-8) (Or.inr (Or.inl shape))
  rw [← rank_eq_W]
  simp only [rank, ite_eq_left free, tier, weight, one_mul]

private theorem clocks (w : ℕ) (hw : 0 < w) :
    shortcutStep^[10] (9216*w-8) = 19683*w-1 ∧
    shortcutStep^[10] (9*(9216*w-8)-1) = 19683*w-17 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have lo := shortcutIterate_add_pow 10 9208 (9*t)
  have hi := shortcutIterate_add_pow 10 82871 (81*t)
  rw [show shortcutStep^[10] 9208=19682 by decide +kernel,
      show shortcutSlope 10 9208=2187 by decide +kernel] at lo
  rw [show shortcutStep^[10] 82871=19666 by decide +kernel,
      show shortcutSlope 10 82871=243 by decide +kernel] at hi
  constructor
  · rw [show 9216*(t+1)-8=9208+2^10*(9*t) by omega, lo]
    omega
  · rw [show 9*(9216*(t+1)-8)-1=82871+2^10*(81*t) by omega, hi]
    omega

private theorem fixed_price : K*152*38*2^11264+8 ≤ 1024*3^7161 := by
  norm_num [K]

private theorem parent_shape (k : ℕ) :
    9216*(3^7159*k)-8 = 1024*3^7161*k-8 := by
  have e : (3:ℕ)^7161 = 9*3^7159 := by
    rw [show 7161=2+7159 by decide, pow_add]
    norm_num
  rw [e]
  congr 1
  ring

private theorem upper_power : (2187:ℕ)^1024 = 3^7168 := by
  rw [show (2187:ℕ)=3^7 by norm_num, ← pow_mul]

private theorem binary_power : (2048:ℕ)^1024 = 2^11264 := by
  rw [show (2048:ℕ)=2^11 by norm_num, ← pow_mul]

private theorem ternary_power (k : ℕ) : 19683*(3^7159*k) = 3^7168*k := by
  rw [show (19683:ℕ)=3^9 by norm_num, ← mul_assoc, ← pow_add]

private theorem label_pair {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (k : ℕ) (hk : 0 < k) :
    (P (1024*3^7161*k-8) ↔ P (2^7168*k-1)) ∧
    (P (9*(1024*3^7161*k-8)-1) ↔ P (2^11264*k-17)) := by
  have wpos : 0 < 3^7159*k := Nat.mul_pos (pow_pos (by decide) _) hk
  obtain ⟨lo,hi⟩ := clocks (3^7159*k) wpos
  rw [parent_shape, ternary_power] at lo hi
  have run := (TriplingLow0SmallerOrdinaryMeet.tensor_ladder 7160 k hk).1
  change shortcutStep^[7168] (2^7168*k-1)=3^7168*k-1 at run
  have left := MinusSeventeenLadder.label_iterate hp 10 (1024*3^7161*k-8)
  have right := MinusSeventeenLadder.label_iterate hp 10 (9*(1024*3^7161*k-8)-1)
  rw [lo] at left
  rw [hi] at right
  have neg1 := MinusSeventeenLadder.label_iterate hp 7168 (2^7168*k-1)
  rw [run] at neg1
  have neg17 := MinusSeventeenLadder.label hp 1024 k hk
  rw [binary_power, upper_power] at neg17
  exact ⟨left.trans neg1.symm, right.trans neg17.symm⟩

theorem row235_deep_ladder {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (k : ℕ) (hk : 0 < k)
    (below : TriplingAgreementBelowWith TriplingAlternativeThreeRank.W P
      (1024 * 3^7161 * k - 8)) :
    P (1024 * 3^7161 * k - 8) ↔ P (9 * (1024 * 3^7161 * k - 8) - 1) := by
  let B := 1024*3^7161*k-8
  let A := 38*(2^11264*k)
  have wrank : TriplingAlternativeThreeRank.W B = B := by
    change TriplingAlternativeThreeRank.W (1024*3^7161*k-8) = 1024*3^7161*k-8
    rw [← parent_shape]
    exact bottom_rank _ (Nat.mul_pos (pow_pos (by decide) _) hk)
  have price : K*S A ≤ B := by
    have big := Nat.mul_le_mul_right k fixed_price
    have eight : 8 ≤ 8*k := by omega
    have cap := (seven_bounds A).2
    calc K*S A ≤ K*(152*A) := Nat.mul_le_mul_left _ cap
         _ ≤ B := by
           dsimp only [B]
           apply Nat.le_sub_of_add_le
           calc K*(152*A)+8 ≤ K*(152*A)+8*k := Nat.add_le_add_left eight _
                _ = (K*152*38*2^11264+8)*k := by dsimp [A]; ring
                _ ≤ 1024*3^7161*k := big
  have bank : TriplingAgreementBelowWith S P A := by
    intro c pc ac lt
    apply below c pc ac
    rw [wrank]
    exact (rank_bound c).trans_lt ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<K)).trans_le price)
  have p2 : (2:ℕ)^7168 ≤ 2^11264 := by
    apply Nat.pow_le_pow_right (by decide)
    decide
  have xsmall : 2^7168*k-1 < 2^11264*k := by
    have pos : 0 < 2^7168*k := Nat.mul_pos (pow_pos (by decide) _) hk
    have bound := Nat.mul_le_mul_right k p2
    omega
  have xpos : 0 < 2^7168*k-1 := by
    have two : (2:ℕ) ≤ 2^7168 := by
      calc (2:ℕ)=2^1 := by norm_num
           _ ≤ 2^7168 := Nat.pow_le_pow_right (by decide) (by decide)
    have bound := Nat.mul_le_mul_right k two
    omega
  have ypos : 0 < 2^11264*k-17 := by
    have size : (18:ℕ) ≤ 2^11264 := by norm_num
    have bound := Nat.mul_le_mul_right k size
    omega
  have ysmall : 2^11264*k-17 < 2^11264*k := by omega
  have left := TriplingJoint224225SevenInterval.original_interval hp bank xpos
    ((Nat.mul_lt_mul_of_pos_left xsmall (by decide : 0<38)).trans_le (seven_bounds A).1)
  have right := TriplingJoint224225SevenInterval.original_interval hp bank ypos
    ((Nat.mul_lt_mul_of_pos_left ysmall (by decide : 0<38)).trans_le (seven_bounds A).1)
  obtain ⟨lo,hi⟩ := label_pair hp k hk
  exact lo.trans (left.trans (right.symm.trans hi.symm))

#print axioms row235_deep_ladder
end CollatzConjecture.TriplingAlternative235Ladder
