import Collatz.Community.Ledger.Ray40DonorFeeThreshold

namespace CollatzConjecture.Ray40DonorSharpness
open Ray40DonorFeeThreshold (propagate_back)
open private upper scaled from Collatz.Community.Ledger.Ray40DonorFeeThreshold
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A)
open Row314CommonRank (parent)
open Row314CostedPointed (K)
open Row314PaidCrossed (PaidCrossed)
open Row314ResidualBuyerRank (Source)
open Row314SmallerTransfers (Meets)
open TriplingNineStackedThree (Bottom Free)
open private cofinal_dyadic from Collatz.Community.Ledger.Ray40ShortReturnCandidate
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private buyer_size_lt a_le_mul buyer_chart_eq from Collatz.Community.Ledger.Ray40PricedSelectorFork

set_option exponentiation.threshold 30000
set_option maxRecDepth 2500
set_option maxHeartbeats 1000000


theorem impossible81 : 2048*2^30*5388*(4^4203+1) < 152*A*81*3^4203 := by decide +kernel

theorem charged_475 (t : ℕ) : old (19+1296*t) = K * 152 * A * (19+1296*t) := by
  apply Ray40OffRowTariff.charged_formula
  · rintro (h | h | h) <;> omega
  · intro free
    have miss := free.1 (144,19) (by decide : (144,19) ∈ TriplingClockTwoNine.marks)
    change (19+1296*t) % 144 ≠ 19 at miss
    exact miss (by omega)

theorem expensive_475 {k v w t : ℕ} (kp : 0 < k) (hk : k ≤ 4203) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k*w) (q : 3^k*w = 475+32768*t) :
    old (buyer v) < old (19+1296*t) := by
  have aff : 81*(3^k*w) ≤ 2048*(19+1296*t) := by rw [q]; clear q addr; omega
  have cap : 2^30 * buyer v < 152*A*(19+1296*t) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2048)
    calc
      2048*(2^30*buyer v) < 2048*2^30*(5388*terminal v) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (upper v) (by decide)
      _ ≤ 2048*2^30*5388*((4^k+1)*w) := by
        rw [Nat.mul_assoc (2048*2^30) 5388, addr, Nat.add_comm 1]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (scaled wp))
      _ = (2048*2^30*5388*(4^k+1))*w := by ac_rfl
      _ < (152*A*81*3^k)*w := Nat.mul_lt_mul_of_pos_right (propagate_back kp impossible81 hk) wp
      _ = 152*A*(81*(3^k*w)) := by ac_rfl
      _ ≤ 152*A*(2048*(19+1296*t)) := Nat.mul_le_mul_left _ aff
      _ = 2048*(152*A*(19+1296*t)) := by ac_rfl
  rw [old_buyer, charged_475]
  exact (Nat.mul_lt_mul_of_pos_left cap (Nat.succ_pos _ : 0 < K)).trans_eq (by ac_rfl)

theorem charged_929 (t : ℕ) : old (37+1296*t) = K * 152 * A * (37+1296*t) := by
  apply Ray40OffRowTariff.charged_formula
  · rintro (h | h | h) <;> omega
  · intro free
    have miss := free.1 (36,1) (by decide : (36,1) ∈ TriplingClockTwoNine.marks)
    change (37+1296*t) % 36 ≠ 1 at miss
    exact miss (by omega)

theorem expensive_929 {k v w t : ℕ} (kp : 0 < k) (hk : k ≤ 4203) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k*w) (q : 3^k*w = 929+32768*t) :
    old (buyer v) < old (37+1296*t) := by
  have aff : 81*(3^k*w) ≤ 2048*(37+1296*t) := by rw [q]; clear q addr; omega
  have cap : 2^30 * buyer v < 152*A*(37+1296*t) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2048)
    calc
      2048*(2^30*buyer v) < 2048*2^30*(5388*terminal v) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (upper v) (by decide)
      _ ≤ 2048*2^30*5388*((4^k+1)*w) := by
        rw [Nat.mul_assoc (2048*2^30) 5388, addr, Nat.add_comm 1]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (scaled wp))
      _ = (2048*2^30*5388*(4^k+1))*w := by ac_rfl
      _ < (152*A*81*3^k)*w := Nat.mul_lt_mul_of_pos_right (propagate_back kp impossible81 hk) wp
      _ = 152*A*(81*(3^k*w)) := by ac_rfl
      _ ≤ 152*A*(2048*(37+1296*t)) := Nat.mul_le_mul_left _ aff
      _ = 2048*(152*A*(37+1296*t)) := by ac_rfl
  rw [old_buyer, charged_929]
  exact (Nat.mul_lt_mul_of_pos_left cap (Nat.succ_pos _ : 0 < K)).trans_eq (by ac_rfl)



theorem cofinal_475 {k : ℕ} (kp : 0 < k) (hk : k ≤ 4203) (N : ℕ) :
    ∃ v w h t : ℕ, N ≤ v ∧ 0 < w ∧ w%2=1 ∧ terminal v=1+4^k*w ∧
      parent h = buyer v ∧ 3^k*w=475+32768*t ∧ old (buyer v)<old (19+1296*t) := by
  obtain ⟨v,w,big,wp,addr,odd,hit⟩ := cofinal_dyadic (k := k) (m := 15) (r := 475)
    (by decide) (by decide) N
  let t := 3^k*w / 32768
  have q : 3^k*w = 475+32768*t := by
    have rem : (3^k*w) % 32768 = 475 := hit
    dsimp only [t]
    rw [← rem]
    exact (Nat.mod_add_div _ _).symm
  let h := buyer v / 288
  have phase : buyer v % 576 = 82 := by rw [buyer_chart_eq]; exact Ray40IntervalCorePrice.buyer_phase _
  have caller : parent h = buyer v := by
    clear addr hit odd q wp big t
    dsimp only [parent,h]
    omega
  exact ⟨v,w,h,t,big,wp,odd,addr,caller,q,expensive_475 kp hk wp addr q⟩

theorem cofinal_929 {k : ℕ} (kp : 0 < k) (hk : k ≤ 4203) (N : ℕ) :
    ∃ v w h t : ℕ, N ≤ v ∧ 0 < w ∧ w%2=1 ∧ terminal v=1+4^k*w ∧
      parent h = buyer v ∧ 3^k*w=929+32768*t ∧ old (buyer v)<old (37+1296*t) := by
  obtain ⟨v,w,big,wp,addr,odd,hit⟩ := cofinal_dyadic (k := k) (m := 15) (r := 929)
    (by decide) (by decide) N
  let t := 3^k*w / 32768
  have q : 3^k*w = 929+32768*t := by
    have rem : (3^k*w) % 32768 = 929 := hit
    dsimp only [t]
    rw [← rem]
    exact (Nat.mod_add_div _ _).symm
  let h := buyer v / 288
  have phase : buyer v % 576 = 82 := by rw [buyer_chart_eq]; exact Ray40IntervalCorePrice.buyer_phase _
  have caller : parent h = buyer v := by
    clear addr hit odd q wp big t
    dsimp only [parent,h]
    omega
  exact ⟨v,w,h,t,big,wp,odd,addr,caller,q,expensive_929 kp hk wp addr q⟩

end CollatzConjecture.Ray40DonorSharpness
