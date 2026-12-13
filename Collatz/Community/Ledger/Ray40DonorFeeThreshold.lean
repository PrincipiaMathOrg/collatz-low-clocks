import Collatz.Community.Ledger.Ray40Depth8430Purchases

namespace CollatzConjecture.Ray40DonorFeeThreshold
open Function
open Ray40Depth8430Purchases (contacts_4809 contacts_475 contacts_929 charged_4809)
open private paid_by from Collatz.Community.Ledger.Ray40Depth8430Purchases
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

theorem possible4809 : 152*A*(27*3^4203+205) < 1024*2^30*5387*4^4203 := by
  decide +kernel

theorem impossible4809 : 1024*2^30*5388*(4^4202+1) < 152*A*27*3^4202 := by
  decide +kernel

theorem possible475 : 152*A*(81*3^4204+437) < 2048*2^30*5387*4^4204 := by
  decide +kernel

theorem possible929 : 152*A*(81*3^4204+527) < 2048*2^30*5387*4^4204 := by
  decide +kernel

private theorem grow (a b k : ℕ) : a*3^(k+1)+b ≤ 4*(a*3^k+b) := by
  rw [pow_succ, ← Nat.mul_assoc]
  generalize a * 3^k = x
  omega

theorem propagate {F C a b k₀ k : ℕ}
    (base : F*(a*3^k₀+b) < C*4^k₀) (fromBase : k₀ ≤ k) :
    F*(a*3^k+b) < C*4^k := by
  induction k, fromBase using Nat.le_induction with
  | base => exact base
  | succ k _ ih =>
    calc
      F*(a*3^(k+1)+b) ≤ F*(4*(a*3^k+b)) := Nat.mul_le_mul_left _ (grow a b k)
      _ = 4*(F*(a*3^k+b)) := by ac_rfl
      _ < 4*(C*4^k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = C*4^(k+1) := by rw [pow_succ]; ac_rfl

private theorem backwards_step {C D k : ℕ} (positive : 0 < k)
    (next : C*(4^(k+1)+1) < D*3^(k+1)) : C*(4^k+1) < D*3^k := by
  have le : 3*(4^k+1) ≤ 4^(k+1)+1 := by
    have floor : 4 ≤ (4 : ℕ)^k := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 4) positive
      simpa only [pow_one] using h
    rw [pow_succ]
    omega
  have mul : 3*(C*(4^k+1)) < 3*(D*3^k) := by
    calc
      3*(C*(4^k+1)) = C*(3*(4^k+1)) := by ac_rfl
      _ ≤ C*(4^(k+1)+1) := Nat.mul_le_mul_left C le
      _ < D*3^(k+1) := next
      _ = 3*(D*3^k) := by rw [pow_succ]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left mul

theorem propagate_back {C D k₀ k : ℕ} (positive : 0 < k)
    (base : C*(4^k₀+1) < D*3^k₀) (toBase : k ≤ k₀) :
    C*(4^k+1) < D*3^k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le toBase
  induction i generalizing k with
  | zero => simpa only [Nat.add_zero] using base
  | succ i ih =>
    apply backwards_step positive
    apply ih (Nat.succ_pos k)
    · simpa only [Nat.add_assoc, Nat.add_comm i 1, ← Nat.add_assoc] using base
    · exact Nat.le_add_right _ _


private theorem scaled {x b w : ℕ} (wp : 0 < w) : x*w+b ≤ (x+b)*w := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ wp) _

private theorem fits {d k v w M a b : ℕ} (wp : 0 < w) (addr : terminal v = 1 + 4^k * w)
    (aff : M*d = a*(3^k*w)+b)
    (bound : 152*A*(a*3^k+b) < M*2^30*5387*4^k) : old d < old (buyer v) := by
  have cap : 152 * A * d < 2^30 * buyer v := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    calc
      M*(152*A*d) = 152*A*(M*d) := by ac_rfl
      _ ≤ 152*A*((a*3^k+b)*w) := by
        rw [aff, ← Nat.mul_assoc a]
        exact Nat.mul_le_mul_left _ (scaled wp)
      _ = (152*A*(a*3^k+b))*w := by ac_rfl
      _ < (M*2^30*5387*4^k)*w := Nat.mul_lt_mul_of_pos_right bound wp
      _ = M*(2^30*(5387*4^k*w)) := by ac_rfl
      _ ≤ M*(2^30*buyer v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (buyer_size_lt addr).le)
  calc
    old d ≤ K * 152 * A * d := Ray40PricedSelectorFork.old_le d
    _ = K * (152 * A * d) := by ac_rfl
    _ < K * (2^30 * buyer v) := Nat.mul_lt_mul_of_pos_left cap (Nat.succ_pos _)
    _ = old (buyer v) := (old_buyer v).symm


private theorem upper (v : ℕ) : buyer v < 5388 * terminal v := by
  unfold buyer terminal
  omega

theorem expensive_4809 {k v w t : ℕ} (kp : 0 < k) (hk : k ≤ 4202) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k*w) (q : 3^k*w = 4809+8192*t) :
    old (buyer v) < old (127+216*t) := by
  have aff : 27*(3^k*w) ≤ 1024*(127+216*t) := by rw [q]; clear q addr; omega
  have cap : 2^30 * buyer v < 152*A*(127+216*t) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 1024)
    calc
      1024*(2^30*buyer v) < 1024*2^30*(5388*terminal v) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (upper v) (by decide)
      _ ≤ 1024*2^30*5388*((4^k+1)*w) := by
        rw [Nat.mul_assoc (1024*2^30) 5388, addr, Nat.add_comm 1]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (scaled wp))
      _ = (1024*2^30*5388*(4^k+1))*w := by ac_rfl
      _ < (152*A*27*3^k)*w := Nat.mul_lt_mul_of_pos_right (propagate_back kp impossible4809 hk) wp
      _ = 152*A*(27*(3^k*w)) := by ac_rfl
      _ ≤ 152*A*(1024*(127+216*t)) := Nat.mul_le_mul_left _ aff
      _ = 1024*(152*A*(127+216*t)) := by ac_rfl
  rw [old_buyer, charged_4809]
  exact (Nat.mul_lt_mul_of_pos_left cap (Nat.succ_pos _ : 0 < K)).trans_eq (by ac_rfl)

private theorem forward_paid {n d k v w h : ℕ} (kp : 0 < k)
    (addr : terminal v = 1 + 4^k * w) (caller : parent h = buyer v)
    (positive : 0 < d) (unit : d % 9 = 1) (fee : old d < old (buyer v))
    (lo : shortcutStep^[n] (1 + 3^k * w) = d)
    (hi : shortcutStep^[n] (2 + 3 * (3^k * w)) = 9 * d - 1) :
    PaidCrossed old h := by
  obtain ⟨firstLo, firstHi⟩ := Ray40IntervalGeometry.deep_endpoints kp addr
  apply paid_by caller positive unit fee
  · refine ⟨n+(33+2*k), 0, ?_⟩
    rw [iterate_add_apply, firstLo, iterate_zero_apply, lo]
  · refine ⟨n+(33+2*k), 0, ?_⟩
    rw [iterate_add_apply, firstHi, iterate_zero_apply, pow_succ', Nat.mul_assoc, hi]

theorem fee_4809 {k v w t : ℕ} (hk : 4203 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w)
    (q : 3^k * w = 4809 + 8192*t) : old (127 + 216*t) < old (buyer v) := by
  refine fits wp addr ?_ (propagate possible4809 hk)
  rw [q]
  clear addr q
  omega

theorem paid_4809 {k v w h t : ℕ} (hk : 4203 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w) (caller : parent h = buyer v)
    (q : 3^k * w = 4809 + 8192*t) : PaidCrossed old h := by
  obtain ⟨lo, hi⟩ := contacts_4809 t
  have dp : 0 < 127 + 216*t := by clear addr q; omega
  have unit : (127 + 216*t) % 9 = 1 := by clear addr q; omega
  apply forward_paid (n := 10) (d := 127 + 216*t) (by clear addr q; omega) addr caller dp unit (fee_4809 hk wp addr q)
  · rw [q, show 1 + (4809 + 8192*t) = 4810 + 8192*t by ring]; exact lo
  · rw [q, show 2 + 3 * (4809 + 8192*t) = 14429 + 24576*t by ring]; exact hi

theorem fee_475 {k v w t : ℕ} (hk : 4204 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w)
    (q : 3^k * w = 475 + 2048*t) : old (19 + 81*t) < old (buyer v) := by
  refine fits wp addr ?_ (propagate possible475 hk)
  rw [q]
  clear addr q
  omega

theorem paid_475 {k v w h t : ℕ} (hk : 4204 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w) (caller : parent h = buyer v)
    (q : 3^k * w = 475 + 2048*t) : PaidCrossed old h := by
  obtain ⟨lo, hi⟩ := contacts_475 t
  have dp : 0 < 19 + 81*t := by clear addr q; omega
  have unit : (19 + 81*t) % 9 = 1 := by clear addr q; omega
  apply forward_paid (n := 11) (d := 19 + 81*t) (by clear addr q; omega) addr caller dp unit (fee_475 hk wp addr q)
  · rw [q, show 1 + (475 + 2048*t) = 476 + 2048*t by ring]; exact lo
  · rw [q, show 2 + 3 * (475 + 2048*t) = 1427 + 6144*t by ring]; exact hi

theorem fee_929 {k v w t : ℕ} (hk : 4204 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w)
    (q : 3^k * w = 929 + 2048*t) : old (37 + 81*t) < old (buyer v) := by
  refine fits wp addr ?_ (propagate possible929 hk)
  rw [q]
  clear addr q
  omega

theorem paid_929 {k v w h t : ℕ} (hk : 4204 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w) (caller : parent h = buyer v)
    (q : 3^k * w = 929 + 2048*t) : PaidCrossed old h := by
  obtain ⟨lo, hi⟩ := contacts_929 t
  have dp : 0 < 37 + 81*t := by clear addr q; omega
  have unit : (37 + 81*t) % 9 = 1 := by clear addr q; omega
  apply forward_paid (n := 11) (d := 37 + 81*t) (by clear addr q; omega) addr caller dp unit (fee_929 hk wp addr q)
  · rw [q, show 1 + (929 + 2048*t) = 930 + 2048*t by ring]; exact lo
  · rw [q, show 2 + 3 * (929 + 2048*t) = 2789 + 6144*t by ring]; exact hi

end CollatzConjecture.Ray40DonorFeeThreshold
