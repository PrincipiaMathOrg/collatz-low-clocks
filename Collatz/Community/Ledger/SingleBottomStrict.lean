import Collatz.Community.Ledger.SingleBottomPrice
namespace CollatzConjecture.SingleBottomStrict
open Function Finset EvenCoverActualParent TriplingNineStackedThree
open MixedNamedEvenHelper (a c)
open OneBottomTransport (G hit)
open private progression named_price next_price from Collatz.Community.Ledger.EightGateOuterPurchase
open private not_old not_smaller from Collatz.Community.Ledger.ScaledPersistentGates
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem address (t : ℕ) : (c t/3456)%131072=87381 := by
  have phase:=progression t
  have expo : 21≤a t := by unfold a;omega
  have div : (2:ℕ)^21 ∣ 2^(a t) := pow_dvd_pow _ expo
  obtain ⟨k,hk⟩:=div
  have nz : 0<2^(a t) := by positivity
  unfold c at phase ⊢
  rw [hk] at phase nz ⊢
  omega

/-- An actual previous survivor at every large caller has its remaining
comparison purchased at strictly smaller original rank. -/
theorem strip {B : ℕ} (bot : Bottom B) (large : W (c 0)≤5120*W B) :
    ∃ t,c t∈ThirdTypedPurchase.frontier B ∧ c t∉SingleBottomPrice.frontier B ∧
      5120*W B<W (c t) ∧ W (G (c t/3456))<W B := by
  let target:=5120*W B
  let fee:=fun t => W (c t)
  have any : ∃ t,target<fee t := by
    refine ⟨target,?_⟩
    have expo : target+10≤a target := by unfold a;omega
    have lt:=Nat.lt_two_pow_self (n:=a target)
    have pos : 8192≤(2:ℕ)^(a target) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 13≤a target by unfold a;omega)
    have grow:=Nat.mul_le_mul_right (c target) (by decide +kernel : 1≤ExactEvenGatePrice.rate)
    dsimp only [fee];rw [named_price];unfold c at grow ⊢;omega
  let n:=Nat.find any
  have lower : target<fee n := Nat.find_spec any
  have pn : 0<n := by
    by_contra! zero
    have e : n=0 := by omega
    rw [e] at lower;change 5120*W B<W (c 0) at lower;omega
  have prev : fee (n-1)≤target := Nat.le_of_not_gt (Nat.find_min any (show n-1<n by omega))
  have step:=next_price (n-1)
  rw [Nat.sub_add_cancel pn] at step
  change fee n≤65*fee (n-1) at step
  have lo : 5120*W B<W (c n) := lower
  have hi : W (c n)≤332800*W B := by change fee n≤_;dsimp only [target] at prev;omega
  have h:=cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom B bot] at h
  change W B≤2097152000*B at h
  have phys : c n<B := by
    have r : 332800*2097152000<ExactEvenGatePrice.rate := by decide +kernel
    have ht:=Nat.mul_lt_mul_of_pos_right r (ScaledOuterTrajectories.compact bot).1
    have ub:=Nat.mul_le_mul_left 332800 h
    rw [←Nat.mul_assoc] at ub
    rw [named_price] at hi
    exact Nat.lt_of_mul_lt_mul_left ((hi.trans ub).trans_lt ht)
  have idx:=progression n
  let q:=c n/3456
  have form : OneBottomTransport.d q=c n := by unfold OneBottomTransport.d q;omega
  have free:=SingleBottomPrice.discount q
  rw [form] at free
  have paid : W (G q)<W B := by omega
  have cash : 81000*G q<W B := by rwa [←SingleBottomPrice.bottom_price]
  have top:=(ScaledOuterTrajectories.compact bot).2.1
  have old : c n∈ScaledResidualRecursion.frontier B := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,by omega,not_old n⟩,not_smaller n⟩
  have past : c n∈EightGateOuterPurchase.frontier B := mem_filter.mpr ⟨old,by rintro ⟨_,bad⟩;omega⟩
  have pre : c n∈DeepTypedPurchase.frontier B := mem_filter.mpr ⟨past,by
    rintro ⟨_,bad⟩;unfold DeepTypedWords.gain at bad;split at bad <;> omega⟩
  have prior : c n∈ThirdTypedPurchase.frontier B := mem_filter.mpr ⟨pre,by
    rintro ⟨_,bad⟩;unfold ThirdTypedWords.gain at bad;split at bad <;> omega⟩
  refine ⟨n,prior,?_,lo,paid⟩
  intro keep
  exact (mem_filter.mp keep).2 ⟨idx,Or.inr (address n),cash⟩

#print axioms address
#print axioms strip
end CollatzConjecture.SingleBottomStrict
