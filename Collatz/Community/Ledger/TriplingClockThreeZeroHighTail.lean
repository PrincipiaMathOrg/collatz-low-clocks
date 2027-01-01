import Mathlib.Tactic.ClearExcept
import Collatz.Community.Ledger.TriplingSelectiveValuationRank
import Collatz.Community.Ledger.TriplingReceiverLadders

/-! The entire clock-three depth-zero upper-height tail, at one original parent.
Only the still-open235 cell is discounted. The existing two four-height
returns are composed; the lower arm uses fifteen standard trivial-cycle laps. -/
set_option maxHeartbeats 1000000

namespace CollatzConjecture.TriplingClockThreeZeroHighTail
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingSelectiveValuationRank (weight)
open TriplingLowClockTree (NCover)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- Every old comparison proof transports at any unchanged parent. -/
theorem old_below_at_unchanged {bl : List (ℕ × ℕ)} {P : ℕ → Prop} {B : ℕ}
    (unchanged : B%576≠568) (below : TriplingAgreementBelowWith (weight bl) P B) :
    TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P B := by
  have same : weight bl B=TriplingChargedClassRank.rank bl B := by
    simp only [weight,if_neg unchanged]
  intro c pc ac fee
  apply below c pc ac
  rw [same]
  exact (TriplingSelectiveValuationRank.weight_le_rank bl c).trans_lt fee

/-- Any changed parent has exactly physical index(2;3,5); all other rows
retain their old parent rank and hence their previous comparison proofs. -/
theorem changed_only_235 {bl : List (ℕ × ℕ)} {B : ℕ}
    (changed : weight bl B≠TriplingChargedClassRank.rank bl B) :
    ∃ u v, B=8*u ∧ Odd u ∧ Odd v ∧ B%9=1 ∧ u%4=3 ∧ 243*u=1+4*v := by
  have hit : B%576=568 := by
    by_contra no
    exact changed (by simp only [weight,if_neg no])
  let k := B/576
  have base : B=568+576*k := by dsimp [k]; omega
  refine ⟨71+72*k,4313+4374*k,?_,?_,?_,?_,?_,?_⟩
  · omega
  · exact ⟨35+36*k,by omega⟩
  · exact ⟨2156+2187*k,by omega⟩
  · omega
  · omega
  · omega

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x y : Form) (w : List ℕ) (ok : follow (fun _ => false) x w=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp (afford:=fun _ => false) _ w x y ok
  intro c _ _ impossible
  contradiction

private theorem prefix_checked :
    follow (fun _ => false) (11,16) (digits "OOHO")=some (20,27) := by
  decide +kernel

/-- The standard identity 1+4^15*q -> 1+3^15*q from the trivial-cycle ladder. -/
private theorem ladder_checked :
    follow (fun _ => false) (1,1073741824)
      (digits "OHOHOHOHOHOHOHOHOHOHOHOHOHOHOH")=some (1,14348907) := by
  decide +kernel

private theorem lower_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B q : ℕ} (shape : 27*B+7=17179869184*q) :
    P B ↔ P (1+14348907*q) := by
  have residue : B%16=11 := by
    have m := congrArg (fun n : ℕ => n%16) shape
    norm_num [Nat.add_mod,Nat.mul_mod] at m
    clear * - m
    omega
  obtain ⟨k,hB⟩ : ∃ k, B=11+16*k := ⟨B/16,by clear * - residue; omega⟩
  have pre := plain hp (11,16) (20,27) (digits "OOHO") prefix_checked k
  change P (11+16*k) ↔ P (20+27*k) at pre
  rw [←hB] at pre
  have eqn : 20+27*k=1+1073741824*q := by
    clear * - shape hB
    omega
  rw [eqn] at pre
  have last := plain hp (1,1073741824) (1,14348907)
    (digits "OHOHOHOHOHOHOHOHOHOHOHOHOHOHOH") ladder_checked q
  change P (1+1073741824*q) ↔ P (1+14348907*q) at last
  exact pre.trans last

private theorem odd_parent_floor {bl : List (ℕ × ℕ)} {B q : ℕ}
    (shape : 27*B+7=17179869184*q) : B≤weight bl B := by
  have odd : B%2=1 := by
    have m := congrArg (fun n : ℕ => n%2) shape
    norm_num [Nat.add_mod,Nat.mul_mod] at m
    clear * - m
    omega
  have no : B%576≠568 := by clear * - odd; omega
  rw [weight,if_neg no]
  unfold TriplingChargedClassRank.rank
  split
  · exact le_rfl
  · clear * - B
    omega

/-- Two imported four-height returns use four discounted235 helpers.
All prices and both applications retain the same original Below(B). -/
theorem upper_label {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B q : ℕ}
    (below : TriplingAgreementBelowWith (weight bl) P B) (hq : 0<q)
    (shape : 27*B+7=17179869184*q) :
    P (2147483648*q-1) ↔ P (8388608*q-1) := by
  have floor := odd_parent_floor (bl:=bl) shape
  have raw_wallet : 39*q<B := by clear * - shape hq; omega
  have wallet : 39*q<weight bl B := raw_wallet.trans_le floor
  have p1 : weight bl (38654705664*q-8)≤36*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (bl:=bl) (n:=38654705664*q-8) (a:=32) (b:=2) (q:=q) (by decide) (by decide) hq
    clear * - hq
    norm_num
    omega
  have p2 : weight bl (41278242816*q-8)≤39*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (bl:=bl) (n:=41278242816*q-8) (a:=21) (b:=9) (q:=q) (by decide) (by decide) hq
    clear * - hq
    norm_num
    omega
  have p3 : weight bl (2415919104*q-8)≤32*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (bl:=bl) (n:=2415919104*q-8) (a:=28) (b:=2) (q:=q) (by decide) (by decide) hq
    clear * - hq
    norm_num
    omega
  have p4 : weight bl (2579890176*q-8)≤35*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (bl:=bl) (n:=2579890176*q-8) (a:=17) (b:=9) (q:=q) (by decide) (by decide) hq
    clear * - hq
    norm_num
    omega
  have first := TriplingReceiverLadders.minus_one_return (V:=weight bl) (B:=B) hp below (32768*q-1)
    (by
      have eqn : 1179640+1179648*(32768*q-1)=38654705664*q-8 := by clear * - hq; omega
      rw [eqn]
      exact p1.trans_lt ((Nat.mul_le_mul_right q (by decide : 36≤39)).trans_lt wallet))
    (by
      have eqn : 1259704+1259712*(32768*q-1)=41278242816*q-8 := by clear * - hq; omega
      rw [eqn]
      exact p2.trans_lt wallet)
  have s1 : 65535+65536*(32768*q-1)=2147483648*q-1 := by clear * - hq; omega
  have e1 : 4095+4096*(32768*q-1)=134217728*q-1 := by clear * - hq; omega
  rw [s1,e1] at first
  have second := TriplingReceiverLadders.minus_one_return (V:=weight bl) (B:=B) hp below (2048*q-1)
    (by
      have eqn : 1179640+1179648*(2048*q-1)=2415919104*q-8 := by clear * - hq; omega
      rw [eqn]
      exact p3.trans_lt ((Nat.mul_le_mul_right q (by decide : 32≤39)).trans_lt wallet))
    (by
      have eqn : 1259704+1259712*(2048*q-1)=2579890176*q-8 := by clear * - hq; omega
      rw [eqn]
      exact p4.trans_lt ((Nat.mul_le_mul_right q (by decide : 35≤39)).trans_lt wallet))
  have s2 : 65535+65536*(2048*q-1)=134217728*q-1 := by clear * - hq; omega
  have e2 : 4095+4096*(2048*q-1)=8388608*q-1 := by clear * - hq; omega
  rw [s2,e2] at second
  exact first.trans second

/-- Every cofactor of the high tail. The old literal interval certificate is
still required; no compatibility floor is assumed at discounted parents. -/
theorem comparison_at_cofactor {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B q : ℕ}
    (below : TriplingAgreementBelowWith (weight bl) P B) (hq : 0<q)
    (shape : 27*B+7=17179869184*q) :
    P B ↔ P (2147483648*q-1) := by
  have floor := odd_parent_floor (bl:=bl) shape
  have low := lower_label hp shape
  have high := upper_label hp below hq shape
  have low_raw : 38*(1+14348907*q)<B := by clear * - shape hq; omega
  have low_paid : 38*(1+14348907*q)<weight bl B := low_raw.trans_le floor
  have high_raw : 38*(8388608*q-1)<B := by clear * - shape hq; omega
  have high_paid : 38*(8388608*q-1)<weight bl B := high_raw.trans_le floor
  have left := low.trans (interval_of (V:=weight bl) (B:=B) ht hp (TriplingSelectiveValuationRank.prices bl)
    below (by clear * - hq; omega : 0<1+14348907*q) low_paid)
  have right := high.trans (interval_of (V:=weight bl) (B:=B) ht hp (TriplingSelectiveValuationRank.prices bl)
    below (by clear * - hq; omega : 0<8388608*q-1) high_paid)
  exact left.trans right.symm

/-- Whole upper binary height at least31 in physical profile(3;0,3).
The original parent B is unchanged throughout. Finite lower-height bands
remain open; this theorem is not a complete profile closure. -/
theorem comparison {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B v : ℕ}
    (shape : 27*B=1+8*v) (tail : 2^31∣v+1)
    (below : TriplingAgreementBelowWith (weight bl) P B) : P B ↔ P v := by
  obtain ⟨q,hq⟩ := tail
  norm_num at hq
  have positive : 0<q := by clear * - hq; omega
  have combined : 27*B+7=17179869184*q := by clear * - shape hq; omega
  have upper : v=2147483648*q-1 := by clear * - hq; omega
  rw [upper]
  exact comparison_at_cofactor ht hp below positive combined

#print axioms old_below_at_unchanged
#print axioms changed_only_235
#print axioms upper_label
#print axioms comparison
end CollatzConjecture.TriplingClockThreeZeroHighTail
