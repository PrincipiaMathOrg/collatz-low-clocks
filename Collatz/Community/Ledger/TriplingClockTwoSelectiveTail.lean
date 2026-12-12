import Collatz.Community.Ledger.TriplingClockTwoPositiveGerm
import Collatz.Community.Ledger.TriplingSelectiveValuationRank
import Collatz.Community.Ledger.TriplingReceiverLadders
import Collatz.Community.Ledger.TriplingClockTwoNineReduction

/-!
# A paired return on the critical clock-two phase-four cylinder

At the explicit SelectiveValuationRank.weight, this proves the complete
2^24-divisible t=1+9*k cylinder using the ORIGINAL Below at B=10+144*k.
It assumes no target-mask global interval: eleven cheap receiver purchases
and the already-proved funded5776 interval close both labels into P1.
All parameters of the auxiliary receiver-chain theorem are supplied from
actual canonical rank/receiver/interval theorems in tail_comparison.

With the38 certificate already required globally, the wider2^16 cylinder
closes using only three helper purchases. The final global client retains
the SAME M9 certificate and the exact nine physical callback indices at the
NEW rank, excluding this wider tail.
The rest of physical214 and the other callbacks are unproved.

Credit: TriplingSelectiveValuationRank (60ece9209db1) and receiver authors;
the earlier CylinderCharged result treats a thinner 2^36-divisible cylinder
at a different amended rank. This is not a first t-zero germ claim or a
literature-novelty claim. Exact mathematics/price audit: findings n-76e0ebe501.
-/

/-! Actual ordinary dynamics and all-cofactor arithmetic for the proposed
235-valuation-rank application. No rank is defined or assumed here; the
landed receiver/valuation semantics are consumed by the parent's wrapper.
-/
namespace CollatzConjecture.TriplingClockTwoSelectiveTail
open Function TriplingClockTwoPositiveGerm
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def upperWord : List ℕ := [2,2,1,2,2,2,1,1,1]

theorem upper_word_only : ordinaryOnly upperWord=true := by decide +kernel

theorem upper_word_checked :
    follow (fun _ => false) (1610612699,1610612736) upperWord=
      some (764411887,764411904) := by decide +kernel

/-- OOHOOOHHH on the actual shortcut map, uniformly for every positive q. -/
theorem upper_prefix9 (q : ℕ) (hq : 0<q) :
    shortcutStep^[9] (32*(3*2^24*q-1)-5)=2^20*3^6*q-17 := by
  have h := follow_iterate upperWord (1610612699,1610612736) (764411887,764411904)
    (ordinaryOnly_sound upper_word_only) upper_word_checked (q-1)
  have src : 32*(3*2^24*q-1)-5=1610612699+1610612736*(q-1) := by
    norm_num
    omega
  have dst : 2^20*3^6*q-17=764411887+764411904*(q-1) := by
    norm_num
    omega
  rw [src,dst]
  simpa only [upperWord,List.length_cons,List.length_nil,value] using h

/-- Every one of the eleven receiver helpers admits a valuation witness
whose cost coefficient a+2b is at most34. No rank claim is made here. -/
def feeWitnesses : List (ℕ × ℕ) :=
  [(25,3),(14,10),(21,3),(10,10),(17,3),(6,10),
   (19,6),(23,2),(12,9),(19,2),(8,9)]

theorem fee_witnesses_checked : feeWitnesses.all (fun p =>
    decide (6≤p.1 ∧ 2≤p.2 ∧ p.1+2*p.2≤34))=true := by decide +kernel

theorem fee_unit_budget (q : ℕ) (hq : 0<q) : 34*q<16*2^24*q-6 := by
  norm_num
  omega

theorem lower_final_budget (q : ℕ) (hq : 0<q) :
    5776*(3*2^12*q-1)<16*2^24*q-6 := by
  norm_num
  omega

theorem upper_final_budget (q : ℕ) (hq : 0<q) :
    5776*(2^14*q-1)<16*2^24*q-6 := by
  norm_num
  omega

/-- Exact physical214 coordinates on the entire ternary-compatible tail. -/
theorem tail_coordinates (j : ℕ) :
    3*2^24*(1+9*j)-1=2+27*(1864135+2^24*j) ∧
    16*2^24*(1+9*j)-6=10+144*(1864135+2^24*j) := by
  norm_num
  constructor <;> omega

#print axioms upper_word_checked
#print axioms upper_prefix9
#print axioms fee_witnesses_checked
#print axioms fee_unit_budget
#print axioms lower_final_budget
#print axioms upper_final_budget
#print axioms tail_coordinates
#check @upper_prefix9
end CollatzConjecture.TriplingClockTwoSelectiveTail


/-! Kernel-checked receiver-chain composition with explicit interfaces.
The public canonical client supplies every interface from the actual landed
rank, receiver and funded interval theorems. This file alone makes no claim
about those interfaces or a full physical profile.
-/
namespace CollatzConjecture.TriplingClockTwoSelectiveTail
open Function TriplingClockTwoPositiveGerm TriplingClockTwoSelectiveTail
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem tail_comparison_of_receivers {P : ℕ → Prop} (W : ℕ → ℕ)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) (hq : 0<q)
    (floor : 268435456*q-6 ≤ W (268435456*q-6))
    (price : ∀ n a b : ℕ, 6≤a → 2≤b → a+2*b≤34 →
      n+8=2^a*3^b*q → W n≤(a+2*b)*q)
    (rung : ∀ z : ℕ, 0<z →
      W (1179648*z-8)<W (268435456*q-6) →
      W (1259712*z-8)<W (268435456*q-6) →
      (P (65536*z-1) ↔ P (4096*z-1)))
    (receiver : ∀ h z : ℕ, 2≤h → 0<z → 8∣z →
      W (8*(3^h*z)-8)<W (268435456*q-6) →
      (P (16*(3^h*z)-17) ↔ P (2^h*z-1)))
    (interval : ∀ n : ℕ, 0<n → 5776*n<W (268435456*q-6) →
      (P n ↔ P 1)) :
    P (50331648*q-1) ↔ P (32*(50331648*q-1)-5) := by
  have baseFee : 34*q<268435456*q-6 := by simpa using fee_unit_budget q hq
  have paid (n a b : ℕ) (ha : 6≤a) (hb : 2≤b) (sum : a+2*b≤34)
      (eqn : n+8=2^a*3^b*q) : W n<W (268435456*q-6) := by
    exact (price n a b ha hb sum eqn).trans_lt
      ((Nat.mul_le_mul_right q sum).trans_lt
        (baseFee.trans_le floor))
  have lo0 := rung (768*q) (by omega)
    (paid _ 25 3 (by decide) (by decide) (by decide) (by norm_num; omega))
    (paid _ 14 10 (by decide) (by decide) (by decide) (by norm_num; omega))
  have lo1 := rung (48*q) (by omega)
    (paid _ 21 3 (by decide) (by decide) (by decide) (by norm_num; omega))
    (paid _ 10 10 (by decide) (by decide) (by decide) (by norm_num; omega))
  have lo2 := rung (3*q) (by omega)
    (paid _ 17 3 (by decide) (by decide) (by decide) (by norm_num; omega))
    (paid _ 6 10 (by decide) (by decide) (by decide) (by norm_num; omega))
  have up0 := receiver 6 (2^16*q) (by decide) (by positivity)
    (by exact ⟨8192*q, by norm_num; ring⟩)
    (paid _ 19 6 (by decide) (by decide) (by decide) (by norm_num; omega))
  have up1 := rung (64*q) (by omega)
    (paid _ 23 2 (by decide) (by decide) (by decide) (by norm_num; omega))
    (paid _ 12 9 (by decide) (by decide) (by decide) (by norm_num; omega))
  have up2 := rung (4*q) (by omega)
    (paid _ 19 2 (by decide) (by decide) (by decide) (by norm_num; omega))
    (paid _ 8 9 (by decide) (by decide) (by decide) (by norm_num; omega))
  norm_num [←Nat.mul_assoc] at lo0 lo1 lo2 up0 up1 up2
  have lower : P (50331648*q-1) ↔ P (12288*q-1) :=
    lo0.trans (lo1.trans lo2)
  have upper : P (32*(50331648*q-1)-5) ↔ P (16384*q-1) := by
    have first := iterate_label hp (upper_prefix9 q hq)
    norm_num [←Nat.mul_assoc] at first
    exact first.trans (up0.trans (up1.trans up2))
  have finalLower : 5776*(12288*q-1)<268435456*q-6 := by
    simpa using lower_final_budget q hq
  have finalUpper : 5776*(16384*q-1)<268435456*q-6 := by
    simpa using upper_final_budget q hq
  have il := interval (12288*q-1) (by omega) (finalLower.trans_le floor)
  have iu := interval (16384*q-1) (by omega) (finalUpper.trans_le floor)
  exact lower.trans (il.trans (iu.symm.trans upper.symm))

#print axioms tail_comparison_of_receivers
#check @tail_comparison_of_receivers
end CollatzConjecture.TriplingClockTwoSelectiveTail


/-! Pure all-parameter adapters consumed by the actual canonical client.
No actual receiver law or rank property is assumed implicitly.
-/
namespace CollatzConjecture.TriplingClockTwoSelectiveTail
set_option maxHeartbeats 4000000

theorem parent_off_discount (q : ℕ) (hq : 0<q) :
    (268435456*q-6)%576 ≠ 568 := by
  have hm : (268435456*q-6)%64=58 := by omega
  omega

theorem rung_of_return {P : ℕ → Prop} {W : ℕ → ℕ} {B : ℕ}
    (ret : ∀ j : ℕ,
      W (1179640+1179648*j)<W B →
      W (1259704+1259712*j)<W B →
      (P (65535+65536*j) ↔ P (4095+4096*j)))
    (z : ℕ) (hz : 0<z)
    (first_paid : W (1179648*z-8)<W B)
    (receiver_paid : W (1259712*z-8)<W B) :
    P (65536*z-1) ↔ P (4096*z-1) := by
  have f : 1179640+1179648*(z-1)=1179648*z-8 := by omega
  have r : 1259704+1259712*(z-1)=1259712*z-8 := by omega
  have src : 65535+65536*(z-1)=65536*z-1 := by omega
  have dst : 4095+4096*(z-1)=4096*z-1 := by omega
  have h := ret (z-1) (by simpa only [f] using first_paid)
    (by simpa only [r] using receiver_paid)
  simpa only [src,dst] using h

#print axioms parent_off_discount
#print axioms rung_of_return
end CollatzConjecture.TriplingClockTwoSelectiveTail


/-! Genuine all-parameter physical coordinates for profile (2;1,4).
These identities use the actual imported shortcutStep and buy no gate.
The existing ordinary trace/bridge sources remain unchanged.
-/
namespace CollatzConjecture.TriplingClockTwoSelectiveTail
open Function TriplingClockTwoPositiveGerm
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem lower_normalize_checked :
    follow (fun _ => false) (5,72) [2,1,1]=some (2,27) := by decide +kernel

theorem upper_normalize_checked :
    follow (fun _ => false) (59,864) [2,2,1,2]=some (101,1458) := by decide +kernel

theorem lower_normalize (k : ℕ) :
    shortcutStep^[3] (5+72*k)=2+27*k := by
  have h := follow_iterate [2,1,1] (5,72) (2,27)
    (ordinaryOnly_sound (by decide +kernel)) lower_normalize_checked k
  simpa only [List.length_cons,List.length_nil,value] using h

theorem upper_normalize (k : ℕ) :
    shortcutStep^[4] (32*(2+27*k)-5)=101+1458*k := by
  have h := follow_iterate [2,2,1,2] (59,864) (101,1458)
    (ordinaryOnly_sound (by decide +kernel)) upper_normalize_checked k
  have src : 32*(2+27*k)-5=59+864*k := by omega
  rw [src]
  simpa only [List.length_cons,List.length_nil,value] using h

#print axioms lower_normalize_checked
#print axioms upper_normalize_checked
#print axioms lower_normalize
#print axioms upper_normalize
#check @lower_normalize
#check @upper_normalize
end CollatzConjecture.TriplingClockTwoSelectiveTail


/-! Actual landed-API binding of the checked receiver-chain composition.
For native assembly, concatenate the owned ordinary/core/adapter bodies and
remove only their local Receiver214/Close214Positive imports. The canonical
imports above, their authors and all original-parent Below obligations stay.
This source is not locally accepted against the full canonical import graph;
its ordinary and parameterized composition sources have separate kernel logs.
-/
namespace CollatzConjecture.TriplingClockTwoSelectiveTail
set_option maxHeartbeats 4000000
open TriplingSelectiveValuationRank

private theorem selective_cap (bl : List (ℕ × ℕ)) (n : ℕ) :
    weight bl n ≤ 152*n := by
  apply (weight_le_rank bl n).trans
  unfold TriplingChargedClassRank.rank
  split <;> omega

/-- Only the original parent needs a rank floor. Discounted helpers need none. -/
private theorem parent_floor (bl : List (ℕ × ℕ)) (q : ℕ) (hq : 0<q) :
    268435456*q-6 ≤ weight bl (268435456*q-6) := by
  rw [weight,if_neg (parent_off_discount q hq)]
  unfold TriplingChargedClassRank.rank
  split <;> omega

/-- Every positive cofactor on this critical tail closes at its ORIGINAL
parent. There is no target-mask interval certificate or fresh Below premise. -/
theorem tail_comparison (bl : List (ℕ × ℕ)) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) (hq : 0<q)
    (below : TriplingAgreementBelowWith (weight bl) P (268435456*q-6)) :
    P (50331648*q-1) ↔ P (32*(50331648*q-1)-5) := by
  apply tail_comparison_of_receivers (weight bl) hp q hq (parent_floor bl q hq)
  · intro n a b ha hb _ eqn
    exact minus_eight_price ha hb hq eqn
  · exact rung_of_return (TriplingReceiverLadders.minus_one_return hp below)
  · exact TriplingMinusEightReceiver.power_return hp below
  · intro n pos fee
    apply TriplingClockTwoPositiveGerm.interval_of_rank_cap hp (selective_cap bl)
      below pos
    simpa only [←Nat.mul_assoc,show (152:ℕ)*38=5776 by decide] using fee

#print axioms tail_comparison
#check @tail_comparison
end CollatzConjecture.TriplingClockTwoSelectiveTail


/-! Separate ordinary/arithmetic extension for a 2^16 critical tail.
Its later client may reuse an already-required global38 cover. The earlier
2^24 proof and all V1 source/receipt bytes remain unchanged.
-/
namespace CollatzConjecture.TriplingClockTwoSelectiveTail
open Function TriplingClockTwoPositiveGerm TriplingClockTwoSelectiveTail
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem upper16_word_checked :
    follow (fun _ => false) (6291419,6291456) upperWord=
      some (2985967,2985984) := by decide +kernel

theorem upper_prefix16 (q : ℕ) (hq : 0<q) :
    shortcutStep^[9] (32*(3*2^16*q-1)-5)=2^12*3^6*q-17 := by
  have h := follow_iterate upperWord (6291419,6291456) (2985967,2985984)
    (ordinaryOnly_sound upper_word_only) upper16_word_checked (q-1)
  have src : 32*(3*2^16*q-1)-5=6291419+6291456*(q-1) := by
    norm_num
    omega
  have dst : 2^12*3^6*q-17=2985967+2985984*(q-1) := by
    norm_num
    omega
  rw [src,dst]
  simpa only [upperWord,List.length_cons,List.length_nil,value] using h

theorem lower_budget16 (q : ℕ) (hq : 0<q) :
    38*(12288*q-1)<1048576*q-6 := by omega

theorem upper_budget16 (q : ℕ) (hq : 0<q) :
    38*(16384*q-1)<1048576*q-6 := by omega

theorem helper_budget16 (q : ℕ) (hq : 0<q) :
    26*q<1048576*q-6 := by omega

theorem parent16_off_discount (q : ℕ) (hq : 0<q) :
    (1048576*q-6)%576≠568 := by
  have hm : (1048576*q-6)%64=58 := by omega
  omega

#print axioms upper16_word_checked
#print axioms upper_prefix16
#print axioms lower_budget16
#print axioms upper_budget16
#print axioms helper_budget16
#print axioms parent16_off_discount
#check @upper_prefix16
end CollatzConjecture.TriplingClockTwoSelectiveTail


/-! Actual-import draft: the 2^16 tail uses the same global38 cover already
required by the final global client. This is separate from the no-target-cover
2^24 local result. No source of that earlier result is edited here.
This file awaits checking with the actual full canonical import graph.
-/
namespace CollatzConjecture.TriplingClockTwoSelectiveTail
open TriplingSelectiveValuationRank
set_option maxHeartbeats 4000000

private theorem parent16_floor (bl : List (ℕ × ℕ)) (q : ℕ) (hq : 0<q) :
    1048576*q-6 ≤ weight bl (1048576*q-6) := by
  rw [weight,if_neg (parent16_off_discount q hq)]
  unfold TriplingChargedClassRank.rank
  split <;> omega

/-- Three selective purchases close the wider tail under the already-required
global38 cover. Every purchase and interval uses the SAME original Below. -/
theorem tail_comparison16_of_cover {bl : List (ℕ × ℕ)}
    {t : TriplingLowClockTree.NCover}
    (checked : TriplingChargedClassRank.gSafe bl 38 38 t 2 1=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) (hq : 0<q)
    (below : TriplingAgreementBelowWith (weight bl) P (1048576*q-6)) :
    P (196608*q-1) ↔ P (32*(196608*q-1)-5) := by
  have floor := parent16_floor bl q hq
  have paid (n a b : ℕ) (ha : 6≤a) (hb : 2≤b) (sum : a+2*b≤26)
      (eqn : n+8=2^a*3^b*q) : weight bl n<weight bl (1048576*q-6) := by
    exact (minus_eight_price ha hb hq eqn).trans_lt
      ((Nat.mul_le_mul_right q sum).trans_lt ((helper_budget16 q hq).trans_le floor))
  have lo := rung_of_return (TriplingReceiverLadders.minus_one_return hp below)
    (3*q) (by omega)
    (paid _ 17 3 (by decide) (by decide) (by decide) (by norm_num; omega))
    (paid _ 6 10 (by decide) (by decide) (by decide) (by norm_num; omega))
  have ret := TriplingMinusEightReceiver.power_return hp below 6 (256*q)
    (by decide) (by omega) (by exact ⟨32*q,by ring⟩)
    (paid _ 11 6 (by decide) (by decide) (by decide) (by norm_num; omega))
  norm_num [←Nat.mul_assoc] at lo ret
  have upper := TriplingClockTwoPositiveGerm.iterate_label hp (upper_prefix16 q hq)
  norm_num [←Nat.mul_assoc] at upper
  have lowerInterval := TriplingChargedClassRank.interval_of checked hp (prices bl) below
    (by omega : 0<12288*q-1) ((lower_budget16 q hq).trans_le floor)
  have upperInterval := TriplingChargedClassRank.interval_of checked hp (prices bl) below
    (by omega : 0<16384*q-1) ((upper_budget16 q hq).trans_le floor)
  exact lo.trans (lowerInterval.trans (upperInterval.symm.trans (upper.trans ret).symm))

#print axioms tail_comparison16_of_cover
#check @tail_comparison16_of_cover
end CollatzConjecture.TriplingClockTwoSelectiveTail

namespace CollatzConjecture.TriplingClockTwoSelectiveTail

/-- Physical214 on the complete critical cylinder, at the explicit selective
rank and at its own original parent. No global interval certificate is assumed. -/
theorem physical_tail {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (ht : 2^24 ∣ 1+9*k)
    (below : TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight bl) P
      (10+144*k)) : P (5+72*k) ↔ P (101+1458*k) := by
  obtain ⟨q, eqt⟩ := ht
  norm_num at eqt
  have pq : 0<q := by omega
  have parent : 10+144*k=268435456*q-6 := by omega
  have lower : 2+27*k=50331648*q-1 := by omega
  have original : TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight bl) P
      (268435456*q-6) := by rwa [←parent]
  have paid := tail_comparison bl hp q pq original
  rw [←lower] at paid
  have left := TriplingClockTwoPositiveGerm.iterate_label hp (lower_normalize k)
  have right := TriplingClockTwoPositiveGerm.iterate_label hp (upper_normalize k)
  exact left.trans (paid.trans right)

theorem original_parent_tail {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (ht : 2^24 ∣ 1+9*k)
    (below : TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight bl) P
      (10+144*k)) : P (10+144*k) ↔ P (9*(10+144*k)-1) :=
  TriplingClockTwoPositiveGerm.physical_of_germ hp k (physical_tail hp ht below)

theorem physical_tail_progression (bl : List (ℕ × ℕ)) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight bl) P
      (10+144*(1864135+2^24*j))) :
    P (5+72*(1864135+2^24*j)) ↔ P (101+1458*(1864135+2^24*j)) := by
  apply physical_tail hp ?_ below
  exact ⟨1+9*j, by ring⟩

/-- A larger cylinder using the certificate already required globally. -/
theorem physical_tail_with_cover {bl : List (ℕ × ℕ)}
    {tree : TriplingLowClockTree.NCover}
    (checked : TriplingChargedClassRank.gSafe bl 38 38 tree 2 1=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (ht : 2^16 ∣ 1+9*k)
    (below : TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight bl) P
      (10+144*k)) : P (5+72*k) ↔ P (101+1458*k) := by
  obtain ⟨q, eqt⟩ := ht
  norm_num at eqt
  have pq : 0<q := by omega
  have parent : 10+144*k=1048576*q-6 := by omega
  have lower : 2+27*k=196608*q-1 := by omega
  have original : TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight bl) P
      (1048576*q-6) := by rwa [←parent]
  have paid := tail_comparison16_of_cover checked hp q pq original
  rw [←lower] at paid
  have left := TriplingClockTwoPositiveGerm.iterate_label hp (lower_normalize k)
  have right := TriplingClockTwoPositiveGerm.iterate_label hp (upper_normalize k)
  exact left.trans (paid.trans right)

noncomputable abbrev rank : ℕ → ℕ :=
  TriplingSelectiveValuationRank.weight TriplingClockTwoNine.marks

/-- The same nine physical indices at the new original-parent order. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D) ∈ TriplingClockTwoNine.profiles →
    TriplingClockTwoNine.Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

def RemainingOutsideTail (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D) ∈ TriplingClockTwoNine.profiles →
    TriplingClockTwoNine.Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) →
    ¬(g=2 ∧ d=1 ∧ D=4 ∧ 2^16 ∣ (u+3)/8) → (P u ↔ P v)

theorem complete_remaining {P : ℕ → Prop}
    (cert : TriplingClockTwoNine.Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : RemainingOutsideTail P) : Remaining P := by
  obtain ⟨tree, checked⟩ := cert
  intro d D g u v profile free adm ou ov shape below
  by_cases covered : g=2 ∧ d=1 ∧ D=4 ∧ 2^16 ∣ (u+3)/8
  · obtain ⟨rfl, rfl, rfl, hit⟩ := covered
    have admit : (2*u)%9=1 := by simpa only [pow_one] using adm
    have shaped : 81*u=1+4*v := by
      simpa only [show (3:ℕ)^4=81 by decide, show (2:ℕ)^2=4 by decide] using shape
    obtain ⟨k, rfl, rfl⟩ := TriplingClockTwoPositiveGerm.coordinates214 admit ov shaped
    have quotient : (5+72*k+3)/8=1+9*k := by omega
    rw [quotient] at hit
    have parent : 2^1*(5+72*k)=10+144*k := by ring
    rw [parent] at below
    exact physical_tail_with_cover checked hp hit below
  · exact low d D g u v profile free adm ou ov shape below covered

open private parameters free_false from Collatz.Community.Ledger.TriplingClockTwoNineReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement

/-- Retained reduction at one explicit rank. The old M9 global certificate
and every outside-cylinder callback remain explicit, unproved premises. -/
theorem collatz_of_outside_tail (cert : TriplingClockTwoNine.Certified)
    (low : RemainingOutsideTail ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  have filled := complete_remaining cert hp low
  obtain ⟨tree, passed⟩ := cert
  have free235 : TriplingChargedClassRank.permit TriplingClockTwoNine.marks (568,576)=true :=
    by decide +kernel
  apply TriplingSelectiveValuationRank.collatz passed free235 ?_ n pos
  intro b pb adm free below
  obtain ⟨d,u,g,v,pr⟩ := parameters pb adm free
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  have which := (TriplingClockTwoNine.free_iff_profile
    (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v) adm pr.halving_ge
    (finiteUpper_phase_cases d u) pr.upper).mp (free_false free)
  exact filled d _ g u v which free adm pr.odd_u pr.odd_v pr.upper below

#print axioms physical_tail
#print axioms original_parent_tail
#print axioms physical_tail_progression
#print axioms physical_tail_with_cover
#print axioms complete_remaining
#print axioms collatz_of_outside_tail
end CollatzConjecture.TriplingClockTwoSelectiveTail
