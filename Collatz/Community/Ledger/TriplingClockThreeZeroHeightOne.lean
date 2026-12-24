import Collatz.Community.Ledger.TriplingSelectiveValuationRank
import Collatz.Community.Ledger.TriplingReceiverLadders

/-! The internal negative-three tower in the external height-one band of303.
The SAME original Below and interval are used on both sides. This is not
a claim covering the complementary points of the height-one band. -/
namespace CollatzConjecture.TriplingClockThreeZeroHeightOne
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingSelectiveValuationRank (weight)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 1200000

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : Form} {w : String} (ok : follow (fun _ => false) x (digits w)=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (k:=k) (by intros; contradiction) (digits w) x y ok

private theorem lower_prefix : follow (fun _ => false) (11,32)
    (digits "OOHOH")=some (10,27) := by decide +kernel
private theorem lower_halves : follow (fun _ => false) (0,2097152)
    (digits "HHHHHHHHHHHHHHHHHHHHH")=some (0,1) := by decide +kernel
private theorem upper_prefix : follow (fun _ => false) (8388605,8388608)
    (digits "OHH")=some (3145727,3145728) := by decide +kernel

private theorem lower_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B q : ℕ} (shape : 27*B+23=67108864*q) : P B ↔ P q := by
  have residue : B%32=11 := by omega
  obtain ⟨k,hB⟩ : ∃ k, B=11+32*k := ⟨B/32,by omega⟩
  have pre:=plain hp lower_prefix k
  change P (11+32*k) ↔ P (10+27*k) at pre
  rw [←hB] at pre
  have eqn : 10+27*k=2097152*q := by omega
  rw [eqn] at pre
  have half:=plain hp lower_halves q
  simp only [value,zero_add,one_mul] at half
  exact pre.trans half

private theorem parent_floor {bl : List (ℕ × ℕ)} {B q : ℕ}
    (shape : 27*B+23=67108864*q) : B ≤ weight bl B := by
  have no : B%576≠568 := by omega
  rw [weight,if_neg no]
  unfold TriplingChargedClassRank.rank
  split <;> omega

/-- A reusable internal negative-three return. The four235 purchases all
use the original parent, with price bounds27q,30q,23q,26q. -/
theorem minus_three_return {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B q : ℕ}
    (below : TriplingAgreementBelowWith (weight bl) P B) (hq : 0 < q)
    (wallet : 30*q < weight bl B) :
    P (8388608*q-3) ↔ P (12288*q-1) := by
  have pre:=plain hp upper_prefix (q-1)
  change P (8388605+8388608*(q-1)) ↔ P (3145727+3145728*(q-1)) at pre
  rw [show 8388605+8388608*(q-1)=8388608*q-3 by omega,
      show 3145727+3145728*(q-1)=3145728*q-1 by omega] at pre
  have p1 : weight bl (56623104*q-8) ≤ 27*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (a:=21) (b:=3) (q:=q) (by decide) (by decide) hq
    norm_num
    omega
  have p2 : weight bl (60466176*q-8) ≤ 30*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (a:=10) (b:=10) (q:=q) (by decide) (by decide) hq
    norm_num
    omega
  have p3 : weight bl (3538944*q-8) ≤ 23*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (a:=17) (b:=3) (q:=q) (by decide) (by decide) hq
    norm_num
    omega
  have p4 : weight bl (3779136*q-8) ≤ 26*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (a:=6) (b:=10) (q:=q) (by decide) (by decide) hq
    norm_num
    omega
  have first:=TriplingReceiverLadders.minus_one_return hp below (48*q-1)
    (by
      rw [show 1179640+1179648*(48*q-1)=56623104*q-8 by omega]
      omega)
    (by
      rw [show 1259704+1259712*(48*q-1)=60466176*q-8 by omega]
      omega)
  rw [show 65535+65536*(48*q-1)=3145728*q-1 by omega,
      show 4095+4096*(48*q-1)=196608*q-1 by omega] at first
  have second:=TriplingReceiverLadders.minus_one_return hp below (3*q-1)
    (by
      rw [show 1179640+1179648*(3*q-1)=3538944*q-8 by omega]
      omega)
    (by
      rw [show 1259704+1259712*(3*q-1)=3779136*q-8 by omega]
      omega)
  rw [show 65535+65536*(3*q-1)=196608*q-1 by omega,
      show 4095+4096*(3*q-1)=12288*q-1 by omega] at second
  exact pre.trans (first.trans second)

/-- The complete internal tower, with every positive cofactor. -/
theorem comparison_at_cofactor {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B q : ℕ}
    (below : TriplingAgreementBelowWith (weight bl) P B) (hq : 0 < q)
    (shape : 27*B+23=67108864*q)
    (interval : ∀ x : ℕ, 0 < x → 38*x < B → (P x ↔ P 1)) :
    P B ↔ P (8388608*q-3) := by
  have floor:=parent_floor (bl:=bl) shape
  have low:=lower_label hp shape
  have high:=minus_three_return hp below hq (by omega)
  have left:=low.trans (interval q hq (by omega))
  have right:=high.trans (interval (12288*q-1) (by omega) (by omega))
  exact left.trans right.symm

/-- Every external303 height-one point whose internal negative-three
prefix has height at least23. Its complement remains a separate task. -/
theorem internal_tail {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B v : ℕ}
    (shape : 27*B=1+8*v) (tail : 2^23 ∣ v+3)
    (below : TriplingAgreementBelowWith (weight bl) P B)
    (interval : ∀ x : ℕ, 0 < x → 38*x < B → (P x ↔ P 1)) :
    P B ↔ P v := by
  obtain ⟨q,hq⟩:=tail
  norm_num at hq
  have positive : 0 < q := by omega
  have combined : 27*B+23=67108864*q := by omega
  have upper : v=8388608*q-3 := by omega
  rw [upper]
  exact comparison_at_cofactor hp below positive combined interval


private def quarterPermit (x : Form) : Bool :=
  decide (x=(3070,4608) ∨ x=(6139,9216) ∨ x=(10360,15552))

private theorem quarter_checked : follow quarterPermit (1023,1536)
    (digits "ODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII")=some (255,384) := by
  decide +kernel

/-- A two-height merger for every N divisible512 with N=1mod3.
The three purchased comparisons are213,303,235; each actual price is below
one unchanged original parent. This is not an induction at either helper. -/
theorem quarter_return {V : ℕ → ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (p213 : V (3070+4608*j) < V B)
    (p303 : V (6139+9216*j) < V B)
    (p235 : V (10360+15552*j) < V B) :
    P (1023+1536*j) ↔ P (255+384*j) := by
  apply walk_label hp (afford:=quarterPermit) (k:=j) ?_
    (digits "ODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII")
    (1023,1536) (255,384) quarter_checked
  intro c positive admitted allowed
  have cases : c=(3070,4608) ∨ c=(6139,9216) ∨ c=(10360,15552) := by
    simpa only [quarterPermit,decide_eq_true_eq] using allowed
  rcases cases with rfl|rfl|rfl
  · exact below _ positive admitted p213
  · exact below _ positive admitted p303
  · exact below _ positive admitted p235

private theorem upper_prefix_eighteen : follow (fun _ => false) (262141,262144)
    (digits "OHHI")=some (65535,65536) := by decide +kernel

private theorem lower_halves_sixteen : follow (fun _ => false) (0,65536)
    (digits "HHHHHHHHHHHHHHHH")=some (0,1) := by decide +kernel

/-- One discounted four-height ladder followed by the two-height merger.
The extra213/303 free-family prices are explicit and independently checkable. -/
theorem minus_three_return_eighteen {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (free213 : permit bl (3070,4608)=true)
    (free303 : permit bl (6139,9216)=true) {B q : ℕ}
    (below : TriplingAgreementBelowWith (weight bl) P B)
    (hq : 0 < q) (phase : q%3=1)
    (wallet : 24576*q < weight bl B) :
    P (262144*q-3) ↔ P (1024*q-1) := by
  have pre:=plain hp upper_prefix_eighteen (q-1)
  change P (262141+262144*(q-1)) ↔ P (65535+65536*(q-1)) at pre
  rw [show 262141+262144*(q-1)=262144*q-3 by omega,
      show 65535+65536*(q-1)=65536*q-1 by omega] at pre
  have p1 : weight bl (1179648*q-8) ≤ 21*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (a:=17) (b:=2) (q:=q) (by decide) (by decide) hq
    norm_num
    omega
  have p2 : weight bl (1259712*q-8) ≤ 24*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (a:=6) (b:=9) (q:=q) (by decide) (by decide) hq
    norm_num
    omega
  have ladder:=TriplingReceiverLadders.minus_one_return hp below (q-1)
    (by
      rw [show 1179640+1179648*(q-1)=1179648*q-8 by omega]
      omega)
    (by
      rw [show 1259704+1259712*(q-1)=1259712*q-8 by omega]
      omega)
  rw [show 65535+65536*(q-1)=65536*q-1 by omega,
      show 4095+4096*(q-1)=4096*q-1 by omega] at ladder
  let j := (8*q-2)/3
  have hj : 3*j=8*q-2 := by dsimp [j]; omega
  have c213 := TriplingSelectiveValuationRank.prices bl (3070,4608) j free213
  have c303 := TriplingSelectiveValuationRank.prices bl (6139,9216) j free303
  change weight bl (3070+4608*j) ≤ 3070+4608*j at c213
  change weight bl (6139+9216*j) ≤ 6139+9216*j at c303
  have c235 : weight bl (41472*q-8) ≤ 17*q := by
    apply TriplingSelectiveValuationRank.minus_eight_price
      (a:=9) (b:=4) (q:=q) (by decide) (by decide) hq
    norm_num
    omega
  have quarter := quarter_return hp below j (by omega) (by omega)
    (by
      rw [show 10360+15552*j=41472*q-8 by omega]
      omega)
  rw [show 1023+1536*j=4096*q-1 by omega,
      show 255+384*j=1024*q-1 by omega] at quarter
  exact pre.trans (ladder.trans quarter)

/-- The larger complete internal tower2^18|(v+3), under the same original
Below and interval. This still does not cover the entire externalH1 band. -/
theorem internal_tail_eighteen {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (free213 : permit bl (3070,4608)=true)
    (free303 : permit bl (6139,9216)=true) {B v : ℕ}
    (shape : 27*B=1+8*v) (tail : 2^18 ∣ v+3)
    (below : TriplingAgreementBelowWith (weight bl) P B)
    (interval : ∀ x : ℕ, 0 < x → 38*x < B → (P x ↔ P 1)) :
    P B ↔ P v := by
  obtain ⟨q,hq⟩:=tail
  norm_num at hq
  have pos : 0 < q := by omega
  have combined : 27*B+23=2097152*q := by omega
  have upper : v=262144*q-3 := by omega
  have phase : q%3=1 := by omega
  have no : B%576≠568 := by omega
  have floor : B ≤ weight bl B := by
    rw [weight,if_neg no]
    unfold TriplingChargedClassRank.rank
    split <;> omega
  have residue : B%32=11 := by omega
  obtain ⟨k,hB⟩ : ∃ k, B=11+32*k := ⟨B/32,by omega⟩
  have pre:=plain hp lower_prefix k
  change P (11+32*k) ↔ P (10+27*k) at pre
  rw [←hB] at pre
  have eqn : 10+27*k=65536*q := by omega
  rw [eqn] at pre
  have half:=plain hp lower_halves_sixteen q
  simp only [value,zero_add,one_mul] at half
  have lower : P B ↔ P q := pre.trans half
  have high:=minus_three_return_eighteen hp free213 free303 below pos phase (by omega)
  have left:=lower.trans (interval q pos (by omega))
  have right:=high.trans (interval (1024*q-1) (by omega) (by omega))
  rw [upper]
  exact left.trans right.symm

#print axioms minus_three_return
#print axioms comparison_at_cofactor
#print axioms internal_tail
#print axioms quarter_return
#print axioms minus_three_return_eighteen
#print axioms internal_tail_eighteen
end CollatzConjecture.TriplingClockThreeZeroHeightOne
