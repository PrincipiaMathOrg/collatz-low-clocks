import Collatz.Community.Ledger.TriplingSurvivingSourceTransfer
import Collatz.Community.Ledger.OneFamilyReduction

/-! The first physically smaller original 214 fee at the mixed minus-22 centre.
The companion finite census checks the original table incidence and minimality. -/
namespace CollatzConjecture.TriplingOriginalMinus22First214
open Function TriplingAffineRoute TriplingTowerForkRoute
open TriplingOneFamilySourceExcision TriplingBinarySurvivalRays
open private follow walk_label double_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private on_ray from Collatz.Community.Ledger.TriplingSurvivingSourceTransfer

set_option maxRecDepth 4096
set_option maxHeartbeats 200000

def parent (k : ℕ) := 10+144*k
def fee (k : ℕ) := 10+64*k
def carrier (k : ℕ) := 2+9*k
abbrev Original (uses : ℕ → ℕ → Prop) := Needed uses (fun n => ¬Survives n)

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b : Form} (w : String) (ok : follow (fun _ => false) a (digits w)=some b)
    (v : ℕ) : P (value a v) ↔ P (value b v) :=
  walk_label hp (afford:=fun _ => false) (k:=v) (by intros; contradiction) (digits w) a b ok

private theorem ray {k : ℕ} (binary : 16∣carrier k) (ternary : 9∣k) :
    ∃ j, k=126+144*j := by
  obtain ⟨a,rfl⟩ := ternary
  obtain ⟨t,ht⟩ := binary
  change 2+9*(9*a)=16*t at ht
  refine ⟨a/16,?_⟩
  omega

/-- Eighteen ordinary edges from B to the upper face of c. -/
theorem to_reverse_face {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k : ℕ} (binary : 16∣carrier k) (ternary : 9∣k) :
    P (parent k) ↔ P (9*fee k-1) := by
  obtain ⟨j,rfl⟩ := ray binary ternary
  have w := plain hp (a:=(18154,20736)) (b:=(72665,82944))
    "HOHHHHOODDDDDDIIDI" (by decide +kernel) j
  change P (18154+20736*j) ↔ P (72665+82944*j) at w
  have lo : parent (126+144*j)=18154+20736*j := by unfold parent; ring
  have hi : 9*fee (126+144*j)-1=72665+82944*j := by unfold fee; omega
  simpa only [lo,hi] using w

/-- The six forward steps after the reverse purchase reach the original carrier. -/
theorem fee_to_carrier {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (fee k) ↔ P (carrier k) :=
  plain hp (a:=(10,64)) (b:=(2,9)) "HOHHHO" (by decide +kernel) k

private theorem price {S : ℕ → Prop} {b c : ℕ} (smaller : c<b)
    (active : S c ∨ ¬S b) : supportRank S c<supportRank S b := by
  classical
  rcases active with paid|outside
  · by_cases parentPaid : S b <;> simp [supportRank,paid,parentPaid] <;> omega
  · by_cases helperPaid : S c <;> simp [supportRank,helperPaid,outside] <;> omega

/-- Purchase Q(c) from the literal Below at B and continue to r. -/
theorem paid_carrier {P : ℕ → Prop} {uses : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (binary : 16∣carrier k) (ternary : 9∣k)
    (active : Original uses (fee k) ∨ ¬Original uses (parent k))
    (below : TriplingAgreementBelowWith (supportRank (Original uses)) P (parent k)) :
    (P (parent k) ↔ P (fee k)) ∧ (P (parent k) ↔ P (carrier k)) := by
  obtain ⟨j,hj⟩ := ray binary ternary
  have sm : fee k<parent k := by rw [hj]; unfold fee parent; omega
  have legal : fee k%9=1 := by rw [hj]; unfold fee; omega
  have permit := below (fee k) (by unfold fee; omega) legal (price sm active)
  have lab := (to_reverse_face hp binary ternary).trans permit.symm
  exact ⟨lab,lab.trans (fee_to_carrier hp k)⟩

private theorem halves {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w : ℕ) :
    P (2^h*w) ↔ P w := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ,show 2^h*2*w=2*(2^h*w) by ring]
    exact (double_label hp _).trans ih

theorem paid_odd_coordinate {P : ℕ → Prop} {uses : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k h w : ℕ}
    (binary : 16∣carrier k) (ternary : 9∣k) (shape : carrier k=2^h*w)
    (active : Original uses (fee k) ∨ ¬Original uses (parent k))
    (below : TriplingAgreementBelowWith (supportRank (Original uses)) P (parent k)) :
    P (parent k) ↔ P w := by
  have lab := (paid_carrier hp binary ternary active below).2
  rw [shape] at lab
  exact lab.trans (halves hp h w)

theorem coordinate_price {k h w : ℕ} (high : 14≤h) (shape : carrier k=2^h*w) :
    0<w ∧ 196609*w<parent k := by
  have wp : 0<w := Nat.pos_of_ne_zero (by rintro rfl; simp [carrier] at shape)
  have factor : 16384≤2^h := Nat.pow_le_pow_right (by decide : 0<2) high
  have lower := Nat.mul_le_mul_right w factor
  rw [←shape] at lower
  unfold parent carrier at *
  clear * - lower wp
  exact ⟨wp,by omega⟩

/-- The unique remaining original requester in the audited parent cylinder falls at clock 13. -/
theorem row13_falls {k : ℕ} (binary : 128∣carrier k) :
    ¬Survives (4*parent k-1) := by
  obtain ⟨a,ha⟩ := binary
  have ap : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp [carrier] at ha)
  let j := a-1
  have hj : a=j+1 := by dsimp [j]; omega
  have n : 4*parent k-1=8103+8192*j := by unfold carrier at ha; unfold parent; omega
  intro live
  rw [n] at live
  have horizon : 13≤(8103+8192*j).size := by
    by_contra! bad
    have small := Nat.size_le.mp (show (8103+8192*j).size≤12 by omega)
    change 8103+8192*j<4096 at small
    omega
  have never := live 13 horizon
  rw [on_ray 13 8103 8192 j (by decide)] at never
  change 8103+8192*j≤6491+6561*j at never
  omega

theorem original_parent_absent {uses : ℕ → ℕ → Prop} {k : ℕ}
    (binary : 128∣carrier k) (onlyRow13 : ∀ n, uses n (parent k) → n=4*parent k-1) :
    ¬Original uses (parent k) := by
  rintro ⟨n,_,used,live⟩
  exact live ((onlyRow13 n used) ▸ row13_falls binary)

private theorem mersenne_survives (p : ℕ) : Survives (2^p-1) := by
  apply survives_crest (m:=0) (h:=p) (d:=0) (q:=1) (by decide)
  · intro i hi
    have iz : i=0 := by omega
    subst i; rfl
  · simp
  · simp only [Nat.add_zero]
    exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  · simp only [pow_zero,one_mul,mul_one]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_left (by decide : 2≤3) p) 1

/-- The exact literal row-262 incidence at the first fee. -/
def Row262Included (uses : ℕ → ℕ → Prop) : Prop :=
  ∀ j : ℕ, uses (68607+41472*j) (975754+589824*j)

theorem row262_member {uses : ℕ → ℕ → Prop} (record : Row262Included uses)
    (j p : ℕ) (power : 2^p=68608+41472*j) :
    Survives (68607+41472*j) ∧ Original uses (fee (15246+9216*j)) := by
  have eqn : 2^p-1=68607+41472*j := by rw [power]; omega
  have live := mersenne_survives p
  rw [eqn] at live
  have eqc : fee (15246+9216*j)=975754+589824*j := by unfold fee; ring
  rw [eqc]
  exact ⟨live,_,(by decide : 1<68607).trans_le (Nat.le_add_right _ _),record j,fun bad => bad live⟩

/-- On the cofinal power sequence, c has its original physical price and B reaches 1. -/
theorem power_purchase {P : ℕ → Prop} {uses : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (record : Row262Included uses)
    (j p : ℕ) (power : 2^p=68608+41472*j)
    (below : TriplingAgreementBelowWith (supportRank (Original uses)) P (parent (15246+9216*j))) :
    Original uses (fee (15246+9216*j)) ∧ (P (parent (15246+9216*j)) ↔ P 1) := by
  have retained := (row262_member record j p power).2
  have bin : 16∣carrier (15246+9216*j) := ⟨8576+5184*j,by unfold carrier; ring⟩
  have ter : 9∣15246+9216*j := ⟨1694+1024*j,by ring⟩
  have shape : carrier (15246+9216*j)=2^(p+1)*1 := by
    rw [pow_succ,power]; unfold carrier; ring
  exact ⟨retained,paid_odd_coordinate hp bin ter shape (Or.inl retained) below⟩

/-- The upper arm and 27k−1 meet after their respective fixed signed itineraries. -/
theorem upper_meet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (binary : 131072∣carrier k) : P (9*parent k-1) ↔ P (27*k-1) := by
  obtain ⟨u,hu⟩ := binary
  have up : 0<u := Nat.pos_of_ne_zero (by rintro rfl; simp [carrier] at hu)
  let j:=u-1
  have step : u=j+1 := by dsimp [j]; omega
  have upper := plain hp (a:=(18874169,18874368)) (b:=(708581,708588))
    "OHOOHOHOOHHHOHHOOHH" (by decide +kernel) j
  have lower := plain hp (a:=(393209,393216)) (b:=(708581,708588))
    "OHOOHOOHOOHOOHO" (by decide +kernel) j
  change P (18874169+18874368*j) ↔ P (708581+708588*j) at upper
  change P (393209+393216*j) ↔ P (708581+708588*j) at lower
  unfold carrier at hu
  have first : 9*parent k-1=18874169+18874368*j := by unfold parent; clear * - hu step; omega
  have second : 27*k-1=393209+393216*j := by clear * - hu step; omega
  rw [first,second]
  exact upper.trans lower.symm

/-- The 26 positive odd steps reach the same upper component and cost strictly less than B. -/
theorem upper_funded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k m : ℕ}
    (binary : 131072∣carrier k) (ternary : k=3^23*m) :
    0<2^26*m-1 ∧ 196609*(2^26*m-1)<parent k ∧
      (P (9*parent k-1) ↔ P (2^26*m-1)) := by
  have mp : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at ternary
    rw [ternary] at binary
    exact (by decide : ¬131072∣carrier 0) binary
  have odds := iter_label hp (adaptive_odd_shift 26 m mp)
  have mul : 27*k=3^26*m := by rw [ternary,←Nat.mul_assoc]; rfl
  have up := upper_meet hp binary
  rw [mul] at up
  refine ⟨?_,?_,up.trans odds.symm⟩
  · clear * - mp
    omega
  · unfold parent
    rw [ternary]
    clear * - mp
    omega

/-- Under the hosted 214 interval theorem, all positive n with 196609*n<B have the label of one. -/
private theorem interval_at_flagship {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B n : ℕ} (held : ∀ l, parent l<B → Comparison P (parent l))
    (pos : 0<n) (paid : 196609*n<B) : P n ↔ P 1 :=
  OneFamilyReduction.invariant_below_of_profile214 hp n
    (fun l hl => held l (hl.trans paid)) n pos le_rfl

/-- Full original flagship callback on the entire literal mixed cylinder. Only
comparisons at smaller parents of profile 214 are assumed. -/
theorem whole_flagship {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (binary : 2^17∣carrier k) (ternary : 3^23∣k)
    (held : ∀ l, parent l<parent k → Comparison P (parent l)) :
    (P (parent k) ↔ P 1) ∧ (P (9*parent k-1) ↔ P 1) ∧ Comparison P (parent k) := by
  obtain ⟨u,hu⟩ := binary
  obtain ⟨m,hm⟩ := ternary
  have bin : 16∣carrier k := ⟨8192*u,by rw [hu]; ring⟩
  have ter : 9∣k := ⟨3^21*m,by rw [hm,←Nat.mul_assoc]; rfl⟩
  obtain ⟨a,ha⟩ := ter
  have same : fee k=parent (4*a) := by unfold fee parent; rw [ha]; ring
  have small : fee k<parent k := by
    obtain ⟨v,hv⟩ := ray bin ⟨a,ha⟩
    rw [hv]; unfold fee parent; omega
  have feeLabel := held (4*a) (same ▸ small)
  rw [←same] at feeLabel
  have physical := ((to_reverse_face hp bin ⟨a,ha⟩).trans feeLabel.symm).trans (fee_to_carrier hp k)
  rw [hu] at physical
  have low := physical.trans (halves hp 17 u)
  obtain ⟨upos,ufits⟩ := coordinate_price (by decide : 14≤17) hu
  have ylow := low.trans (interval_at_flagship hp held upos ufits)
  obtain ⟨yp,yfits,upper⟩ := upper_funded hp ⟨u,hu⟩ hm
  have yhigh := upper.trans (interval_at_flagship hp held yp yfits)
  exact ⟨ylow,yhigh,ylow.trans yhigh.symm⟩

/-- The flagship rank charges every 214 parent its physical value. -/
theorem whole_flagship_rank {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (binary : 2^17∣carrier k) (ternary : 3^23∣k)
    (below : TriplingAgreementBelowWith (supportRank (fun c => c%144=10)) P (parent k)) :
    (P (parent k) ↔ P 1) ∧ (P (9*parent k-1) ↔ P 1) ∧ Comparison P (parent k) := by
  apply whole_flagship hp binary ternary
  intro l smaller
  have lo : parent l%144=10 := by unfold parent; omega
  have hi : parent k%144=10 := by unfold parent; omega
  apply below (parent l) (by unfold parent; omega) (by unfold parent; omega)
  simpa only [supportRank,ite_eq_left lo,ite_eq_left hi] using smaller

/-- At an original sparse parent outside S, its actual wallet 1769481*B
supplies every physically smaller 214 comparison under the same Below. -/
theorem whole_sparse_outside {P : ℕ → Prop} {uses : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (binary : 2^17∣carrier k) (ternary : 3^23∣k)
    (absent : ¬Original uses (parent k))
    (below : TriplingAgreementBelowWith (supportRank (Original uses)) P (parent k)) :
    (P (parent k) ↔ P 1) ∧ (P (9*parent k-1) ↔ P 1) ∧ Comparison P (parent k) := by
  apply whole_flagship hp binary ternary
  intro l smaller
  exact below _ (by unfold parent; omega) (by unfold parent; omega) (price smaller (Or.inr absent))

theorem whole_original_table {P : ℕ → Prop} {uses : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (binary : 2^17∣carrier k) (ternary : 3^23∣k)
    (onlyRow13 : ∀ n, uses n (parent k) → n=4*parent k-1)
    (below : TriplingAgreementBelowWith (supportRank (Original uses)) P (parent k)) :
    (P (parent k) ↔ P 1) ∧ (P (9*parent k-1) ↔ P 1) ∧ Comparison P (parent k) := by
  obtain ⟨u,hu⟩ := binary
  have bin : 128∣carrier k := ⟨1024*u,by rw [hu]; ring⟩
  exact whole_sparse_outside hp ⟨u,hu⟩ ternary (original_parent_absent bin onlyRow13) below

#print axioms to_reverse_face
#print axioms fee_to_carrier
#print axioms paid_carrier
#print axioms paid_odd_coordinate
#print axioms coordinate_price
#print axioms row13_falls
#print axioms original_parent_absent
#print axioms row262_member
#print axioms power_purchase
#print axioms upper_meet
#print axioms upper_funded
#print axioms whole_flagship
#print axioms whole_flagship_rank
#print axioms whole_sparse_outside
#print axioms whole_original_table

end CollatzConjecture.TriplingOriginalMinus22First214
