import Collatz.Community.Ledger.TriplingJoint224225Seven

/-! Ordinary original-parent comparisons for the physical seven-profile row (3;2,5).
The local proofs retain the original ordinary declarations. The only import is
Sven's landed seven-profile interface, whose public marks define the joint rank. -/

namespace CollatzConjecture.Profile325OrdinaryRankAudit
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 1000000

local notation "joint" => TriplingJoint224225Seven.marks
local notation "m9" => TriplingClockTwoNine.marks

private theorem literal_permits : permit m9 (532,576)=true ∧ permit joint (532,576)=false ∧
    permit joint (82,576)=true ∧ permit joint (91,144)=true ∧ permit joint (46,144)=true := by
  decide +kernel

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : Form} {w : String} (ok : follow (fun _ => false) x (digits w)=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) (digits w) x y ok

private theorem from_u : follow (fun _ => false) (1123,2304) (digits "OOHH")=
    some (632,1296) := by decide +kernel
private theorem from_helper : follow (fun _ => false) (1684,3456) (digits "HHO")=
    some (632,1296) := by decide +kernel
private theorem from_reduced : follow (fun _ => false) (2131,4374) (digits "ODDIDDII")=
    some (15155,31104) := by decide +kernel

private theorem coordinates {u v : ℕ} (adm : (4*u)%9=1) (shape : 243*u=1+8*v)
    (tail : 32 ∣ v+1) : ∃ j, u=1123+2304*j ∧ v=34111+69984*j := by
  obtain ⟨q,hq⟩ := tail
  let d := (4*u)/9
  have da : 4*u=1+9*d := by dsimp [d]; omega
  have qa : 243*u+7=256*q := by omega
  have key : 2304*(35*q+4*d)=2304*(35*u)+(u+1181) := by
    clear * - qa da
    omega
  let j := 35*q+4*d-35*u-1
  have hu : u=1123+2304*j := by dsimp [j]; clear * - key; omega
  exact ⟨j,hu,by clear * - hu shape; omega⟩

/-- At every upper height at least five, one comparison at the actual helper
joins the physical lower arm to `(v+1)/16-1`. No interval is used. -/
private theorem reduced_upper {V : ℕ → ℕ} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v : ℕ} (adm : (4*u)%9=1) (shape : 243*u=1+8*v) (tail : 32 ∣ v+1)
    (below : TriplingAgreementBelowWith V P (4*u))
    (paid : V ((3*u-1)/2)<V (4*u)) : P u ↔ P ((v+1)/16-1) := by
  obtain ⟨j,rfl,rfl⟩ := coordinates adm shape tail
  have left := plain hp from_u j
  have middle := plain hp from_helper j
  have right := plain hp from_reduced j
  change P (1123+2304*j) ↔ P (632+1296*j) at left
  change P (1684+3456*j) ↔ P (632+1296*j) at middle
  change P (2131+4374*j) ↔ P (15155+31104*j) at right
  have idc : (3*(1123+2304*j)-1)/2=1684+3456*j := by omega
  rw [idc] at paid
  have gate := below (1684+3456*j) (by omega) (by omega) paid
  rw [show 9*(1684+3456*j)-1=15155+31104*j by omega] at gate
  rw [show (34111+69984*j+1)/16-1=2131+4374*j by omega]
  exact left.trans (middle.symm.trans (gate.trans right.symm))

private def directRate (c : Form) : ℕ :=
  if c.2%144=0 ∧ (c.1%144=91 ∨ c.1%144=46) then 1 else 152

private def directPaid (c : Form) : Bool :=
  decide (directRate c * c.1 < 208230796 ∧ directRate c * c.2 ≤ 301989888)

private theorem direct_lower : follow directPaid (52057699,75497472)
    (digits "OOHHHHHOOHHOOHOHOHODDROHODDRDIDRDIGH")=some (772096,1119744) := by decide +kernel
private theorem direct_upper : follow directPaid (6176767,8957952)
    (digits "ODDIDDDDIDIDROOHOHGOHHIDIIGHOHOOHOHHHOHHHHIIIIRDD")=some (772096,1119744) := by decide +kernel

private theorem split_cofactor {q s t : ℕ} (h : q+2187*s=1508+2187*t) :
    ∃ k, q=1508+2187*k := by
  have le : s≤t := by omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le le
  exact ⟨k,by omega⟩

private theorem admitted_cofactor {u q : ℕ} (adm : (4*u)%9=1) (eqn : 243*u+7=8388608*q) :
    ∃ k, q=1508+2187*k ∧ u=52057699+75497472*k := by
  let d := (4*u)/9
  have ed : 4*u=1+9*d := by dsimp [d]; omega
  have eq : 33554432*q=271+2187*d := calc
    33554432*q=4*(8388608*q) := by ring
    _=4*(243*u+7) := by rw [eqn]
    _=243*(4*u)+28 := by ring
    _=271+2187*d := by rw [ed]; ring
  have idq : q+2187*(6152413*q)=1508+2187*(401*d+49) := calc
    q+2187*(6152413*q)=401*(33554432*q) := by ring
    _=401*(271+2187*d) := by rw [eq]
    _=1508+2187*(401*d+49) := by ring
  obtain ⟨k,hq⟩ := split_cofactor idq
  have eu : 243*u+7=243*(52057699+75497472*k)+7 := calc
    243*u+7=8388608*q := eqn
    _=243*(52057699+75497472*k)+7 := by rw [hq]; ring
  exact ⟨k,hq,Nat.eq_of_mul_eq_mul_left (by decide : 0<243) (Nat.add_right_cancel eu)⟩

private theorem floor (bl : List (ℕ × ℕ)) (n : ℕ) : n ≤ rank bl n := by
  unfold rank
  split <;> omega

/-- The old M9 arm comparison at the ordinary rank only needs height five. -/
theorem m9_reduced {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (adm : (4*u)%9=1) (shape : 243*u=1+8*v) (tail : 32 ∣ v+1)
    (below : TriplingAgreementBelowWith (rank m9) P (4*u)) : P u ↔ P ((v+1)/16-1) := by
  apply reduced_upper hp adm shape tail below
  obtain ⟨j,hu,_⟩ := coordinates adm shape tail
  have price := prices m9 (532,576) (2+6*j) literal_permits.1
  change rank m9 (532+576*(2+6*j)) ≤ 532+576*(2+6*j) at price
  have hc : (3*u-1)/2=532+576*(2+6*j) := by clear * - hu; omega
  rw [hc]
  exact price.trans_lt ((show 532+576*(2+6*j)<4*u by clear * - hu; omega).trans_le (floor _ _))

private theorem at_permit {bl : List (ℕ × ℕ)} {r n : ℕ}
    (perm : permit bl (r,144)=true) (residue : n%144=r) : rank bl n≤n := by
  have h := TriplingChargedClassRank.prices bl (r,144) (n/144) perm
  have e : value (r,144) (n/144)=n := by
    simpa only [value,residue] using Nat.mod_add_div n 144
  rwa [e] at h

private theorem direct_price {bl : List (ℕ × ℕ)}
    (perm303 : permit bl (91,144)=true) (perm213 : permit bl (46,144)=true) (c : Form) (k : ℕ) :
    rank bl (value c k)≤directRate c * value c k := by
  unfold directRate
  split
  · rename_i cond
    rw [one_mul]
    obtain ⟨s,r|r⟩ := cond
    · exact at_permit perm303 (by
        change (c.1+c.2*k)%144=91
        rw [Nat.add_mod,Nat.mul_mod,s,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,r])
    · exact at_permit perm213 (by
        change (c.1+c.2*k)%144=46
        rw [Nat.add_mod,Nat.mul_mod,s,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,r])
  · unfold TriplingChargedClassRank.rank
    split <;> omega

private theorem direct_join {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (perm303 : permit bl (91,144)=true)
    (perm213 : permit bl (46,144)=true) {B : ℕ} (k : ℕ)
    (below : TriplingAgreementBelowWith (rank bl) P B) (funds : 208230796+301989888*k≤rank bl B) :
    P (52057699+75497472*k) ↔ P (6176767+8957952*k) := by
  have gate : ∀ c : Form, 0<value c k → value c k%9=1 → directPaid c=true →
      (P (value c k) ↔ P (9*value c k-1)) := by
    intro c pos adm ok
    have bounds : directRate c * c.1 < 208230796 ∧ directRate c * c.2 ≤ 301989888 := by
      simpa only [directPaid,decide_eq_true_eq] using ok
    have small : directRate c * value c k < 208230796+301989888*k := by
      change directRate c*(c.1+c.2*k)<_
      rw [Nat.mul_add,←Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le bounds.1 (Nat.mul_le_mul_right k bounds.2)
    exact below _ pos adm ((direct_price perm303 perm213 c k).trans_lt (small.trans_le funds))
  have left := walk_label hp gate (digits "OOHHHHHOOHHOOHOHOHODDROHODDRDIDRDIGH")
    (52057699,75497472) (772096,1119744) direct_lower
  have right := walk_label hp gate (digits "ODDIDDDDIDIDROOHOHGOHHIDIIGHOHOOHOHHHOHHHHIIIIRDD")
    (6176767,8957952) (772096,1119744) direct_upper
  exact left.trans right.symm


/-- At the same ordinary rank as the seven-profile classifier, the direct words
already compare the lower arm with the state after two four-height returns. -/
theorem joint_post_ladder {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (adm : (4*u)%9=1) (shape : 243*u=1+8*v) (tail : 2^20 ∣ v+1)
    (below : TriplingAgreementBelowWith (rank joint) P (4*u)) : P u ↔ P ((v+1)/256-1) := by
  obtain ⟨q,hq⟩ := tail
  change v+1=1048576*q at hq
  have eqn : 243*u+7=8388608*q := by clear * - shape hq; omega
  obtain ⟨k,eqQ,eqU⟩ := admitted_cofactor adm eqn
  have path := direct_join hp literal_permits.2.2.2.1 literal_permits.2.2.2.2 k below
    (by rw [show 208230796+301989888*k=4*u by clear * - eqU; omega]; exact floor _ _)
  rw [←eqU] at path
  rw [show (v+1)/256-1=6176767+8957952*k by clear * - hq eqQ; omega]
  exact path

/-- For either literal mask, the first four-height return asks for a helper
strictly above its physical parent in ordinary rank. -/
theorem first_ladder_rank {bl : List (ℕ × ℕ)} (perm : permit bl (460,576)=true)
    {u v : ℕ} (adm : (4*u)%9=1) (shape : 243*u=1+8*v) (tail : 32 ∣ v+1) :
    rank bl (4*u) < rank bl (18*(v+1)-8) := by
  obtain ⟨j,hu,_⟩ := coordinates adm shape tail
  have p := prices bl (460,576) (7+16*j) perm
  change rank bl (460+576*(7+16*j)) ≤ 460+576*(7+16*j) at p
  rw [show 460+576*(7+16*j)=4*u by clear * - hu; omega] at p
  exact p.trans_lt ((show 4*u < 18*(v+1)-8 by clear * - hu shape; omega).trans_le (floor _ _))

theorem parent_permits : permit m9 (460,576)=true ∧ permit joint (460,576)=true := by
  decide +kernel

#print axioms m9_reduced
#print axioms joint_post_ladder
#print axioms first_ladder_rank
#print axioms parent_permits
end CollatzConjecture.Profile325OrdinaryRankAudit

/-! Original-parent ordinary-rank returns for the physical clock-three (2,5) profile. -/
namespace CollatzConjecture.TriplingClockThreeTwoFiveOrdinaryReturn
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
local notation "joint" => TriplingJoint224225Seven.marks
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank
open Profile325OrdinaryRankAudit (coordinates)
set_option maxHeartbeats 1000000

private theorem floor (bl : List (ℕ × ℕ)) (n : ℕ) : n ≤ rank bl n := by
  unfold rank
  split <;> omega

private theorem upper_index {z : ℕ} (pos : 0<z) (nine : 9 ∣ z) (crest : 4096 ∣ 6561*z-1) :
    ∃ j, z=31329+36864*j := by
  obtain ⟨s,hs⟩ := nine
  obtain ⟨t,ht⟩ := crest
  have eq : 59049*s=1+4096*t := by omega
  have idq : s+4096*(50183*s)=3481+4096*(3481*t) := calc
    s+4096*(50183*s)=3481*(59049*s) := by ring
    _=3481*(1+4096*t) := by rw [eq]
    _=3481+4096*(3481*t) := by ring
  have le : 50183*s≤3481*t := by clear * - idq; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  exact ⟨j,by clear * - hs idq hj; omega⟩

private def oneGate (c : Form) : Bool := decide (c=(3916,4608))
private theorem crest_word : follow oneGate (205549568,241864704)
    (digits "HHHHHHHHHHHHIIDIDIDIIRDDD")=some (31328,36864) := by decide +kernel

/-- An ordinary descent from the eight-power crest. The sole purchased comparison
is at (z-1)/8, and uses the caller's price and its original Below. -/
theorem crest_receiver {V : ℕ → ℕ} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B z : ℕ} (pos : 0<z) (nine : 9 ∣ z) (crest : 4096 ∣ 6561*z-1)
    (below : TriplingAgreementBelowWith V P B) (paid : V ((z-1)/8)<V B) : P (6561*z-1) ↔ P (z-1) := by
  obtain ⟨j,hz⟩ := upper_index pos nine crest
  have ec : (z-1)/8=value (3916,4608) j := by change (z-1)/8=3916+4608*j; clear * - hz; omega
  rw [ec] at paid
  have path := walk_label hp (afford:=oneGate) (k:=j) (by
    intro c pc ac allowed
    have ec : c=(3916,4608) := by simpa only [oneGate,decide_eq_true_eq] using allowed
    subst c
    exact below _ pc ac paid) (digits "HHHHHHHHHHHHIIDIDIDIIRDDD") (205549568,241864704) (31328,36864) crest_word
  change P (205549568+241864704*j) ↔ P (31328+36864*j) at path
  rwa [show 205549568+241864704*j=6561*z-1 by clear * - hz; omega,
       show 31328+36864*j=z-1 by clear * - hz; omega] at path

/-- Moving along the two ordinary odd runs exposes the crest receiver at any
outer height r+8, with one actual helper price. -/
theorem eight_height_return {V : ℕ → ℕ} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (r q : ℕ) (pos : 0<q) (nine : 9 ∣ 3^r*q) (crest : 4096 ∣ 3^(r+8)*q-1)
    (below : TriplingAgreementBelowWith V P B) (paid : V ((3^r*q-1)/8)<V B) :
    P (2^(r+8)*q-1) ↔ P (2^r*q-1) := by
  have idp : 3^(r+8)*q=6561*(3^r*q) := by rw [pow_add]; norm_num; ring
  have eq := crest_receiver hp (Nat.mul_pos (pow_pos (by decide) _) pos) nine
    (by rwa [←idp]) below paid
  rw [←idp] at eq
  exact (iter_label hp (adaptive_odd_shift (r+8) q pos)).trans
    (eq.trans (iter_label hp (adaptive_odd_shift r q pos)).symm)

/-- At outer heights 20 and 21 the 460 helper is raw-affordable at B=4u.
The proof takes only the ordinary Below and the permit for that helper. -/
theorem physical_upper_crest {bl : List (ℕ × ℕ)} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (permit460 : permit bl (460,576)=true) {u v r q : ℕ} (height : r=12 ∨ r=13)
    (shape : 243*u=1+8*v) (upper : v+1=2^(r+8)*q) (crest : 4096 ∣ 3^(r+8)*q-1)
    (below : TriplingAgreementBelowWith (rank bl) P (4*u)) : P v ↔ P ((v+1)/256-1) := by
  have pos : 0<q := by by_contra! h; simp [show q=0 by omega] at upper
  have nine : 9 ∣ 3^r*q := by
    rcases height with rfl|rfl <;> exact dvd_mul_of_dvd_left (by decide) q
  have bind : 3^(r+8)*q=6561*(3^r*q) := by rw [pow_add]; norm_num; ring
  obtain ⟨j,hj⟩ := upper_index (Nat.mul_pos (pow_pos (by decide) _) pos) nine (by rwa [←bind])
  have p := prices bl (460,576) (6+8*j) permit460
  change rank bl (460+576*(6+8*j)) ≤ 460+576*(6+8*j) at p
  rw [show 460+576*(6+8*j)=(3^r*q-1)/8 by clear * - hj; omega] at p
  have small : (3^r*q-1)/8<4*u := by
    rcases height with rfl|rfl <;> norm_num at upper ⊢ <;> clear * - shape upper pos <;> omega
  have ret := eight_height_return hp r q pos nine crest below (p.trans_lt (small.trans_le (floor _ _)))
  have low : (v+1)/256=2^r*q := by
    rw [upper,pow_add]
    norm_num
    rw [show 2^r*256*q=2^r*q*256 by ring,Nat.mul_div_cancel _ (by decide : 0<256)]
  simpa only [←upper,Nat.add_sub_cancel,low] using ret

/-- The full direct ordinary joint comparison on both exposed crest phases. -/
theorem joint_crest {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v r q : ℕ}
    (adm : (4*u)%9=1) (height : r=12 ∨ r=13) (shape : 243*u=1+8*v)
    (upper : v+1=2^(r+8)*q) (crest : 4096 ∣ 3^(r+8)*q-1)
    (below : TriplingAgreementBelowWith (rank joint) P (4*u)) : P u ↔ P v := by
  have tail : 2^20 ∣ v+1 := by
    rcases height with rfl|rfl
    · exact ⟨q,upper⟩
    · exact ⟨2*q,by norm_num at upper ⊢; omega⟩
  exact (Profile325OrdinaryRankAudit.joint_post_ladder hp adm shape tail below).trans
    (physical_upper_crest hp Profile325OrdinaryRankAudit.parent_permits.2 height shape upper crest below).symm

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : Form}
    (w : String) (checked : follow (fun _ => false) x (digits w)=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) (digits w) x y checked

/-- Both arms of the entire physical row have the same ternary center. -/
theorem common_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (115+144*k) ↔ P ((1635+2048*k)-1)) ∧ (P (3493+4374*k) ↔ P (4*(1635+2048*k)-1)) := by
  have a := plain (x:=(115,144)) (y:=(1634,2048)) hp "DDDIDID" (by decide +kernel) k
  have b := plain (x:=(3493,4374)) (y:=(6539,8192)) hp "DIDIIIDDIDII" (by decide +kernel) k
  change P (115+144*k) ↔ P (1634+2048*k) at a
  change P (3493+4374*k) ↔ P (6539+8192*k) at b
  rw [show 1635+2048*k-1=1634+2048*k by omega,show 4*(1635+2048*k)-1=6539+8192*k by omega]
  exact ⟨a,b⟩

/-- The same unbounded ternary stripping on both arms uses only ordinary moves. -/
theorem common_ternary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k b q : ℕ}
    (shape : 1635+2048*k=3^b*q) : (P (115+144*k) ↔ P (2^b*q-1)) ∧
    (P (3493+4374*k) ↔ P (4*(2^b*q)-1)) := by
  have pos : 0<q := by by_contra! h; simp [show q=0 by omega] at shape
  obtain ⟨p,s⟩ := common_labels hp k
  rw [shape] at p s
  have c := iter_label hp (adaptive_odd_shift b q pos)
  have d := iter_label hp (adaptive_odd_shift b (4*q) (by clear * - pos; omega))
  rw [show 3^b*(4*q)=4*(3^b*q) by ring,show 2^b*(4*q)=4*(2^b*q) by ring] at d
  exact ⟨p.trans c.symm,s.trans d.symm⟩

private theorem ternary_index {k q : ℕ} (eq : 1635+2048*k=4782969*q) :
    ∃ j, k=3426081+4782969*j ∧ q=1467+2048*j := by
  have idq : k+4782969*(311*k+249)=3426081+4782969*(726320*q) := calc
    k+4782969*(311*k+249)=726320*(1635+2048*k)+3426081 := by ring
    _=726320*(4782969*q)+3426081 := by rw [eq]
    _=3426081+4782969*(726320*q) := by ring
  have le : 311*k+249≤726320*q := by clear * - idq; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  have hk : k=3426081+4782969*j := by clear * - hj idq; omega
  exact ⟨j,hk,by clear * - hk eq; omega⟩

private def wallet := pay joint 1973423116 2754990144

private theorem left_checked : follow wallet (24035327,33554432)
    (digits "OODDDGOOOHHOOHHHOOOOHHIDIIDGOHHHOHHHHIDDID")=some (779623930,1088391168) := by
  decide +kernel
private theorem right_checked : follow wallet (96141311,134217728)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIDDDGOOOHHOOHHH")=some (779623930,1088391168) := by
  decide +kernel

/-- Every outer height and every cofactor with 3^14 dividing the common center.
Five gates at raw free prices suffice at the original ordinary joint parent. -/
theorem joint_ternary_fourteen {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (inner : 3^14 ∣ 1635+2048*k)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*k))) :
    P (115+144*k) ↔ P (3493+4374*k) := by
  obtain ⟨q,hq⟩ := inner
  obtain ⟨p,s⟩ := common_ternary (b:=14) hp hq
  change 1635+2048*k=4782969*q at hq
  obtain ⟨j,hk,qj⟩ := ternary_index hq
  have funds : 1973423116+2754990144*j ≤ rank joint (4*(115+144*k)) := by
    rw [show 1973423116+2754990144*j=4*(115+144*k) by clear * - hk; omega]
    exact floor _ _
  have a := g_label hp (prices joint) funds below left_checked
  have b := g_label hp (prices joint) funds below right_checked
  change P (24035327+33554432*j) ↔ P (779623930+1088391168*j) at a
  change P (96141311+134217728*j) ↔ P (779623930+1088391168*j) at b
  change P (115+144*k) ↔ P (16384*q-1) at p
  rw [←Nat.mul_assoc] at s
  change P (3493+4374*k) ↔ P (65536*q-1) at s
  rw [show 16384*q-1=24035327+33554432*j by clear * - qj; omega] at p
  rw [show 65536*q-1=96141311+134217728*j by clear * - qj; omega] at s
  exact p.trans (a.trans (b.symm.trans s.symm))


private theorem twelfth_index {k q : ℕ} (eq : 1635+2048*k=531441*q) :
    ∃ j, k=237435+531441*j ∧ q=915+2048*j := by
  have idq : k+531441*(751*k+600)=237435+531441*(194879*q) := calc
    k+531441*(751*k+600)=194879*(1635+2048*k)+237435 := by ring
    _=194879*(531441*q)+237435 := by rw [eq]
    _=237435+531441*(194879*q) := by ring
  have le : 751*k+600≤194879*q := by clear * - idq; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  have hk : k=237435+531441*j := by clear * - hj idq; omega
  exact ⟨j,hk,by clear * - hk eq; omega⟩

private theorem paired_words {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B a s : ℕ}
    (i : ℕ) (budget : a+s*i≤rank joint B) (below : TriplingAgreementBelowWith (rank joint) P B)
    (x y z : Form) (left right : String)
    (lc : follow (pay joint a s) x (digits left)=some z)
    (rc : follow (pay joint a s) y (digits right)=some z) :
    P (value x i) ↔ P (value y i) :=
  (g_label hp (prices joint) budget below lc).trans (g_label hp (prices joint) budget below rc).symm

/-- At exact inner ternary height twelve both unit phases close, each with just
one ordinary 190 mod 576 helper. Every outer height is allowed. -/
theorem joint_ternary_exact_twelve {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k q : ℕ}
    (eq : 1635+2048*k=3^12*q) (unit : ¬3 ∣ q)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*k))) :
    P (115+144*k) ↔ P (3493+4374*k) := by
  obtain ⟨p,s⟩ := common_ternary (b:=12) hp eq
  obtain ⟨j,hk,qj⟩ := twelfth_index eq
  have nz : j%3≠0 := by
    intro h
    exact unit ⟨305+2048*(j/3),by clear * - qj h; omega⟩
  obtain ⟨i,hi|hi⟩ : ∃ i, j=1+3*i ∨ j=2+3*i := ⟨j/3,by clear * - nz; omega⟩
  · have funds : 442873036+918330048*i ≤ rank joint (4*(115+144*k)) := by
      rw [show 442873036+918330048*i=4*(115+144*k) by clear * - hk hi; omega]
      exact floor _ _
    have join := paired_words hp i funds below (12136447,25165824) (48545791,100663296) (737289211,1528823808)
      "OOOOOOOOOOOOHOHOHHHOOHHIDDDDDIIIDDIDIIDIIDII" "OOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIDGOHHOH" (by decide +kernel) (by decide +kernel)
    change P (12136447+25165824*i) ↔ P (48545791+100663296*i) at join
    rw [show 2^12*q-1=12136447+25165824*i by norm_num; clear * - qj hi; omega] at p
    rw [show 4*(2^12*q)-1=48545791+100663296*i by norm_num; clear * - qj hi; omega] at s
    exact p.trans (join.trans s.symm)
  · have funds : 748983052+918330048*i ≤ rank joint (4*(115+144*k)) := by
      rw [show 748983052+918330048*i=4*(115+144*k) by clear * - hk hi; omega]
      exact floor _ _
    have join := paired_words hp i funds below (20525055,25165824) (82100223,100663296) (526034735,644972544)
      "OOOOOOOO" "ODGOHHOHOOHOOHOOHHHOOOHOHHHODDIIDDDIDIDIIII" (by decide +kernel) (by decide +kernel)
    change P (20525055+25165824*i) ↔ P (82100223+100663296*i) at join
    rw [show 2^12*q-1=20525055+25165824*i by norm_num; clear * - qj hi; omega] at p
    rw [show 4*(2^12*q)-1=82100223+100663296*i by norm_num; clear * - qj hi; omega] at s
    exact p.trans (join.trans s.symm)

/-- The missing upper comparison in the ordinary joint classifier on the whole
3^14 inner tail of the original H>=20 row. The arithmetic condition can be
tested on the original lower arm as 3^16 dividing 128u-5. -/
theorem joint_ternary_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (adm : (4*u)%9=1) (shape : 243*u=1+8*v) (outer : 2^20 ∣ v+1)
    (inner : 3^16 ∣ 128*u-5) (below : TriplingAgreementBelowWith (rank joint) P (4*u)) :
    P v ↔ P ((v+1)/256-1) := by
  have p := Profile325OrdinaryRankAudit.joint_post_ladder hp adm shape outer below
  obtain ⟨j,hu,hv⟩ := coordinates adm shape (dvd_trans (by decide : 32 ∣ (2:ℕ)^20) outer)
  let k := 7+16*j
  have uk : u=115+144*k := by dsimp [k]; clear * - hu; omega
  have vk : v=3493+4374*k := by dsimp [k]; clear * - hv; omega
  obtain ⟨q,iq⟩ := inner
  have it : 3^14 ∣ 1635+2048*k := by
    refine ⟨q,?_⟩
    norm_num at iq ⊢
    clear * - uk iq
    omega
  rw [uk] at below
  have s := joint_ternary_fourteen hp k it below
  rw [←uk,←vk] at s
  exact s.symm.trans p

#print axioms crest_receiver
#print axioms eight_height_return
#print axioms physical_upper_crest
#print axioms joint_crest
#print axioms common_labels
#print axioms common_ternary
#print axioms joint_ternary_exact_twelve
#print axioms joint_ternary_fourteen
#print axioms joint_ternary_upper
end CollatzConjecture.TriplingClockThreeTwoFiveOrdinaryReturn

namespace CollatzConjecture.TriplingClockThreeTwoFiveOrdinaryThirteen
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
local notation "joint" => TriplingJoint224225Seven.marks
open TriplingClockThreeTwoFiveOrdinaryReturn (common_ternary)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open TriplingClockThreeTwoFiveOrdinaryReturn (paired_words floor)
set_option maxHeartbeats 1000000

private theorem index {k q : ℕ} (eq : 1635+2048*k=1594323*q) :
    ∃ j, k=237435+1594323*j ∧ q=305+2048*j := by
  have idq : k+1594323*(933*k+745)=237435+1594323*(726320*q) := calc
    k+1594323*(933*k+745)=726320*(1635+2048*k)+237435 := by ring
    _=726320*(1594323*q)+237435 := by rw [eq]
    _=237435+1594323*(726320*q) := by ring
  have le : 933*k+745≤726320*q := by clear * - idq; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  have hk : k=237435+1594323*j := by clear * - hj idq; omega
  exact ⟨j,hk,by clear * - hk eq; omega⟩

/-- One full unit phase and five progressions of the other unit phase. -/
def Covered (q : ℕ) : Prop := q%3=2 ∨ q%27=1 ∨ q%27=7 ∨ q%27=13 ∨ q%27=16 ∨ q%27=25

private theorem classes : ∀ a : Fin 27,
    ((305+2048*a.val)%3=2 ∨ (305+2048*a.val)%27=1 ∨ (305+2048*a.val)%27=7 ∨
      (305+2048*a.val)%27=13 ∨ (305+2048*a.val)%27=16 ∨ (305+2048*a.val)%27=25) →
    a.val%3=0 ∨ a.val%9=7 ∨ a.val=19 ∨ a.val=22 := by decide +kernel

private theorem split {j q : ℕ} (hq : q=305+2048*j) (cover : Covered q) :
    j%3=0 ∨ j%9=7 ∨ j%27=19 ∨ j%27=22 := by
  let a := j%27
  let t := j/27
  have ej : j=a+27*t := (Nat.mod_add_div j 27).symm
  have eq : q=(305+2048*a)+27*(2048*t) := by rw [hq,ej]; ring
  have e3 : q%3=(305+2048*a)%3 := by clear * - eq; omega
  have e27 : q%27=(305+2048*a)%27 := by clear * - eq; omega
  unfold Covered at cover
  rw [e3,e27] at cover
  have h := classes ⟨a,Nat.mod_lt _ (by decide)⟩ cover
  change a%3=0 ∨ a%9=7 ∨ a=19 ∨ a=22 at h
  dsimp [a] at h
  omega

private def ref (x : Form) (r m : ℕ) : Form := (x.1+x.2*r,x.2*m)
private theorem ref_value (x : Form) (r m i : ℕ) : value (ref x r m) i=value x (r+m*i) := by
  unfold ref value
  ring
private def owner : Form := (136763020,918330048)
private def low : Form := (2498559,16777216)
private def up : Form := (9994239,67108864)

private theorem one_case {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k q j : ℕ}
    (eq : 1635+2048*k=3^13*q) (hk : k=237435+1594323*j) (hq : q=305+2048*j)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*k)))
    (r m i : ℕ) (hj : j=r+m*i) (z : Form) (l h : String)
    (lc : follow (pay joint (ref owner r m).1 (ref owner r m).2) (ref low r m) (digits l)=some z)
    (hc : follow (pay joint (ref owner r m).1 (ref owner r m).2) (ref up r m) (digits h)=some z) :
    P (115+144*k) ↔ P (3493+4374*k) := by
  obtain ⟨left,right⟩ := common_ternary (b:=13) hp eq
  have funds : value (ref owner r m) i≤rank joint (4*(115+144*k)) := by
    rw [ref_value,←hj]
    change 136763020+918330048*j≤_
    rw [show 136763020+918330048*j=4*(115+144*k) by clear * - hk; omega]
    exact floor _ _
  have p := paired_words hp i funds below (ref low r m) (ref up r m) z l h lc hc
  rw [ref_value,ref_value,←hj] at p
  change P (2498559+16777216*j) ↔ P (9994239+67108864*j) at p
  rw [show 2^13*q-1=2498559+16777216*j by norm_num; clear * - hq; omega] at left
  rw [show 4*(2^13*q)-1=9994239+67108864*j by norm_num; clear * - hq; omega] at right
  exact left.trans (p.trans right.symm)

/-- Direct comparison at the original ordinary joint rank on every covered
exact inner-height-thirteen cofactor, with every outer height allowed. -/
theorem joint_thirteen {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k q : ℕ}
    (eq : 1635+2048*k=3^13*q) (cover : Covered q)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*k))) :
    P (115+144*k) ↔ P (3493+4374*k) := by
  obtain ⟨j,hk,hq⟩ := index eq
  rcases split hq cover with h|h|h|h
  · exact one_case hp eq hk hq below 0 3 (j/3) (by clear * - h; omega) (202383343,4076863488)
      "OOOODDDGOOOHHIDIIII" "ODGOHHIDIIGHOH" (by decide +kernel) (by decide +kernel)
  · exact one_case hp eq hk hq below 7 9 (j/9) (by clear * - h; omega) (32788343699,41278242816)
      "OOOOOOOOOOOOOHODDIIIIIIIIIIIIIDGOHHIDIIGHOHOOOOHODDII" "ODDIDGOHOOOHHHOOOOHODDIIIRHHHIIDDDGO" (by decide +kernel) (by decide +kernel)
  · exact one_case hp eq hk hq below 19 27 (j/27) (by clear * - h; omega) (58550667209,82556485632)
      "OOODDDGOOOHHIDI" "DIDGOHOHOOO" (by decide +kernel) (by decide +kernel)
  · exact one_case hp eq hk hq below 22 27 (j/27) (by clear * - h; omega) (135447220145,165112971264)
      "ODDIDGOHOOOHHHOOOOHODDIIIRHHHOOODDDDIDDDIDI" "ODDIIDDGOOHOHOHO" (by decide +kernel) (by decide +kernel)

private theorem units : ∀ a : Fin 27, a.val%3≠0 → 3*a.val≠12 → 3*a.val≠30 →
    3*a.val≠57 → 3*a.val≠66 → a.val%3=2 ∨ a.val=1 ∨ a.val=7 ∨ a.val=13 ∨ a.val=16 ∨ a.val=25 := by
  decide +kernel

/-- Combining the three internal ranges, only four explicitly named unit
progressions remain in the entire 3^12 tail. -/
theorem joint_from_twelve {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k Q : ℕ}
    (eq : 1635+2048*k=3^12*Q)
    (h12 : Q%81≠12) (h30 : Q%81≠30) (h57 : Q%81≠57) (h66 : Q%81≠66)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*k))) :
    P (115+144*k) ↔ P (3493+4374*k) := by
  by_cases d : 3 ∣ Q
  · obtain ⟨t,ht⟩ := d
    by_cases d2 : 3 ∣ t
    · obtain ⟨a,ha⟩ := d2
      apply TriplingClockThreeTwoFiveOrdinaryReturn.joint_ternary_fourteen hp k _ below
      exact ⟨a,by rw [eq,ht,ha]; ring⟩
    · have mod3 : (t%27)%3=t%3 := Nat.mod_mod_of_dvd t (by decide : 3 ∣ 27)
      have nz : (t%27)%3≠0 := fun h => d2 (Nat.dvd_of_mod_eq_zero (mod3.symm.trans h))
      have rem : Q%81=3*(t%27) := ht ▸ Nat.mul_mod_mul_left 3 t 27
      rw [rem] at h12 h30 h57 h66
      have allowed := units ⟨t%27,Nat.mod_lt _ (by decide)⟩ nz h12 h30 h57 h66
      change (t%27)%3=2 ∨ t%27=1 ∨ t%27=7 ∨ t%27=13 ∨ t%27=16 ∨ t%27=25 at allowed
      rw [mod3] at allowed
      have valid : Covered t := allowed
      exact joint_thirteen hp (q:=t) (by rw [eq,ht]; ring) valid below
  · exact TriplingClockThreeTwoFiveOrdinaryReturn.joint_ternary_exact_twelve hp eq d below

#print axioms joint_thirteen
#print axioms joint_from_twelve
end CollatzConjecture.TriplingClockThreeTwoFiveOrdinaryThirteen

namespace CollatzConjecture.TriplingJoint224225Seven325Ordinary
set_option maxHeartbeats 1000000

private theorem row_test : ∀ r : Fin 144, (4*r.val)%9=1 → (243*r.val)%16=9 → r.val=115 := by
  decide +kernel

private theorem row_coordinates {u v : ℕ} (adm : (4*u)%9=1) (ov : Odd v)
    (shape : 243*u=1+8*v) : ∃ k, u=115+144*k ∧ v=3493+4374*k := by
  obtain ⟨t,ht⟩ := ov
  have compatible (a m : ℕ) (hd : m ∣ 144) : (a*(u%144))%m=(a*u)%m := by
    rw [Nat.mul_mod a (u%144),Nat.mod_mod_of_dvd _ hd,←Nat.mul_mod]
  have nine : (4*(u%144))%9=1 := (compatible 4 9 (by decide)).trans adm
  have numeric : 243*u=9+16*t := by rw [shape,ht]; ring
  have residue : (243*u)%16=9 := by rw [numeric]; clear * -; omega
  have sixteen : (243*(u%144))%16=9 := (compatible 243 16 (by decide)).trans residue
  have ur := row_test ⟨u%144,Nat.mod_lt _ (by decide)⟩ nine sixteen
  change u%144=115 at ur
  have eq : u=115+144*(u/144) := by simpa only [ur] using (Nat.mod_add_div u 144).symm
  exact ⟨u/144,eq,by clear * - eq shape; omega⟩

/-- The physical (3;2,5) callback at the landed Seven rank, with the inner
hypothesis expressed on its original lower arm. Every outer height is allowed. -/
theorem physical_from_twelve {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v Q : ℕ}
    (adm : (4*u)%9=1) (ov : Odd v) (shape : 243*u=1+8*v) (inner : 128*u-5=3^14*Q)
    (h12 : Q%81≠12) (h30 : Q%81≠30) (h57 : Q%81≠57) (h66 : Q%81≠66)
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P (4*u)) : P u ↔ P v := by
  obtain ⟨k,hu,hv⟩ := row_coordinates adm ov shape
  have eq : 1635+2048*k=3^12*Q := by norm_num at inner ⊢; clear * - hu inner; omega
  rw [hu] at below
  rw [hu,hv]
  exact TriplingClockThreeTwoFiveOrdinaryThirteen.joint_from_twelve hp eq h12 h30 h57 h66 below

#print axioms physical_from_twelve
end CollatzConjecture.TriplingJoint224225Seven325Ordinary
