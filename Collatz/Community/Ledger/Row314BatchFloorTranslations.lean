import Collatz.Community.Ledger.Row314BatchFloorAllScales

namespace CollatzConjecture.Row314BatchFloorTranslations

open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314BatchFloorDoubling (M label normal)
open Row314BatchRetainedShield (stock)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private endpoints_labels endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private normal_value from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits

set_option exponentiation.threshold 10000
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

def shiftedScale (q s : ℕ) : Form := ⟨M*(s-q)-1,M*s⟩
abbrev shifted (q j : ℕ) : Form := shiftedScale q (2^j)

structure Translation where
  shift : ℕ
  precision : ℕ
  gap : ℕ
  leftClock : ℕ
  rightClock : ℕ

def Translation.Valid (a : Translation) : Prop :=
  a.shift < 2^a.precision ∧ a.gap+20 ≤ a.precision ∧
  2^a.leftClock ∣ M*2^a.precision ∧ 2^a.rightClock ∣ M*2^(a.precision-a.gap) ∧
  endpoint (shifted a.shift a.precision) a.leftClock =
  endpoint (normal (M*2^(a.precision-a.gap))) a.rightClock

instance (a : Translation) : Decidable a.Valid := by unfold Translation.Valid; infer_instance

private theorem shifted_value (q s z : ℕ) (size : q<s) :
    value (shiftedScale q s) z=M*(s*(z+1)-q)-1 := by
  have dv : s*(z+1)-q=(s-q)+s*z := by rw [Nat.mul_add,Nat.mul_one]; omega
  have pos : 0<M*(s-q) := by exact Nat.mul_pos (by decide) (by omega)
  rw [dv,Nat.mul_add]
  dsimp only [value,shiftedScale]
  rw [show (M*s)*z=M*(s*z) by ring]
  omega

/-- The signed prefix is certified by equality of two affine endpoints on all
positive lifts. The dyadic part is then bought at the same original caller. -/
theorem Translation.stock {a : Translation} (ok : a.Valid) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) {b x : ℕ} (pos : 0<x)
    (div : 2^a.precision ∣ x) (budget : M*2^64*x ≤ stock b) (below : Below stock P b) :
    label P (x-a.shift) ↔ label P x := by
  obtain ⟨q,rfl⟩ := div
  have qp : 0<q := by by_contra! no; simp [show q=0 by omega] at pos
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  obtain ⟨size,prec,lc,rc,eq⟩ := ok
  let small := 2^(a.precision-a.gap)
  have src : 0 < (shifted a.shift a.precision).constant := by
    change 0 < M*(2^a.precision-a.shift)-1
    have bnd := Nat.le_mul_of_pos_right M (by omega : 0 < 2^a.precision-a.shift)
    have : 2≤M := by decide
    omega
  have dst : 0 < (normal (M*small)).constant := by
    change 0 < M*small-1
    have bnd := Nat.le_mul_of_pos_right M (by dsimp [small]; positivity : 0 < small)
    have : 2≤M := by decide
    omega
  have lhs := (endpoints_labels inv (k:=z) src lc).1
  have rhs := (endpoints_labels inv (k:=z) dst rc).1
  rw [eq] at lhs
  have port := lhs.trans rhs.symm
  rw [shifted_value _ _ _ size,normal_value (Nat.mul_pos (by decide) (by dsimp [small]; positivity))] at port
  let v := 2^(a.precision-a.gap-20)*(z+1)
  have cv : 2^20*v=small*(z+1) := by
    dsimp only [v,small]
    rw [←Nat.mul_assoc,←pow_add,show 20+(a.precision-a.gap-20)=a.precision-a.gap by omega]
  have cx : 2^(20+a.gap)*v=2^a.precision*(z+1) := by
    dsimp only [v]
    rw [←Nat.mul_assoc,←pow_add,show 20+a.gap+(a.precision-a.gap-20)=a.precision by omega]
  have cost : M*2^70*(2^a.gap*2^14*v) ≤ Row314BatchRetainedShield.stock b := by
    calc
      _ = M*2^64*(2^(20+a.gap)*v) := by rw [pow_add]; ring
      _ ≤ _ := by rw [cx]; exact budget
  have span := Row314BatchFloorDoubling.stock_span inv (v:=v) (by dsimp [v]; positivity) cost below
  rw [cv,cx] at span
  exact (show label P (2^a.precision*(z+1)-a.shift) ↔ label P (small*(z+1)) by
    simpa only [label,Nat.mul_assoc] using port).trans span

def seven : Translation := ⟨7,605,291,665,374⟩
def eleven : Translation := ⟨11,360,201,420,219⟩

theorem seven_valid : seven.Valid := by decide +kernel
theorem eleven_valid : eleven.Valid := by decide +kernel

theorem stock_seven {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b x : ℕ} (pos : 0<x) (div : 2^605 ∣ x)
    (budget : M*2^64*x ≤ stock b) (below : Below stock P b) :
    label P (x-7) ↔ label P x := Translation.stock seven_valid inv pos div budget below

theorem stock_eleven {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b x : ℕ} (pos : 0<x) (div : 2^360 ∣ x)
    (budget : M*2^64*x ≤ stock b) (below : Below stock P b) :
    label P (x-11) ↔ label P x := Translation.stock eleven_valid inv pos div budget below

theorem odd_pair {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b x : ℕ} (pos : 0<x) (div : 2^605 ∣ x)
    (budget : M*2^64*x ≤ stock b) (below : Below stock P b) :
    label P (x-7) ↔ label P (x-11) :=
  (stock_seven inv pos div budget below).trans
    (stock_eleven inv pos ((pow_dvd_pow 2 (by decide : 360≤605)).trans div) budget below).symm

theorem scaled_odd_pair {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b x : ℕ} (pos : 0<x) (div : 2^605∣x) (r : ℕ)
    (budget : M*2^64*(2^r*x) ≤ stock b) (below : Below stock P b) :
    label P (x-7) ↔ label P (2^r*x-11) := by
  have lo := stock_seven inv pos div
    ((Nat.mul_le_mul_left (M*2^64) (Nat.le_mul_of_pos_left x (Nat.two_pow_pos r))).trans budget) below
  have small : 2^360∣2^r*x := dvd_mul_of_dvd_right
    ((pow_dvd_pow 2 (by decide : 360≤605)).trans div) _
  have hi := stock_eleven inv (Nat.mul_pos (Nat.two_pow_pos r) pos) small budget below
  obtain ⟨v,eq⟩ := (pow_dvd_pow 2 (by decide : 20≤605)).trans div
  have vp : 0<v := by omega
  have cost : M*2^70*(2^r*2^14*v) ≤ stock b := by
    rw [eq] at budget
    convert budget using 1
    ring
  have span := Row314BatchFloorDoubling.stock_span inv vp cost below
  rw [pow_add,Nat.mul_right_comm (2^20) (2^r) v,←eq,Nat.mul_comm x] at span
  exact lo.trans (span.trans hi.symm)

abbrev unitX : ℕ := 243*2^644
abbrev rayStride : ℕ := M*243*2^732
def caller : Form := ⟨rayStride-235468751769310492137290709323282379293294,rayStride⟩

private theorem lower_contact : endpoint caller 532=endpoint (shiftedScale 11 (64*unitX)) 450 :=
  by decide +kernel
private theorem upper_contact :
    endpoint (ThreeHeightSixGateCertificates.upper caller) 792=endpoint (shiftedScale 7 unitX) 704 :=
  by decide +kernel

private theorem address {m r : ℕ} (base : caller.constant%m=r) (step : caller.slope%m=0)
    (z : ℕ) : value caller z%m=r := by
  unfold value
  rw [Nat.add_mod,Nat.mul_mod,base,step]
  simp [←base]

theorem ray29_shield (z : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (value caller z) := by
  apply Row314CarrySixShield.direct
  let a := (caller.constant-5004055690642)/2972033482752
  let s := caller.slope/2972033482752
  have base : caller.constant=5004055690642+2972033482752*a := by decide +kernel
  have step : caller.slope=2972033482752*s := by decide +kernel
  have eq : value caller z=5004055690642+2972033482752*(a+s*z) := by
    unfold value; rw [base,step]; ring
  exact eq ▸ Row314RepriceLower.DirectImages.ray29 _

theorem ray29_odd_cores (z : ℕ) :
    (unitX*(z+1)-7)%2=1 ∧ (64*unitX*(z+1)-11)%2=1 ∧
    unitX*(z+1)-7 < 64*unitX*(z+1)-11 := by unfold unitX; omega

theorem ray29_stock {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : Below stock P (value caller z)) : Q P (value caller z) := by
  let x := unitX*(z+1)
  let fee := M*2^64*(64*unitX)
  have fit : M*2^64*(2^6*x) ≤ stock (value caller z) := by
    have base : fee ≤ 2^30*caller.constant := by decide +kernel
    have step : fee ≤ 2^30*caller.slope := by decide +kernel
    calc
      _ = fee*z+fee := by dsimp only [fee,x]; ring
      _ ≤ (2^30*caller.slope)*z+2^30*caller.constant := Nat.add_le_add (Nat.mul_le_mul_right z step) base
      _ = 2^30*value caller z := by unfold value; ring
      _ ≤ _ := oneLower _ (address (by decide) (by decide) z)
  have pair := scaled_odd_pair inv (x:=x) (by dsimp [x,unitX]; positivity)
    (dvd_mul_of_dvd_left (by decide +kernel : 2^605∣unitX) _) 6 fit below
  have lo := (endpoints_labels inv (f:=caller) (j:=532) (k:=z) (by decide) (by decide +kernel)).1
  have hi := (endpoints_labels inv (f:=caller) (j:=792) (k:=z) (by decide) (by decide +kernel)).2
  have lowPort := (endpoints_labels inv (f:=shiftedScale 11 (64*unitX)) (j:=450)
    (k:=z) (by decide +kernel) (by decide +kernel)).1
  have highPort := (endpoints_labels inv (f:=shiftedScale 7 unitX) (j:=704)
    (k:=z) (by decide +kernel) (by decide +kernel)).1
  rw [lower_contact] at lo
  rw [upper_contact] at hi
  have source := lo.trans lowPort.symm
  have target := hi.trans highPort.symm
  rw [shifted_value _ _ _ (by decide +kernel)] at source target
  have s : P (value caller z) ↔ label P (2^6*x-11) := by
    simpa only [x,label,Nat.mul_assoc,show (2:ℕ)^6=64 by decide] using source
  exact s.trans (pair.symm.trans target.symm)

/-- A whole actual caller progression, for the original Batch pricing and any
successor of this form. All gates use the induction hypothesis of this caller. -/
theorem ray29_pay {extra P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : Below (Row314BatchShieldCrossed.cost extra) P (value caller z)) :
    Q P (value caller z) :=
  ray29_stock inv z (Row314BatchShieldCrossed.stock_below (m:=2038431744) (r:=1744190866)
    (by decide +kernel) (address (by decide +kernel) (by decide +kernel) z) below)

abbrev commonUnit : ℕ := 243*2^353

/-- The shifts give explicit odd ports for the existing all-scales criterion.
After the free contacts the two normalized parameters differ by 96 powers of two. -/
theorem ray29_all_scales (z : ℕ) : Row314BatchFloorAllScales.Covered (value caller z) := by
  refine ⟨commonUnit*(z+1),96,0,Nat.mul_pos (by decide) (by omega),?_,?_,?_⟩
  · let fee := M*2^154*commonUnit
    have base : fee≤2^30*caller.constant := by decide +kernel
    have step : fee≤2^30*caller.slope := by decide +kernel
    calc
      _ = fee*z+fee := by change M*2^154*(commonUnit*(z+1))=_; dsimp only [fee]; ring
      _ ≤ (2^30*caller.slope)*z+2^30*caller.constant := Nat.add_le_add (Nat.mul_le_mul_right z step) base
      _ = 2^30*value caller z := by unfold value; ring
  · refine ⟨532,249,?_⟩
    have port : endpoint caller 532=endpoint (normal (M*(2^96*commonUnit))) 249 := by decide +kernel
    have eq := congrArg (fun f : Form => value f z) port
    rw [←endpoint_value caller 532 z (by decide +kernel),
        ←endpoint_value (normal (M*(2^96*commonUnit))) 249 z (by decide +kernel),
        normal_value (by decide +kernel)] at eq
    simpa only [Nat.mul_assoc] using eq
  · refine ⟨792,413,?_⟩
    have port : endpoint (ThreeHeightSixGateCertificates.upper caller) 792=
        endpoint (normal (M*commonUnit)) 413 := by decide +kernel
    have eq := congrArg (fun f : Form => value f z) port
    rw [←endpoint_value (ThreeHeightSixGateCertificates.upper caller) 792 z (by decide +kernel),
        ←endpoint_value (normal (M*commonUnit)) 413 z (by decide +kernel),
        upper_value caller z (by decide +kernel),normal_value (by decide +kernel)] at eq
    simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using eq

#print axioms Translation.stock
#print axioms stock_seven
#print axioms stock_eleven
#print axioms odd_pair
#print axioms scaled_odd_pair
#print axioms ray29_shield
#print axioms ray29_odd_cores
#print axioms ray29_pay
#print axioms ray29_all_scales

end CollatzConjecture.Row314BatchFloorTranslations
