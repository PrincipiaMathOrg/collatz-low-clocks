import Collatz.Community.Ledger.PowerWindowTariff
import Collatz.Community.Ledger.PowerWindowDense
import Collatz.Community.Ledger.Row314Ray40ThreeGates

/-!
# The power-window thread at the original price

For C in the original ternary progression, B and F are the buyer
and a companion-five helper. Their ordinary arms hit the exact
labels C, 9C−1 and 2C+1. When 4^10000 divides C, both C and
2C+1 visit the cheap interval before the shared low bits run out.
-/
namespace CollatzConjecture.PowerWindowInterior
open Function
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Source)
open Row314BatchRetainedShield (stock K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314FundedBasin (Path Covered of_meets)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits

set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 40000

variable {b c h q t x y j : ℕ}
def C (t : ℕ) := 11137921367446976 + 16677181699666569*t
def B (t : ℕ) := 1975610867337658450 + 2958148142320582656*t
def F (t : ℕ) := 2043695462523952698740530 + 3060093480899530098475008*t
def Marked (b : ℕ) :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra b

theorem split (t : ℕ) :
    shortcutStep^[36] (B t)=9*C t-1 ∧ shortcutStep^[36] (9*B t-1)=C t := by
  constructor
  · have a : shortcutStep^[36] 1975610867337658450=100241292307022783 := by decide +kernel
    have s : shortcutSlope 36 1975610867337658450=3^20 := by decide +kernel
    rw [show B t=1975610867337658450+2^36*(3^16*t) by unfold B;norm_num;omega,
      shortcutIterate_add_pow,a,s]
    unfold C
    norm_num
    omega
  have a : shortcutStep^[36] 17780497806038926049=11137921367446976 := by decide +kernel
  have s : shortcutSlope 36 17780497806038926049=3^16 := by decide +kernel
  rw [show 9*B t-1=17780497806038926049+2^36*(3^18*t) by unfold B;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  unfold C
  norm_num
  omega

theorem contact (t : ℕ) :
    shortcutStep^[74] (F t)=2*C t+1 ∧ shortcutStep^[75] (9*F t-1)=9*C t-1 := by
  constructor
  · have a : shortcutStep^[74] 2043695462523952698740530=22275842734893953 := by decide +kernel
    have s : shortcutSlope 74 2043695462523952698740530=3^30 := by decide +kernel
    rw [show F t=2043695462523952698740530+2^74*(162*t) by unfold F;norm_num;omega,
      shortcutIterate_add_pow,a,s]
    unfold C
    norm_num
    omega
  have a : shortcutStep^[75] 18393259162715574288664769=100241292307022783 := by decide +kernel
  have s : shortcutSlope 75 18393259162715574288664769=3^30 := by decide +kernel
  rw [show 9*F t-1=18393259162715574288664769+2^75*(729*t) by unfold F;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  unfold C
  norm_num
  omega

theorem address (hp : 2^28 ∣ C t) :
    B t%794071845499378503449051136=63303236292384685072318546 := by
  obtain ⟨u,h⟩:=hp
  have e : t+268435456*(6691697804834658+10019702643678122*t)=
      21399616+268435456*(161276857*u) := by
    calc
      _ = 21399616+161276857*C t := by unfold C;ring
      _ = _ := by rw [h];ring
  have f:=congrArg (·%268435456) e
  simp only [Nat.add_mul_mod_self_left] at f
  have z:=Nat.mod_add_div t 268435456
  rw [f] at z
  have v : B t=63303236292384685072318546+794071845499378503449051136*(t/268435456) := by
    calc
      B t = B (21399616+268435456*(t/268435456)) := congrArg B z.symm
      _ = _ := by unfold B;ring
  rw [v,Nat.add_mul_mod_self_left]

theorem donor (t : ℕ) : Row314JointInterior.Donors (F t) := by
  refine ⟨_,.b41472_37042Path,_,List.mem_singleton_self _,?_⟩
  change F t%301989888=571723570%301989888
  unfold F;omega

theorem live (five : b%2304=2098) : ThreeRow224Price.Live b := by
  refine ⟨.inr (.inr ⟨b/288,by omega,?_⟩),.inr (by omega)⟩
  rintro (l|l|⟨g,w,e,_⟩)
  · norm_num at l;omega
  · norm_num at l;omega
  have a : 4^11 ∣ 4^(g+11)*w :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega : 11≤ g+11)) _
  obtain ⟨v,z⟩:=a
  norm_num at z
  omega

theorem floor (t : ℕ) : stock (F t)=F t := by
  have five : F t%2304=2098 := by unfold F;omega
  have good : ¬Row314OwnThreeFourFive.Raised (F t) := by
    unfold Row314OwnThreeFourFive.Raised F
    omega
  have low : Row314StratifiedPrice.Floor LowDonors (F t) :=
    .inl (.inr (.inl (donor t)))
  have keep : Keep (F t) :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inl low)
  change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ _ = _
  rw [ThreeRow314Price.at_open314 (live five) (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega),
    Row314StratifiedPrice.at_floor _ five good keep low, one_mul]

theorem fee_lt (off : ¬Marked (B t)) : old (F t)< old (B t) := by
  classical
  have eq : old (B t)=K*stock (B t) := Row314CostlyTerminalLift.at_retained off
  have lim : F t<2^30*B t := by unfold F B;norm_num;omega
  have low:=oneLower (B t) (by unfold B;omega)
  have fine : stock (F t)< stock (B t) := by rw [floor];exact lim.trans_le low
  rw [eq]
  exact lt_of_le_of_lt (Row314BatchMixedPrice.ceiling Extra _)
    (Nat.mul_lt_mul_of_pos_left fine (Nat.succ_pos _))

/-- The same clock shrinks the two endpoints to the physical interval. -/
theorem double (x : ℕ) : shortcutStep (2*x)=x := by
  have h : Even (2*x):=⟨x,by omega⟩
  rw [shortcutStep,ite_eq_left h];omega

theorem lap (z : ℕ) : shortcutStep^[2] (4*z+1)=3*z+1 := by
  have h : ¬Even (4*z+1) := by rintro ⟨y,r⟩;omega
  have e : shortcutStep (4*z+1)=2*(3*z+1) := by
    rw [shortcutStep,ite_eq_right h];omega
  change shortcutStep (shortcutStep (4*z+1))=_
  rw [e,double]

theorem powers (j u : ℕ) : shortcutStep^[2*j] (4^j*u)=u := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,iterate_add_apply,pow_succ',Nat.mul_assoc]
    have e (x : ℕ) : shortcutStep^[2] (4*x)=x := by
      change shortcutStep (shortcutStep (4*x))=x
      rw [show 4*x=2*(2*x) by omega,double,double]
    rw [e,ih]

theorem positive_cycle (j u : ℕ) :
    shortcutStep^[2*j] (2*(4^j*u)+1)=2*(3^j*u)+1 := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*j) 2,iterate_add_apply,pow_succ,pow_succ,
      show 2*(4^j*4*u)+1=2*(4^j*(4*u))+1 by ring,ih,
      show 2*(3^j*(4*u))+1=4*(2*(3^j*u))+1 by ring,lap]
    ring

theorem constant : 2^4096*(196609*(3*3^10000))≤4^10000 := by decide +kernel

theorem small {u : ℕ} (p : 0< u) :
    u ≤ 2*(3^10000*u)+1 ∧
    2^4096*(196609*(2*(3^10000*u)+1))≤4^10000*u := by
  have w : u≤3^10000*u := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  constructor
  · omega
  have e : 2*(3^10000*u)+1 ≤ 3*3^10000*u := by rw [Nat.mul_assoc 3];omega
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)).trans
    (by simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right u constant))

theorem budget (t : ℕ) : C t≤ B t ∧ B t≤ previous (B t) ∧ B t≤ old (B t) := by
  have pay : B t≤ old (B t) :=
    Row314BatchMixedPrice.physical Extra (by unfold B;omega)
  exact ⟨by unfold C B;omega, Row314PrepaidRank.physical pay,pay⟩

theorem along {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem comparison {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (exactQ : Q P (F t)) (short : P (2*C t+1) ↔ P (C t)) : Q P (B t) := by
  have lo : P (B t) ↔ P (9*F t-1) := by
    rw [along inv 36 (B t),along inv 75 (9*F t-1),(split t).1,(contact t).2]
  have hi : P (F t) ↔ P (9*B t-1) := by
    rw [along inv 74 (F t),along inv 36 (9*B t-1),(split t).2,(contact t).1]
    exact short
  exact lo.trans (exactQ.symm.trans hi)

def Deep (t : ℕ) := 4^10000 ∣ C t

theorem deep_address (deep : Deep t) :
    B t%794071845499378503449051136=63303236292384685072318546 := by
  apply address
  have e : (4:ℕ)^10000=2^(2*10000) := (pow_mul 2 2 10000).symm
  exact dvd_trans (e.symm ▸ (Nat.pow_dvd_pow 2 (by decide : 28≤2*10000))) deep

theorem ends (deep : Deep t) :
    ∃ u v, 0< u ∧ u≤ v ∧ shortcutStep^[20000] (C t)=u ∧
      shortcutStep^[20000] (2*C t+1)=v ∧ 2^4096*(196609*v)≤ B t := by
  obtain ⟨u,r⟩:=deep
  have p : 0< u := by
    by_contra! h
    have eu : u=0 := by omega
    rw [eu,mul_zero] at r
    unfold C at r
    omega
  have s:=small p
  refine ⟨u,_,p,s.1,?_,?_,?_⟩
  · rw [r]
    exact powers 10000 u
  · rw [r]
    exact positive_cycle 10000 u
  exact s.2.trans (r ▸ (budget t).1)

theorem literal (deep : Deep t) (off : ¬Marked (B t)) :
    Row314CertifiedBudgetRank.Supports old (B t) (old (B t)) := by
  intro P inv below
  have f : Q P (F t) :=
    below _ (by unfold F;omega) (by unfold F;omega) (fee_lt off)
  apply comparison inv f
  obtain ⟨u,v,p,l,a,b,w⟩:=ends deep
  rw [along inv 20000 (2*C t+1),along inv 20000 (C t),a,b]
  exact Row314GlobalLinearPrice.compare (W:=old) inv
    (fun k => Row314GlobalLinearPrice.old_price _) (Nat.two_pow_pos _)
    (w.trans (budget t).2.2) below (p.trans_le l) le_rfl p l

theorem paid (deep : Deep t) (off : ¬Marked (B t)) :
    Row314CertifiedBudgetRank.Supports previous (B t) (previous (B t)) :=
  fun P inv => (Row314PrepaidRank.step_iff inv _).mp (literal deep off P inv)

theorem rank_paid (deep : Deep t) (off : ¬Marked (B t))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Below Row314ResidualBuyerRank.rank P (B t) → Q P (B t) :=
  (Row314CertifiedBudgetRank.step_iff (W:=previous) (M:=fun c => ¬Row314ResidualBuyerRank.Live c)
    inv _).mp (paid deep off P inv)

theorem covered (deep : Deep t) (off : ¬Marked (B t)) :
    Covered previous (B t) (previous (B t)) := by
  obtain ⟨u,v,p,l,a,_,w⟩:=ends deep
  have link := (Row314FundedBasin.supports_iff_path ..).mp (paid deep off)
  have last : Path previous (previous (B t)) (9*B t-1) u := by
    apply of_meets
    exact ⟨20000+36,0,by rw [iterate_add_apply,(split t).2,a];rfl⟩
  refine ⟨u,u,Relation.EqvGen.trans _ _ _ link last,last,p,p,?_⟩
  rw [max_self]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)).trans
    (w.trans (budget t).2.1)

theorem no_source (deep : Deep t) (off : ¬Marked (B t)) (eq : parent h=B t) :
    ¬Source h := by
  intro src
  have g:=src.gap
  rw [eq] at g
  exact Row314ExternalFrontier.gap_iff.mp g (covered deep off)

/-- Original coordinates on the complete ray, including non-powers. -/
def ray (v : ℕ) := 126768278387294290+184884258895036416*v
def upper (v : ℕ) := 11434924882485926+16677181699666569*v
def Window (b : ℕ) := ∃ v, b=ray v ∧ 2^20004 ∣ upper v

theorem write_ray {v x : ℕ} (e : upper v=16*x) :
    ∃ t, ray v=B t ∧ C t=x := by
  have f := congrArg (·%16) e
  change upper v % 16 = 16*x%16 at f
  rw [upper,Nat.add_mod,Nat.mul_mod 16677181699666569 v,Nat.mul_mod_right] at f
  norm_num at f
  have r : v%16=10 := by clear e;omega
  have m:=Nat.mod_add_div v 16
  rw [r] at m
  refine ⟨v/16,?_,?_⟩
  · exact (congrArg ray m).symm.trans (by unfold ray B;ring)
  have id : upper (10+16*(v/16))=16*C (v/16) := by unfold upper C;ring
  rw [m,e] at id
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<16) id.symm

theorem coordinates (w : Window b) : ∃ t, b=B t ∧ Deep t := by
  obtain ⟨v,h,z,y⟩:=w
  have a : upper v=16*(4^10000*z) := by
    rw [y, ←Nat.mul_assoc,show (2:ℕ)^20004=16*4^10000 by decide +kernel]
  obtain ⟨t,hb,hc⟩:=write_ray a
  exact ⟨t,h.trans hb,z,hc⟩

theorem remove (w : Window (parent h)) : ¬Source h := by
  obtain ⟨t,e,d⟩:=coordinates w
  exact no_source d (PowerWindowTariff.unmarked Extra (deep_address d)) e

theorem buy (w : Window b) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Below Row314ResidualBuyerRank.rank P b → Q P b := by
  obtain ⟨t,rfl,d⟩:=coordinates w
  exact rank_paid d (PowerWindowTariff.unmarked Extra (deep_address d)) inv

theorem all_exponents (q : ℕ) : Window (PowerWindowDense.buyer q) := by
  obtain ⟨v,_,e,r⟩:=PowerWindowDense.ray q
  refine ⟨v,r,?_⟩
  have l : 20004 ≤ 4660752673333329+11118121133111046*q := by omega
  change 2^20004 ∣ 11434924882485926+3^34*v
  rw [←e]
  exact Nat.pow_dvd_pow _ l

theorem excluded (q : ℕ) : ¬Source (PowerWindowDense.index q) :=
  remove (all_exponents q)

open Row314ResidualBuyerRank (rank Purchased)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)

def Remaining (P : ℕ → Prop) :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    ¬Window (parent h) → Below rank P (parent h) → Q P (parent h)

theorem remaining (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ Remaining P := by
  constructor
  · intro f h a b c _
    exact f h a b c
  intro f h a b c
  exact f h a b c (fun w => remove w a)

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining _)

#print axioms split
#print axioms contact
#print axioms address
#print axioms donor
#print axioms live
#print axioms floor
#print axioms fee_lt
#print axioms double
#print axioms lap
#print axioms powers
#print axioms positive_cycle
#print axioms constant
#print axioms small
#print axioms budget
#print axioms along
#print axioms comparison
#print axioms deep_address
#print axioms ends
#print axioms literal
#print axioms paid
#print axioms rank_paid
#print axioms covered
#print axioms no_source
#print axioms write_ray
#print axioms coordinates
#print axioms remove
#print axioms buy
#print axioms all_exponents
#print axioms excluded
#print axioms remaining
#print axioms open_steps_iff
end CollatzConjecture.PowerWindowInterior
