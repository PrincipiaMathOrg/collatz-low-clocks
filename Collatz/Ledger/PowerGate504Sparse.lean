import Collatz.Ledger.PowerGate504Exclusions
import Collatz.Ledger.Row314CommonSparse

/-!
# Physical restrictions on a least orbit match of a Gate 504 comparison

The stock classification applies at the original rank. The interval
exclusion of small physical buyers requires the common sparse rank.
-/
namespace CollatzConjecture.PowerGate504Sparse
open PowerGate504Price (Block Pair Same X Y Inv target first_cost)
open PowerGate504Demand (D G)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Below Guard parent)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix protected_five_iff)
open Row314OwnThreeFourFive (Raised)
open Row314OwnOneFullGradeTable (grade)
open Row314OwnerFloorDiscount (Floor)
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
open ThreeHeightSixGateCertificates (value)
set_option maxHeartbeats 65000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 4096

variable {a b c h n u : ℕ} {P : ℕ → Prop}

theorem prior (c : ℕ) : c≤ThreeRow303Closed.weight c := by
  by_cases bottom : TriplingNineStackedThree.Bottom c
  · exact floor_old bottom
  have base : c≤TriplingNineStackedThree.rank c := by
    unfold TriplingNineStackedThree.rank
    split
    · apply Nat.le_mul_of_pos_left
      unfold TriplingNineStackedThree.weight
      split <;> decide
    exact (Nat.le_mul_of_pos_left c (by decide : 0<152)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<TriplingNineStackedThree.weight 5))
  have fac : 0<ThreeLowPairRank.factor ThreeRow303Closed.budget c := by
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide
  change c≤ThreeLowPairRank.factor ThreeRow303Closed.budget c * ThreeHeightSixRank.W c
  rw [off_price c bottom]
  exact (base.trans (Nat.le_mul_of_pos_left _ (by decide +kernel : 0<cap))).trans
    (Nat.le_mul_of_pos_left _ fac)

theorem off (outside : ¬(Live c ∧ c%288=82)) : 2^65*c ≤ stock c := by
  classical
  change _ ≤ ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high) c
  rw [ThreeRow314Price.at_protected outside]
  apply Nat.mul_le_mul (by decide +kernel)
  unfold Row224FourHeights.weight ThreeRow224Price.W
  split
  · exact Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<scale) _)
  exact (prior c).trans (Nat.le_mul_of_pos_left _ (by decide : 0<scale^4))

theorem owner (l : Live c) (r : c%288=82) : ∃ h, c=parent h ∧ Guard h := by
  rcases l.1 with ⟨k,e,_⟩|⟨i,e,_⟩|⟨h,e,g⟩
  · omega
  · omega
  refine ⟨h,e,?_⟩
  rw [e] at g
  exact g

theorem branch (g : Guard h) :
    parent h%576=82 ∨ parent h%4608=946 ∨ Raised (parent h) ∨ parent h%2304=2098 := by
  have own : ¬(64 ∣ 46+162*h) := fun f => g (.inl f)
  have comp : ¬(128 ∣ 56+216*h) := fun f => g (.inr (.inl f))
  have pos : h%2=0 ∨ h%16=3 ∨ h%8=5 ∨ h%16=1 ∨ h%32=9 ∨ h%8=7 := by
    by_cases skip : h%16=11
    · exact (comp (by omega)).elim
    by_cases skip : h%32=25
    · exact (own (by omega)).elim
    omega
  unfold Raised parent
  rcases pos with x|x|x|x|x|x <;> omega

theorem on_one (one : c%576=82) (lt : fee c<2^65) : Shield c ∧ fee c=2^30 := by
  rw [fee,Row314TwoFamilyPrice.off_six grade (by omega)] at lt ⊢
  by_cases held : Shield c
  · exact ⟨held,Row314FlexiblePrice.at_low grade one held⟩
  rw [Row314FlexiblePrice.at_grade grade one held] at lt
  have high:=Row314FootRank.factor_mono (a:=1)
    (Row314OwnOneFullGradeTable.positive (Row314FootRank.idx c))
  exact False.elim ((Nat.not_lt_of_ge (show 2^65 ≤ Row314FootRank.factor 1 by decide)) (high.trans_lt lt))

theorem on_six (six : c%4608=946) : 2^65 ≤ fee c := by
  by_cases called : CheapSix c
  · rw [fee,Row314TwoFamilyPrice.low_six grade six called];decide
  rw [fee,Row314TwoFamilyPrice.high_six grade six called];decide

theorem on_high (up : Raised c) : 2^65 ≤ fee c := by
  have dis:=up
  unfold Raised at dis
  rw [fee,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega),
    Row314StratifiedPrice.at_protected grade up,Row314FootRank.price,ite_eq_left up]
  have hp : 0<Row314CompSixRank.price c := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
    split_ifs <;> decide
  exact (by decide : 2^65 ≤ Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ hp)

theorem on_five (five : c%2304=2098) (safe : ¬Raised c) (lt : fee c<2^65) :
    Floor c ∧ fee c=1 := by
  rw [fee,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)] at lt ⊢
  unfold Row314StratifiedPrice.price at lt ⊢
  rw [ite_eq_left ⟨five,safe⟩] at lt ⊢
  split at lt
  · exact (lt.not_ge (by decide)).elim
  next keep =>
    rw [ite_eq_right keep]
    split at lt
    next f => exact ⟨f,ite_eq_left f⟩
    split at lt <;> exact (lt.not_ge (by decide)).elim

def Ordinary (u : ℕ) := u%576=82 ∧ Shield u ∧ stock u=2^30*u
def UnitFloor (u : ℕ) := ∃ h, u=parent h ∧ Guard h ∧ h%8=7 ∧
    ¬Raised u ∧ Floor u ∧ stock u=u

theorem classify (u : ℕ) : 2^65*u ≤ stock u ∨ Ordinary u ∨ UnitFloor u := by
  by_cases big : 2^65*u ≤ stock u
  · exact .inl big
  have live : Live u ∧ u%288=82 := Classical.byContradiction (fun h => big (off h))
  have eq : stock u=fee u*u := ThreeRow314Price.at_open314 live.1 live.2
  have lt : fee u<2^65 := lt_of_not_ge (fun ge =>
    big ((Nat.mul_le_mul_right u ge).trans_eq eq.symm))
  obtain ⟨h,e,gd⟩:=owner live.1 live.2
  rcases branch gd with one|six|up|five
  · rw [←e] at one
    obtain ⟨held,low⟩:=on_one one lt
    exact .inr (.inl ⟨one,held,by rw [eq,low]⟩)
  · exact (lt.not_ge (on_six (e ▸ six))).elim
  · exact (lt.not_ge (on_high (e ▸ up))).elim
  have safe : ¬Raised u := fun hit => lt.not_ge (on_high hit)
  have h5 : h%8=7 := by unfold parent at five;omega
  obtain ⟨low,unit⟩:=on_five (e ▸ five) safe lt
  exact .inr (.inr ⟨h,e,gd,h5,safe,low,by rw [eq,unit,one_mul]⟩)


open Row314CompFiveData (header header_bound)
open Row314EnvelopePaths (Claim)
open Row314OwnerFloorDiscount (floor_mark)
open private Residual Extra H from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CompFiveLocate (pick pick_spec)
open Row314TwoFamilyIndependentFootprints (Checked)
open Row314PaidCrossed (PaidCrossed)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open Row314CentreZeroChains
open PowerGate504Price (aligned contraction literal_pair)
open private oneLower from Collatz.Ledger.Row314BatchSiblingCircuits
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

open private source4775 from Collatz.Community.Ledger.Row314TwoFamilyLegacy

def exceptional (h : ℕ) := Row314BatchPointed.BatchCovered h ∨ H h

theorem no_centre {h : ℕ} (ph : h%8=7) : ¬Row314CentreZeroConcrete.Covered h := by
  rintro (⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩) <;>
    simp only [Single.hh,Centre.hh,Sub1.hh,Sub2.hh,Sub3.hh,Sub4.hh,Sub5.hh,Sub6.hh,Sub7.hh,Sub8.hh,Sub9.hh,Sub10.hh,Sub11.hh,Sub12.hh,Sub13.hh] at ph <;> omega


theorem no_checked (five : h%8=7) (nr : ¬Raised (parent h)) (low : Floor (parent h)) :
    ¬Checked h := by
  have odd : h%2=1 := by omega
  rintro (c|s|i|⟨v,rfl,d⟩)
  · have := cheap_even c;omega
  · have := splice_even s;omega
  · have := interior_even i;omega
  have addr : parent (7+8*v) = 2098+2304*v := by unfold parent;omega
  rw [addr] at low nr
  have keep : Keep (2098+2304*v) := (protected_five_iff _).mpr (.inl low)
  have fee1 := Row314StratifiedPrice.at_floor grade (by omega) nr keep low
  rcases d with (d|d)|d <;> cases d <;> omega

theorem residual (five : h%8=7) (nr : ¬Raised (parent h)) (low : Floor (parent h))
    (clear : ¬exceptional h) (avoid : ¬PaidCrossed stock h) : Residual h := by
  have ns : h%32768≠20871 := by unfold Raised parent at nr;omega
  have six : ¬Row314CompSixCuts.Six h := by
    rintro ⟨t,e|e|e|e|e|e⟩
    · omega
    · omega
    · apply avoid
      left
      have keep : Keep (parent h) := (protected_five_iff _).mpr (.inl low)
      rw [e] at keep ⊢
      exact source4775 t keep
    · omega
    · omega
    omega
  refine ⟨.inr ⟨five,(protected_five_iff _).mpr (.inl low)⟩,ns,six,
    fun hit => avoid (.inl hit),?_⟩
  rintro ((c|z|d)|e|x)
  · exact no_checked five nr low c
  · exact no_centre five z
  · exact clear (.inl d)
  · exact clear (.inr e)
  exact avoid (.inr x)

theorem cheaper (inv : Inv P) (five : h%8=7) (price : stock (parent h)=parent h)
    (no : ¬Q P (parent h)) (flag : PaidCrossed stock h) :
    ∃ u, 0<u ∧ u%9=1 ∧ stock u<stock (parent h) ∧ Same (parent h) u := by
  have a : parent h%2304=2098 := by unfold parent;omega
  rcases flag with (merged|reduced|⟨u,p,r,lt,l,m⟩|⟨_,all⟩)|⟨u,p,r,lt,l,m⟩
  · obtain ⟨i,e⟩:=merged
    exact (no (meet_labels inv ⟨i,i,e⟩)).elim
  · exact contraction reduced
  · exact ⟨u,p,r,lt,aligned (.inl ⟨l,m⟩)⟩
  · have ev : (h-1)%2=0 := by unfold parent at a;omega
    have addr : parent (h-1)%576=82 := by unfold parent;omega
    have lt:=all _ (Row314OwnOneTwinVariableClock.own1_live ev)
      (by unfold parent;omega) (by unfold parent at a ⊢;omega)
    rw [price] at lt
    have absurd := (oneLower _ addr).trans_lt lt
    unfold parent at a absurd
    omega
  exact ⟨u,p,r,lt,aligned (.inr ⟨l,m⟩)⟩

theorem least (inv : Inv P) (m : Block n a (parent h))
    (no : ¬Q P (parent h)) (five : h%8=7) (price : stock (parent h)=parent h) :
    ¬PaidCrossed stock h := by
  intro flag
  obtain ⟨u,p,r,lt,eq⟩:=cheaper inv five price no flag
  have same:=aligned m.shared
  have fail : ¬Q P a := fun g => no ((same _ inv).mp g)
  exact lt.not_ge (m.least u p r (literal_pair inv fail
    (fun F i => (same _ i).trans (eq _ i))))

theorem rare (inv : Inv P) (below : Below old P (D n)) (m : Block n a (parent h))
    (no : ¬Q P (parent h)) (gd : Guard h) (five : h%8=7)
    (nr : ¬Raised (parent h)) (low : Floor (parent h)) (price : stock (parent h)=parent h) :
    exceptional h := by
  by_contra clear
  have res:=residual five nr low clear (least inv m no five price)
  apply no
  apply PowerGate504Terminals.factor inv below gd res five low
  have small:=(m.span.2.trans (target n m.selected).2.2.2)
  rw [price] at small
  rw [first_cost,PowerGate504Price.L,Nat.mul_assoc,←Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)


def Main (n u : ℕ) : Prop := Ordinary u ∧ D n ≤ u ∧ u < 6*D n

/-- A minimum comparison equal in stock to its own input would have to be
one of two named exceptions. The first is disjoint, the second affordable. -/
theorem no_floor (inv : Inv P) (below : Below old P (D n)) (m : Block n a u)
    (no : ¬Q P u) (floor : UnitFloor u) : False := by
  obtain ⟨h,rfl,gd,five,nr,low,price⟩:=floor
  rcases rare inv below m no gd five nr low price with bad|anchor
  · exact PowerGate504Exclusions.no_batch low bad
  apply no
  apply PowerGate504Exclusions.Eight.pay inv below anchor
  have small:=m.span.2.trans (target n m.selected).2.2.2
  rw [price] at small
  rw [first_cost,PowerGate504Price.L,Nat.mul_assoc,←Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem narrow (inv : Inv P) (below : Below old P (D n)) (m : Block n a u)
    (no : ¬Q P u) : 2^35*u<6*D n ∨ Main n u := by
  have lo := m.span.1
  have hi := m.span.2.trans (target n m.selected).2.2.2
  rcases classify u with big|first|floor
  · left
    omega
  · right
    rw [first.2.2] at lo hi
    exact ⟨first,by omega,by omega⟩
  exact (no_floor inv below m no floor).elim

open PowerGate504Price (parity minimum)
open PowerGate504Demand (A InChart Left)
open PowerThreadLine (Separated)
open Row314ResidualBuyerRank (rank)
open Row314ExternalBudget (previous)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Load (W : ℕ → ℕ) (test : ℕ → ℕ → Prop) (P : ℕ → Prop) (n : ℕ) :=
  Below W P (D n) →
    (∀ u, Block n (value X n) u → test n u → Q P (value Y n) → Q P u) ∧
    (∀ u, Block n (value Y n) u → test n u → Q P (value X n) → Q P u)

theorem transfer {W : ℕ → ℕ} {test : ℕ → ℕ → Prop} (inv : Inv P) (n : ℕ)
    (earlier : Below W P (D n) → Below old P (D n))
    (cut : Below W P (D n) → ∀ {a u}, Block n a u → ¬Q P u → test n u) :
    (Below W P (D n) → Q P (D n)) ↔ Load W test P n := by
  constructor
  · intro pay lo
    have both:=(parity inv (earlier lo)).mp (pay lo)
    exact ⟨fun _ m _ q => (aligned m.shared P inv).mp (both.mpr q),
      fun _ m _ q => (aligned m.shared P inv).mp (both.mp q)⟩
  intro solve lo
  apply (parity inv (earlier lo)).mpr
  constructor
  · intro x
    by_contra y
    obtain ⟨u,m,no⟩:=minimum inv (earlier lo) (.inr rfl) y
    exact no ((solve lo).2 u m (cut lo m no) x)
  intro y
  by_contra x
  obtain ⟨u,m,no⟩:=minimum inv (earlier lo) (.inl rfl) x
  exact no ((solve lo).1 u m (cut lo m no) y)

def Original (n u : ℕ) := 2^35*u<6*D n ∨ Main n u

theorem original (inv : Inv P) (n : ℕ) :
    (Below old P (D n) → Q P (D n)) ↔ Load old Original P n :=
  transfer inv n id (fun lo _ _ m no => narrow inv lo m no)

def AtOld (P : ℕ → Prop) :=
  (∀ h, Separated h → ¬InChart (parent h) → Below rank P (parent h) → Q P (parent h)) ∧
  (∀ n, Below rank P (A n) → Q P (A n)) ∧ ∀ n, Load old Original P n

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AtOld ReachesOne := by
  rw [PowerGate504Price.open_steps_iff]
  unfold AtOld PowerGate504Price.Remaining
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun k => (PowerGate504Price.step invariant k).symm.trans (original invariant k)


open Row314CommonSparse (cost Needed interval protected_at earlier)
open Row314CriticalTransfer (Valid)
open PowerGate504Price (L)

theorem protectedD (n : ℕ) : cost (D n)=1729*old (D n) :=
  protected_at (by unfold D G;omega)

theorem small_value {z : ℕ} (inv : Inv P) (lo : Below cost P (D n)) (pos : 0<z)
    (fit : 1917*z≤D n) : P z ↔ P 1 := by
  apply interval inv lo pos
  rw [protectedD,first_cost]
  change 1917*(L*(1729*z)) ≤ 1729*(L*D n)
  calc
    _ = 1729*(L*(1917*z)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fit)

theorem tiny (inv : Inv P) (lo : Below cost P (D n)) (pos : 0<u)
    (fit : 2^35*u<6*D n) : Q P u :=
  (small_value inv lo pos (by omega)).trans
    (small_value (z:=9*u-1) inv lo (by omega) (by omega)).symm

theorem step (inv : Inv P) (n : ℕ) :
    (Below cost P (D n) → Q P (D n)) ↔ Load cost Main P n := by
  apply transfer inv n (earlier (protectedD n))
  intro lo a u m no
  exact (narrow inv (earlier (protectedD n) lo) m no).resolve_left
    (fun fit => no (tiny inv lo m.positive fit))

def Remaining (P : ℕ → Prop) :=
  (∀ b, Valid b → Needed b → ¬InChart b → Below cost P b → Q P b) ∧
  (∀ n, Below cost P (A n) → Q P (A n)) ∧ ∀ n, Load cost Main P n

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro done
    have ok:=collatz_of_open_steps done.1 done.2
    have paid (b : ℕ) (pos : 0<b) : Q ReachesOne b :=
      iff_of_true (ok _ pos) (ok _ (by omega))
    exact ⟨fun b v _ _ _ => paid _ v.1,fun n _ => paid _ (by unfold A G;omega),
      fun n => (step invariant n).mp (fun _ => paid _ (by unfold D G;omega))⟩
  rintro ⟨out,a,dn⟩
  apply Row314CommonSparse.open_steps_iff.mpr
  intro b v need
  by_cases hit : InChart b
  · by_cases left : Left b
    · rcases left with ⟨n,rfl⟩|⟨n,rfl⟩
      · exact a n
      exact (step invariant n).mpr (dn n)
    have known:=PowerThreadLine.by_rank.mp (PowerGate504Demand.other hit left)
    exact Row314CommonSparse.replay (by unfold InChart at hit;omega) invariant (known _ invariant)
  exact out b v need hit

#print axioms prior
#print axioms off
#print axioms owner
#print axioms branch
#print axioms on_one
#print axioms on_six
#print axioms on_high
#print axioms on_five
#print axioms classify
#print axioms no_centre
#print axioms no_checked
#print axioms residual
#print axioms cheaper
#print axioms least
#print axioms rare
#print axioms no_floor
#print axioms narrow
#print axioms transfer
#print axioms original
#print axioms original_iff
#print axioms protectedD
#print axioms small_value
#print axioms tiny
#print axioms step
#print axioms open_steps_iff
end CollatzConjecture.PowerGate504Sparse
