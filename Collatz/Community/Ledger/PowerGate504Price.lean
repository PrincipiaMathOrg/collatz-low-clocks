import Collatz.Community.Ledger.PowerGate504Demand

/-!
# A shared endpoint and two precisely priced comparisons on the second line

All links use the same n. The first three prices are checked at D n.
The last two comparisons are above the allowance. The equivalence below
keeps both possible outcomes at the common endpoint.
-/
namespace CollatzConjecture.PowerGate504Price
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314CommonRank (Below parent)
abbrev Inv (P : ℕ → Prop) := ∀ n,P n ↔ P (shortcutStep n)
open Row314PrepaidFrontier (old)
open Row314BatchRetainedShield (stock K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314OwnOneFullGradeTable (grade)
abbrev L := K*2^30
open Row314ResidualBuyerRank (rank)
open ThreeLowPairRank (Q)
open PowerGate504Demand (D G InChart)
open PowerThreadTernary (Token joint paired Fits charge)
open AffineHelperChain (Hop chainOK chain_sound)
open PowerThreadLine (Joined)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 4096

def d : Form := ⟨3914584137400402,5777633090469888⟩
def X : Form := ⟨24880070876880367627702066,36721121770794361181700096⟩
def Y : Form := ⟨14743745704817995663199026,21760664753063325144711168⟩

def prefixGates : List Token := [
  joint .b4608_2738Path 2 (by decide) ⟨345556539956672123827762,510015580149921683079168⟩ false 74 (by decide +kernel),
  joint .b4608_2738Path 1 (by decide) ⟨12148472107851754353202,17930235239645684170752⟩ false 66 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1036669619870016398463538,1530046740449765049237504⟩ true 74 (by decide +kernel)]

def fourth : Token :=
  paired .of729_600 0 (by decide) ⟨219698931348591977,324259173170675712⟩
    .of81_28 0 (by decide) true 77 (by decide +kernel)

def fifth : Token :=
  joint .b41472_28338Path 4 (by decide) Y false 81 (by decide +kernel)

def Leads (f g : Form) (k l : ℕ) (rs : List Token) :=
  ((rs.map Token.hop).all fun h => decide h.Valid)=true ∧
  chainOK (endpoint f k) (rs.map Token.hop) (endpoint (upper g) l)=true ∧
  (rs.all fun r => decide (Fits f r))=true

instance (f g : Form) (k l : ℕ) (rs : List Token) : Decidable (Leads f g k l rs) := by
  unfold Leads;infer_instance

theorem checked : Leads d X 27 77 prefixGates := by decide +kernel
theorem middle : endpoint X 77=endpoint Y 81 := by decide +kernel
theorem upper_eq : endpoint (upper Y) 81=endpoint (upper d) 27 := by decide +kernel

variable {P : ℕ → Prop} {n : ℕ}

theorem address (n : ℕ) : value d n=D n := by unfold value d D G;dsimp;ring
theorem chart (n : ℕ) : InChart (D n) := by unfold InChart D G;omega
theorem first_cost (n : ℕ) : old (D n)=L*D n := by
  classical
  have one : D n%576=82 := by unfold D G;omega
  have live : ThreeRow224Price.Live (D n) := by
    obtain ⟨h,eq,ev⟩ : ∃ h, D n=parent h ∧ h%2=0 :=
      ⟨D n/288,by unfold parent;omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  have ret : old (D n)=K*stock (D n) :=
    Row314CostlyTerminalLift.at_retained (PowerGate504Demand.clear (chart n))
  have eq : stock (D n)=fee (D n)*D n := ThreeRow314Price.at_open314 live (by omega)
  rw [ret,eq]
  delta fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade one (PowerGate504Demand.second n),L,Nat.mul_assoc]
  rfl

theorem lead (inv : Inv P) (below : Below old P (D n)) :
    P (D n) ↔ P (9*value X n-1) := by
  rw [←address] at below ⊢
  have l := (endpoints_labels inv (k:=n) (f:=d) (j:=27) (by decide) (by decide)).1
  have u := (endpoints_labels inv (k:=n) (f:=X) (j:=77) (by decide) (by decide)).2
  refine l.trans (Iff.trans ?_ u.symm)
  apply chain_sound inv n _ _ _ checked.1 checked.2.1
  intro h hm
  have valid : h.Valid := of_decide_eq_true (List.all_eq_true.mp checked.1 h hm)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have fit : Fits d r := of_decide_eq_true (List.all_eq_true.mp checked.2.2 r hr)
  have one : value d n%576=82 := by rw [address];unfold D G;omega
  have off : ¬PowerThreadPair.Marked (value d n) := by
    rw [address]
    exact PowerGate504Demand.clear (chart n)
  obtain ⟨pos,res,lt⟩ := charge valid fit one off
  exact below _ pos res lt

theorem together (inv : Inv P) (n : ℕ) : P (value X n) ↔ P (value Y n) := by
  have x := (endpoints_labels inv (k:=n) (f:=X) (j:=77) (by decide) (by decide)).1
  have y := (endpoints_labels inv (k:=n) (f:=Y) (j:=81) (by decide) (by decide)).1
  rw [middle] at x
  exact x.trans y.symm

theorem exit_eq (inv : Inv P) (n : ℕ) : P (9*value Y n-1) ↔ P (9*D n-1) := by
  have y := (endpoints_labels inv (k:=n) (f:=Y) (j:=81) (by decide) (by decide)).2
  have z := (endpoints_labels inv (k:=n) (f:=d) (j:=27) (by decide) (by decide)).2
  rw [upper_eq] at y
  rw [←address]
  exact y.trans z.symm

theorem parity (inv : Inv P) (below : Below old P (D n)) :
    Q P (D n) ↔ (Q P (value X n) ↔ Q P (value Y n)) := by
  have left:=lead inv below
  have mid:=together inv n
  have right:=exit_eq inv n
  unfold Q
  tauto

theorem joined_iff (n : ℕ) :
    Joined (D n) ↔ ∀ P, Inv P → Below old P (D n) →
      (Q P (value X n) ↔ Q P (value Y n)) := by
  rw [PowerThreadLine.by_old,←Row314FundedBasin.supports_iff_path]
  exact ⟨fun h P inv l => (parity inv l).mp (h P inv l),
    fun h P inv l => (parity inv l).mpr (h P inv l)⟩

theorem mismatch (n : ℕ) (s : ¬Joined (D n)) :
    ∃ P, Inv P ∧ Below old P (D n) ∧
      ((Q P (value X n) ∧ ¬Q P (value Y n)) ∨
       (¬Q P (value X n) ∧ Q P (value Y n))) := by
  rw [joined_iff] at s
  push Not at s
  obtain ⟨P,inv,lo,bad⟩ := s
  exact ⟨P,inv,lo,by tauto⟩

open Row314CompFiveData (header header_bound)
open Row314EnvelopePaths (Claim)
open ThreeHeightSixGateCertificates (Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CommonRank (Guard)
open Row314OwnerFloorDiscount (Floor floor_mark)
open private Residual Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CompFiveLocate (pick_spec)
open Row314CompFiveSelector (cap)

def outsideOrCheap (i : ℕ) : Bool :=
  match header i with
  | none => true
  | some c => decide (12288*c.fee ≤ cap ∨ Avoids c.form.constant c.form.slope 4608 4402)

set_option maxHeartbeats 200000000 in
theorem header_check : ((List.range 77).all fun j =>
    (List.range 64).all fun k => outsideOrCheap (64*j+k))=true := by decide +kernel

theorem allowance {i z : ℕ} {e : Claim} (hit : header i=some e)
    (phase : value e.form z%4608=4402) : 12288*e.fee ≤ cap := by
  have size:=header_bound hit
  have block:=List.all_eq_true.mp header_check (i/64) (List.mem_range.mpr (by omega))
  have row:=List.all_eq_true.mp block (i%64) (List.mem_range.mpr (by omega))
  change outsideOrCheap (64*(i/64)+i%64)=true at row
  rw [Nat.div_add_mod,outsideOrCheap,hit] at row
  exact (of_decide_eq_true row : 12288*e.fee ≤ cap ∨
    Avoids e.form.constant e.form.slope 4608 4402).resolve_right (fun h => avoids_at h z phase)

/-- Every terminal is paid at the external caller. This includes shielded terminals. -/
theorem cash {h b : ℕ} (inv : Inv P) (lo : Below old P b)
    (gd : Guard h) (res : Residual h) (five : h%8=7) (floor : Floor (parent h))
    (phase : parent h%4608=4402) (size : K*parent h ≤ 12288*old b) :
    Q P (parent h) := by
  classical
  obtain ⟨w,picked,hit,physical,_⟩ := pick_spec (h/8)
  have eq : value w.claim.form w.parameter=parent h :=
    physical.trans (Row314OwnTwoLift.compFive_parent five).symm
  have rate:=allowance (z:=w.parameter) hit (eq.symm ▸ phase)
  have charge : w.claim.fee*parent h<old b := by
    have pos : 0<parent h := by unfold parent;omega
    have lt : 12288*w.claim.fee<K := Nat.lt_succ_of_le rate
    have lim:=(Nat.mul_lt_mul_of_pos_right lt pos).trans_le size
    rw [Nat.mul_assoc] at lim
    exact lt_of_mul_lt_mul_left lim (Nat.zero_le _)
  have paid := Row314CompFiveGraph.pay inv hit w.parameter (fun c used row safe bound => by
    have marked : PowerThreadPair.Marked c :=
      floor_mark (extra:=Extra) gd res five floor picked used
    have unit : old c=c := Row314CostlyTerminalLift.at_discount marked
    rw [eq] at bound
    exact lo c (by omega) (by omega) (by rw [unit];exact bound.trans_lt charge))
  simpa only [eq,Q] using paid

open Row314TwoFamilyIndependentFootprints (Checked protected_five_iff)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314PaidCrossed (PaidCrossed)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open Row314CentreZeroChains

def Here (c : ℕ) := c%37748736=17731378 ∨ c%37748736=32688946

theorem phase {c : ℕ} (a : Here c) :
    c%4608=4402 ∧ c%2304=2098 ∧ c%9437184≠6010930 := by
  unfold Here at a
  omega

theorem guard {h : ℕ} (q : Here (parent h)) : Guard h := by
  unfold Here parent at q
  intro hit
  rcases hit with bad|bad|⟨g,w,e,_⟩
  · omega
  · omega
  rw [pow_add,Nat.mul_comm (4^g),Nat.mul_assoc] at e
  unfold Row314SeedContraction.parent at e
  omega

theorem no_six {h : ℕ} (q : Here (parent h)) : ¬Row314CompSixCuts.Six h := by
  have ph:=(phase q).1
  unfold parent at ph
  rintro ⟨t,e|e|e|e|e|e⟩ <;> omega

theorem no_centre {h : ℕ} (q : Here (parent h)) : ¬Row314CentreZeroConcrete.Covered h := by
  have ph:=(phase q).1
  unfold parent at ph
  rintro (⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩) <;>
    simp only [Single.hh,Centre.hh,Sub1.hh,Sub2.hh,Sub3.hh,Sub4.hh,Sub5.hh,Sub6.hh,Sub7.hh,Sub8.hh,Sub9.hh,Sub10.hh,Sub11.hh,Sub12.hh,Sub13.hh] at ph <;> omega

theorem no_checked {h : ℕ} (q : Here (parent h)) (low : Floor (parent h)) : ¬Checked h := by
  have ph:=(phase q).1
  have odd : h%2=1 := by unfold parent at ph;omega
  rintro (c|s|i|⟨v,rfl,direct|virtual⟩)
  · have := cheap_even c;omega
  · have := splice_even s;omega
  · have := interior_even i;omega
  · have addr : parent (7+8*v) = 2098+2304*v := by unfold parent;omega
    have nr : ¬Row314OwnThreeFourFive.Raised (2098+2304*v) := by
      have safe:=(phase q).2.2
      rw [addr] at safe
      unfold Row314OwnThreeFourFive.Raised
      omega
    rw [addr] at low
    have keep : Keep (2098+2304*v) := (protected_five_iff _).mpr (.inl low)
    have fee1 := Row314StratifiedPrice.at_floor grade (by omega) nr keep low
    rcases direct with d|d <;> cases d <;> omega
  unfold parent at ph
  cases virtual <;> omega

def outsideBatch (C : AffineHelperChain.Chain) : Bool :=
  decide (Avoids C.caller.constant C.caller.slope 37748736 17731378 ∧
    Avoids C.caller.constant C.caller.slope 37748736 32688946)

theorem batch_check : Row314DirectChainPriceTable.batch.all outsideBatch=true := by decide +kernel

theorem no_batch {h : ℕ} (q : Here (parent h)) : ¬Row314BatchPointed.BatchCovered h := by
  rintro ⟨C,mem,z,e⟩
  have a:=List.all_eq_true.mp batch_check C mem
  unfold outsideBatch at a
  obtain ⟨x,y⟩:=of_decide_eq_true a
  rw [e] at q
  exact q.elim (avoids_at x z) (avoids_at y z)

theorem screened {h : ℕ} (q : Here (parent h)) (low : Floor (parent h))
    (off : ¬PaidCrossed stock h) : Residual h := by
  have five : h%8=7 := by have addr:=(phase q).1;unfold parent at addr;omega
  have ns : h%32768≠20871 := by have addr:=(phase q).1;unfold parent at addr;omega
  refine ⟨.inr ⟨five,(protected_five_iff _).mpr (.inl low)⟩,ns,no_six q,
    fun f => off (.inl f),?_⟩
  rintro ((a|b|c)|⟨j,e⟩|x)
  · exact no_checked q low a
  · exact no_centre q b
  · exact no_batch q c
  · unfold Here at q
    omega
  exact off (.inr x)

theorem rerouted {h b : ℕ} (inv : Inv P) (lo : Below old P b)
    (q : Here (parent h)) (low : Floor (parent h))
    (size : K*parent h ≤ 12288*old b) (no : ¬Q P (parent h)) : PaidCrossed stock h := by
  have five : h%8=7 := by have addr:=(phase q).1;unfold parent at addr;omega
  by_contra off
  exact no (cash inv lo (guard q) (screened q low off) five low (phase q).1 size)

theorem left_entry (n : ℕ) : Here (value X n) ∧ Floor (value X n) := by
  refine ⟨by unfold Here value X;dsimp;omega,?_⟩
  have e : fourth.hop.form = X := by decide +kernel
  rw [←e]
  exact fourth.duty n

theorem right_entry (n : ℕ) : Here (value Y n) ∧ Floor (value Y n) :=
  ⟨by unfold Here value Y;dsimp;omega,fifth.duty n⟩

theorem current {c : ℕ} (q : Here c) (low : Floor c) :
    stock c=c ∧ old c=K*c := by
  classical
  obtain ⟨a,b,z⟩:=phase q
  have floor:=PowerThreadTernary.floor b low z
  have off : ¬PowerThreadPair.Marked c := fun h => by have := h.1.1;omega
  have exactFee : old c=K*stock c := Row314CostlyTerminalLift.at_retained off
  exact ⟨floor,by rw [exactFee,floor]⟩

theorem prices (n : ℕ) :
    5919*old (D n)<1000*old (value X n) ∧ 1000*old (value X n)<5920*old (D n) ∧
    3507*old (D n)<1000*old (value Y n) ∧ 1000*old (value Y n)<3508*old (D n) := by
  rw [first_cost,(current (left_entry n).1 (left_entry n).2).2,
    (current (right_entry n).1 (right_entry n).2).2]
  unfold L D G X Y value
  dsimp
  unfold K Row314CostedPointed.K Row314CostedPointed.cap cap
  omega

theorem target (n : ℕ) {c : ℕ} (e : c=value X n ∨ c=value Y n) :
    Here c ∧ Floor c ∧ 2^30*D n<c ∧ c<6*(2^30*D n) := by
  rcases e with rfl|rfl
  · refine ⟨(left_entry n).1,(left_entry n).2,?_⟩
    unfold D G X value
    dsimp
    omega
  refine ⟨(right_entry n).1,(right_entry n).2,?_⟩
  unfold D G Y value
  dsimp
  omega

open Row314SmallerTransfers (Meets)
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open Row314SeedContraction (Contracted)
open Row314PaidCrossed (Crossed)
open PowerThreadPair (Marked)

/-- Agreement as a comparison for every shortcut-invariant labelling. -/
def Same (a c : ℕ) := ∀ F, Inv F → (Q F a ↔ Q F c)
def Pair (a c : ℕ) :=
  (Meets a c ∧ Meets (9*a-1) (9*c-1)) ∨ (Meets a (9*c-1) ∧ Meets (9*a-1) c)

theorem aligned {a c : ℕ} (m : Pair a c) : Same a c := by
  intro F inv
  rcases m with ⟨l,r⟩|⟨l,r⟩
  · exact iff_congr (meet_labels inv l) (meet_labels inv r)
  exact (iff_congr (meet_labels inv l) (meet_labels inv r)).trans iff_comm

theorem orbit (u : ℕ) : Inv (Meets u) := by
  intro v
  constructor
  · rintro ⟨i,j,e⟩
    cases j with
    | zero =>
      refine ⟨i+1,0,?_⟩
      rw [Function.iterate_succ_apply',e]
      rfl
    | succ j =>
      exact ⟨i,j,by rw [e,Function.iterate_succ_apply]⟩
  rintro ⟨i,j,e⟩
  exact ⟨i,j+1,by rw [e,Function.iterate_succ_apply]⟩

theorem literal_pair {a c : ℕ} (inv : Inv P) (no : ¬Q P a) (same : Same a c) :
    Pair a c := by
  have swap {s t : ℕ} (e : Meets s t) : Meets t s := by
    obtain ⟨i,j,e⟩:=e
    exact ⟨j,i,e.symm⟩
  have lower : ¬Q (Meets a) a := fun e =>
    no (meet_labels inv (e.mp ⟨0,0,rfl⟩))
  have upper : ¬Q (Meets (9*a-1)) a := fun e =>
    no (meet_labels inv (swap (e.mpr ⟨0,0,rfl⟩)))
  have l : ¬Q (Meets a) c := fun t => lower ((same _ (orbit _)).mpr t)
  have r : ¬Q (Meets (9*a-1)) c := fun t => upper ((same _ (orbit _)).mpr t)
  have dis (z) (e : Meets a z) (f : Meets (9*a-1) z) : False :=
    no ((meet_labels inv e).trans (meet_labels inv f).symm)
  unfold Q at l r
  by_cases h : Meets a c
  · refine .inl ⟨h,?_⟩
    have u:=dis c h
    tauto
  refine .inr ⟨by tauto,?_⟩
  have w : Meets a (9*c-1) := by tauto
  have u:=dis _ w
  tauto

theorem contraction {h : ℕ} (hit : Contracted stock h) :
    ∃ u, 0<u ∧ u%9=1 ∧ stock u<stock (parent h) ∧ Same (parent h) u := by
  obtain ⟨a,j,k,o,t,rfl,lo,hi,feeLt⟩:=hit
  refine ⟨parent (a+2^j*(3^o*t)),by unfold parent;omega,by unfold parent;omega,feeLt,?_⟩
  intro F inv
  have move:=Row314SeedContraction.transport inv (by unfold Row314SeedContraction.parent;omega) lo hi (288*t)
  change Q F (parent a+2^(j+k)*(288*t)) ↔ Q F (parent a+2^j*(3^o*(288*t))) at move
  rw [show parent a+2^(j+k)*(288*t)=parent (a+2^(j+k)*t) by unfold parent;ring,
      show parent a+2^j*(3^o*(288*t))=parent (a+2^j*(3^o*t)) by unfold parent;ring] at move
  exact move

theorem displaced {b c : ℕ} (inv : Inv P) (lo : Below old P b) (q : Here c)
    (low : Floor c) (size : K*c ≤ 12288*old b) (no : ¬Q P c) :
    ∃ u, 0<u ∧ u%9=1 ∧ stock u<stock c ∧ Same c u := by
  have a:=(phase q).2.1
  obtain ⟨h,rfl⟩ : ∃ h,c=parent h := ⟨c/288,by unfold parent;omega⟩
  have flag:=rerouted inv lo q low size no
  rcases flag with (merged|reduced|⟨u,p,r,lt,l,m⟩|⟨_,all⟩)|⟨u,p,r,lt,l,m⟩
  · obtain ⟨i,e⟩:=merged
    exact (no (meet_labels inv ⟨i,i,e⟩)).elim
  · exact contraction reduced
  · exact ⟨u,p,r,lt,aligned (.inl ⟨l,m⟩)⟩
  · have ev : (h-1)%2=0 := by unfold parent at a;omega
    have addr : parent (h-1)%576=82 := by unfold parent;omega
    have lt:=all _ (Row314OwnOneTwinVariableClock.own1_live ev)
      (by unfold parent;omega) (by unfold parent at a ⊢;omega)
    rw [(current q low).1] at lt
    have absurd := (oneLower _ addr).trans_lt lt
    unfold parent at a absurd
    omega
  exact ⟨u,p,r,lt,aligned (.inr ⟨l,m⟩)⟩

/-- A least-price representative of the actual two orbits. -/
structure Block (n a u : ℕ) : Prop where
  selected : a=value X n ∨ a=value Y n
  positive : 0<u
  address : u%9=1
  shared : Pair a u
  least : ∀ v, 0<v → v%9=1 → Pair a v → stock u ≤ stock v
  span : 2^30*D n ≤ stock u ∧ stock u<a
  unchanged : ¬Marked u
  price : old u=K*stock u
  other : ¬(Here u ∧ Floor u)

theorem budget {n c : ℕ} (small : c<6*(2^30*D n)) : K*c≤12288*old (D n) := by
  rw [first_cost,L,Nat.mul_assoc,←Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem minimum {n c : ℕ} (inv : Inv P) (lo : Below old P (D n))
    (entry : c=value X n ∨ c=value Y n) (no : ¬Q P c) :
    ∃ u, Block n c u ∧ ¬Q P u := by
  classical
  obtain ⟨q,f,_,fine⟩:=target n entry
  have lt:=budget fine
  obtain ⟨w,wp,wa,wl,ws⟩:=displaced inv lo q f lt no
  have unit:=(current q f).1
  rw [unit] at wl
  have nonempty : ∃ k, ∃ u, 0<u ∧ u%9=1 ∧ Same c u ∧ stock u=k :=
    ⟨_,w,wp,wa,ws,rfl⟩
  obtain ⟨u,up,ua,us,ue⟩:=Nat.find_spec nonempty
  have minfee (v) (p : 0<v) (r : v%9=1) (s : Same c v) : stock u ≤ stock v :=
    ue.trans_le (Nat.find_min' nonempty ⟨v,p,r,s,rfl⟩)
  have small:=(minfee w wp wa ws).trans_lt wl
  have bad : ¬Q P u := fun ok => no ((us _ inv).mpr ok)
  have ge : old (D n) ≤ old u := le_of_not_gt (fun l => bad (lo _ up ua l))
  have dn : 0<D n := by unfold D G;omega
  have off : ¬Marked u := by
    intro mark
    have unitU : old u=u := Row314CostlyTerminalLift.at_discount mark
    have low:=oneLower u mark.1.1
    have sm:=low.trans_lt (small.trans fine)
    have bound : 6≤L := by decide +kernel
    have ge6 : 6*D n≤u := (Nat.mul_le_mul_right _ bound).trans (by rw [←first_cost,←unitU];exact ge)
    omega
  have cost : old u=K*stock u := Row314CostlyTerminalLift.at_retained off
  have span : 2^30*D n ≤ stock u := by
    rw [first_cost,cost,L,Nat.mul_assoc] at ge
    exact Nat.le_of_mul_le_mul_left ge (show 0<K from Nat.succ_pos _)
  refine ⟨u,⟨entry,up,ua,literal_pair inv no us,
    fun v p r e => minfee v p r (aligned e),⟨span,small⟩,off,cost,?_⟩,bad⟩
  rintro ⟨loc,floor⟩
  have fee:=(current loc floor).1
  have limit : u<6*(2^30*D n) := by rw [←fee];exact small.trans fine
  obtain ⟨v,vp,va,vl,vs⟩:=displaced inv lo loc floor (budget limit) bad
  exact (Nat.not_le_of_gt vl) (minfee v vp va (fun F i => (us F i).trans (vs F i)))

theorem window (n : ℕ) (sep : ¬Joined (D n)) :
    ∃ P, Inv P ∧ Below old P (D n) ∧ ¬Q P (D n) ∧
      ∃ a u, Block n a u ∧ ¬Q P u := by
  obtain ⟨P,inv,lo,opposite⟩:=mismatch n sep
  have bad : ¬Q P (D n) := by rw [parity inv lo];tauto
  refine ⟨P,inv,lo,bad,?_⟩
  rcases opposite with ⟨_,no⟩|⟨no,_⟩
  · exact ⟨value Y n,minimum inv lo (.inr rfl) no⟩
  exact ⟨value X n,minimum inv lo (.inl rfl) no⟩


/-- At a fixed labelling we only need to transfer the *other* comparison.
No hypothesis about agreement at the original caller occurs in this test. -/
def Transfers (P : ℕ → Prop) (n : ℕ) :=
  Below old P (D n) →
    (∀ u, Block n (value X n) u → Q P (value Y n) → Q P u) ∧
    (∀ u, Block n (value Y n) u → Q P (value X n) → Q P u)

theorem step (inv : Inv P) (n : ℕ) :
    (Below old P (D n) → Q P (D n)) ↔ Transfers P n := by
  constructor
  · intro pay lo
    have both:=(parity inv lo).mp (pay lo)
    exact ⟨fun _ m q => (aligned m.shared P inv).mp (both.mpr q),
      fun _ m q => (aligned m.shared P inv).mp (both.mp q)⟩
  intro solve lo
  apply (parity inv lo).mpr
  constructor
  · intro x
    by_contra y
    obtain ⟨u,m,no⟩:=minimum inv lo (.inr rfl) y
    exact no ((solve lo).2 u m x)
  intro y
  by_contra x
  obtain ⟨u,m,no⟩:=minimum inv lo (.inl rfl) x
  exact no ((solve lo).1 u m y)

theorem joined_window (n : ℕ) : Joined (D n) ↔ ∀ P, Inv P → Transfers P n := by
  rw [PowerThreadLine.by_old,←Row314FundedBasin.supports_iff_path]
  exact ⟨fun f P inv => (step inv n).mp (f _ inv),
    fun f P inv => (step inv n).mpr (f _ inv)⟩

open PowerGate504Demand (A)
open PowerThreadLine (Separated)
open Row314ExternalBudget (previous)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem chart_iff : (∀ b, InChart b → Joined b) ↔
    (∀ n, Joined (A n)) ∧ ∀ n P, Inv P → Transfers P n := by
  rw [PowerGate504Demand.chart_iff]
  exact and_congr_right (fun _ => forall_congr' joined_window)

def Remaining (P : ℕ → Prop) :=
  (∀ h, Separated h → ¬InChart (parent h) → Below rank P (parent h) → Q P (parent h)) ∧
  (∀ n, Below rank P (A n) → Q P (A n)) ∧ ∀ n, Transfers P n

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro steps
    have ok:=collatz_of_open_steps steps.1 steps.2
    have paid (b : ℕ) (pos : 0<b) : Q ReachesOne b :=
      iff_of_true (ok _ pos) (ok _ (by omega))
    exact ⟨fun h _ _ _ => paid _ (by unfold parent;omega),
      fun n _ => paid _ (by unfold A G;omega),
      fun n => (step invariant n).mp (fun _ => paid _ (by unfold D G;omega))⟩
  rintro ⟨out,a,dn⟩
  apply PowerThreadLine.open_steps_iff.mpr
  intro h sep
  by_cases hit : InChart (parent h)
  · rcases PowerGate504Demand.residual sep hit with ⟨n,e⟩|⟨n,e⟩
    · rw [e];exact a n
    rw [e]
    apply (Row314CertifiedBudgetRank.step_iff (W:=previous)
      (M:=fun c => ¬Row314ResidualBuyerRank.Live c) invariant _).mp
    exact (Row314PrepaidRank.step_iff invariant _).mp ((step invariant n).mpr (dn n))
  exact out h sep hit

#print axioms checked
#print axioms middle
#print axioms upper_eq
#print axioms address
#print axioms chart
#print axioms first_cost
#print axioms lead
#print axioms together
#print axioms exit_eq
#print axioms parity
#print axioms joined_iff
#print axioms mismatch
#print axioms header_check
#print axioms allowance
#print axioms cash
#print axioms phase
#print axioms guard
#print axioms no_six
#print axioms no_centre
#print axioms no_checked
#print axioms batch_check
#print axioms no_batch
#print axioms screened
#print axioms rerouted
#print axioms left_entry
#print axioms right_entry
#print axioms current
#print axioms prices
#print axioms target
#print axioms aligned
#print axioms orbit
#print axioms literal_pair
#print axioms contraction
#print axioms displaced
#print axioms budget
#print axioms minimum
#print axioms window
#print axioms step
#print axioms joined_window
#print axioms chart_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerGate504Price
