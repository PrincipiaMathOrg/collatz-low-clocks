import Collatz.Community.Ledger.Row314PhysicalCore
import Collatz.Community.Ledger.Row314SparseReserve

namespace CollatzConjecture.Row314UnitCore
open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314FourIntervalCore (Tree Gate sub sub_value clock_label)
open Row314CriticalTransfer (Inv Valid Active Distinct)
open Row314CommonRank (Below)
open Row314PhysicalCore (check rows path Pays)
open TriplingOneFamilySparseRequests (RequestRay Q source parent RayBounds rayOK)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)

set_option maxRecDepth 90000
set_option maxHeartbeats 50000000

def audit : Tree → Form → Bool
  | .leaf i z j gs, x =>
    decide (z.constant%3≠0 ∧ z.slope%3=0 ∧ 0 < z.constant ∧ z.constant < x.constant ∧ z.slope ≤ x.slope ∧ 2^i ∣ x.slope ∧ 2^j ∣ z.slope) &&
      check (endpoint z j) (endpoint x i) gs
  | .fork l r, x => audit l (sub x 0 2) && audit r (sub x 1 2)
  | .thirds l c r, x =>
    audit l (sub x 0 3) && audit c (sub x 1 3) && audit r (sub x 2 3)


theorem marked {test : Tree → Bool}
    (leaf : ∀ i z j gs, test (.leaf i z j gs)=decide (z.constant%3≠0 ∧ z.slope%3=0))
    (fork : ∀ l r, test (.fork l r)=(test l && test r))
    (third : ∀ l m r, test (.thirds l m r)=(test l && test m && test r))
    {tr : Tree} {x : Form} (ok : Row314PhysicalCore.audit tr x=true) (tag : test tr=true) :
    audit tr x=true := by
  induction tr generalizing x with
  | leaf i z j gs =>
    rw [leaf] at tag
    obtain ⟨u,v⟩ := of_decide_eq_true tag
    obtain ⟨small,linked⟩ := Bool.and_eq_true_iff.mp ok
    rw [audit]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨u,v,of_decide_eq_true small⟩,linked⟩
  | fork l r ih jh =>
    rw [fork] at tag
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp tag
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
    rw [audit]
    exact Bool.and_eq_true_iff.mpr ⟨ih p u,jh q v⟩
  | thirds l m r ih jh kh =>
    rw [third] at tag
    obtain ⟨t,w⟩ := Bool.and_eq_true_iff.mp tag
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨d,s⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp d
    rw [audit]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ih p u,jh q v⟩,kh s w⟩

theorem joined_two {l r : Tree} {x : Form}
    (a : audit l (sub x 0 2)=true) (b : audit r (sub x 1 2)=true) :
    audit (.fork l r) x=true := by
  rw [audit]
  exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem joined_three {l m r : Tree} {x : Form}
    (a : audit l (sub x 0 3)=true) (b : audit m (sub x 1 3)=true)
    (c : audit r (sub x 2 3)=true) : audit (.thirds l m r) x=true := by
  rw [audit]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,c⟩

def Smaller (P : ℕ → Prop) (n : ℕ) : Prop := ∃ z, 0 < z ∧ z < n ∧ z%3≠0 ∧ (P n ↔ P z)
def Rule (rs : List RequestRay) : Prop :=
  ∀ P, Row314CriticalTransfer.Inv P → ∀ n, 1 < n → n%3≠0 → Pays P n rs → Smaller P n
variable {P : ℕ → Prop} {t n c x : ℕ} {f : Form}
theorem descend {x : Form} (inv : Inv P) {tr : Tree} (ok : audit tr x=true) (u : ℕ)
    (paid : Pays P (value x u) (rows tr x)) : Smaller P (value x u) := by
  induction tr generalizing x u with
  | leaf i z j gs =>
    obtain ⟨small,linked⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨unit,div,pos,lt,le,ai,bj⟩ := of_decide_eq_true small
    have walk := path inv linked (f:=x) (t:=u) paid
    exact ⟨value z u,by unfold value; omega,
      Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right u le),
      by unfold value; rw [Nat.add_mod,Nat.mul_mod,div]; simpa using unit,
      (clock_label inv x i u ai).trans (walk.trans (clock_label inv z j u bj).symm)⟩
  | fork l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [rows] at paid
    obtain ⟨pl,pr⟩ := paid.split
    rcases (show u=0+2*(u/2) ∨ u=1+2*(u/2) by omega) with e|e
    · have eq : value x u=value (sub x 0 2) (u/2) := by rw [sub_value,←e]
      rw [eq] at pl ⊢
      exact ih a (u/2) pl
    have eq : value x u=value (sub x 1 2) (u/2) := by rw [sub_value,←e]
    rw [eq] at pr ⊢
    exact jh b (u/2) pr
  | thirds l c r ih jh kh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp a
    rw [rows] at paid
    obtain ⟨pl,q⟩ := paid.split
    obtain ⟨pc,pr⟩ := q.split
    rcases (show u=0+3*(u/3) ∨ u=1+3*(u/3) ∨ u=2+3*(u/3) by omega) with e|e|e
    · have eq : value x u=value (sub x 0 3) (u/3) := by rw [sub_value,←e]
      rw [eq] at pl ⊢
      exact ih a (u/3) pl
    · have eq : value x u=value (sub x 1 3) (u/3) := by rw [sub_value,←e]
      rw [eq] at pc ⊢
      exact jh d (u/3) pc
    have eq : value x u=value (sub x 2 3) (u/3) := by rw [sub_value,←e]
    rw [eq] at pr ⊢
    exact kh b (u/3) pr

theorem at_row (inv : Inv P) {tr : Tree} {d : ℕ} (ok : audit tr ⟨d,36⟩=true)
    (eq : n%36=d) (paid : Pays P n (rows tr ⟨d,36⟩)) : Smaller P n := by
  have decomp : n=value ⟨d,36⟩ (n/36) := by rw [← eq]; exact (Nat.mod_add_div n 36).symm
  rw [decomp] at paid ⊢
  exact descend inv ok _ paid

theorem position (inv : Inv P) (gt : 1 < n) (unit : n%3≠0) (no : ¬Smaller P n) :
    n%36=7 ∨ n%36=11 ∨ n%36=19 ∨ n%36=23 ∨ n%36=31 ∨ n%36=35 := by
  have mod : n%4=3 := by
    by_cases ev : n%2=0
    · have a := inv n
      rw [shortcutStep,if_pos (Nat.even_iff.mpr ev)] at a
      exact (no ⟨n/2,by omega,by omega,by omega,a⟩).elim
    by_contra ne
    have a := inv n
    rw [OneFamilyRetainedSource.step_odd (by omega : n%2=1)] at a
    have h := inv ((3*n+1)/2)
    rw [shortcutStep,if_pos (Nat.even_iff.mpr (by omega : ((3*n+1)/2)%2=0))] at h
    exact no ⟨(3*n+1)/2/2,by omega,by omega,by omega,a.trans h⟩
  have cls : ∀ r : Fin 36, r.val%4=3 → r.val%3≠0 →
      r.val=7 ∨ r.val=11 ∨ r.val=19 ∨ r.val=23 ∨ r.val=31 ∨ r.val=35 := by decide +kernel
  have h := cls ⟨n%36,Nat.mod_lt _ (by decide)⟩
  change n%36%4=3 → n%36%3≠0 →
    n%36=7 ∨ n%36=11 ∨ n%36=19 ∨ n%36=23 ∨ n%36=31 ∨ n%36=35 at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 4∣36),Nat.mod_mod_of_dvd _ (by decide : 3∣36)] at h
  exact h mod unit

theorem lift_to_unit (inv : Inv P) (p : 0 < x) :
    ∃ z, 0 < z ∧ z%3≠0 ∧ 2*z ≤ 3*x+1 ∧ (P x ↔ P z) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases unit : x%3≠0
    · exact ⟨x,p,unit,by omega,Iff.rfl⟩
    by_cases ev : x%2=0
    · obtain ⟨z,zp,u,l,h⟩ := ih (x/2) (by omega) (by omega)
      have a := inv x
      rw [shortcutStep,if_pos (Nat.even_iff.mpr ev)] at a
      exact ⟨z,zp,u,by omega,a.trans h⟩
    have a := inv x
    rw [OneFamilyRetainedSource.step_odd (by omega : x%2=1)] at a
    exact ⟨(3*x+1)/2,by omega,by omega,by omega,a⟩

structure First (P : ℕ → Prop) (n : ℕ) : Prop where
  large : 1 < n
  unit : n%3≠0
  differs : ¬(P n ↔ P 1)
  prior : ∀ z, 0 < z → z%3≠0 → z < n → (P z ↔ P 1)

theorem minimum (p : 0 < x) (u : x%3≠0) (bad : ¬(P x ↔ P 1)) :
    ∃ m, m ≤ x ∧ First P m := by
  classical
  have ex : ∃ i, 0 < i ∧ i%3≠0 ∧ ¬(P i ↔ P 1) := ⟨x,p,u,bad⟩
  obtain ⟨mp,mu,f⟩ := Nat.find_spec ex
  have ne : Nat.find ex ≠ 1 := by intro e; apply f; rw [e]
  refine ⟨Nat.find ex,Nat.find_min' ex ⟨p,u,bad⟩,by omega,mu,f,?_⟩
  intro z zp zu lt
  by_contra h
  exact Nat.find_min ex lt ⟨zp,zu,h⟩

theorem First.clean (f : First P n) (inv : Inv P) :
    ∀ z, 0 < z → z%3≠0 → z < n → ¬Row314OrbitSource.Orbit n z :=
  fun z zp u lt o => f.differs ((o.labels inv).trans (f.prior z zp u lt))

open Row314OrbitSource (Orbit)
open Row314SparseReserve (Lock)
open Row314SourcePrice (price inside)
open TriplingMersenneSupport (S)

def High (n d : ℕ) : Prop :=
  ∀ z, 0 < z → z%3≠0 → z < n → ¬Orbit d z

def Need (rs : List RequestRay) (d : ℕ) : Prop :=
  ∃ n, 1 < n ∧ n%3≠0 ∧ High n n ∧ (High n d ∨ High n (9*d-1)) ∧
    ∃ r∈rs, ∃ t, source r t=n ∧ parent r t=d

def Held (rs : List RequestRay) (d : ℕ) : Prop :=
  (S d ∧ Lock d) ∨ Need rs d

structure Book (rs : List RequestRay) (K : ℕ) : Prop where
  positive : 0 < K
  cap : K ≤ 65536
  cover : Rule rs
  bounds : RayBounds rs K

noncomputable abbrev rank (rs : List RequestRay) (K : ℕ) := price (Held rs) K

def Paid (rs : List RequestRay) (K d : ℕ) : Prop :=
  ∀ P, Row314CriticalTransfer.Inv P → Below (rank rs K) P d → Q P d

variable {rs : List RequestRay} {K b d z : ℕ}

theorem First.pressure (f : First P n) (inv : Inv P) (bad : ¬Q P d) :
    High n d ∨ High n (9*d-1) := by
  by_cases left : P d ↔ P 1
  · right
    intro v p u lt o
    exact bad (left.trans ((o.labels inv).trans (f.prior v p u lt)).symm)
  left
  intro v p u lt o
  exact left ((o.labels inv).trans (f.prior v p u lt))

theorem First.request (f : First P n) (rule : Rule rs) (inv : Inv P) :
    ∃ r∈rs, ∃ t, source r t=n ∧ Need rs (parent r t) ∧ ¬Q P (parent r t) := by
  by_contra no
  have pay : Pays P n rs := by
    intro r m t eq
    by_contra h
    exact no ⟨r,m,t,eq,⟨n,f.large,f.unit,f.clean inv,f.pressure inv h,r,m,t,eq,rfl⟩,h⟩
  obtain ⟨z,p,l,u,h⟩ := rule _ inv n f.large f.unit pay
  exact f.differs (h.trans (f.prior _ p u l))

variable (a : Book rs K)
include a

theorem Book.profile (h : Held rs c) : c%144=10 := by
  rcases h with ⟨s,_⟩|⟨_,_,_,_,_,r,m,t,_,rfl⟩
  · exact TriplingOneFamilySparseRequests.sparse_profile s
  exact ((a.bounds r m).2 t).2.1

theorem Book.valid (h : Held rs c) : Valid c := by
  have r := a.profile h
  exact ⟨by omega,by omega⟩

theorem Book.floor (d : ℕ) : d ≤ rank rs K d := by
  unfold rank price
  split
  · exact le_rfl
  exact Nat.le_mul_of_pos_left d (by have := a.positive; omega)

theorem Book.interval (inv : Row314CriticalTransfer.Inv P) (low : Below (rank rs K) P b)
    (p : 0 < z) (u : z%3≠0) (small : K*z ≤ rank rs K b) : P z ↔ P 1 := by
  by_contra miss
  obtain ⟨m,le,f⟩ := minimum p u miss
  obtain ⟨r,h,t,eq,n,bad⟩ := f.request a.cover inv
  have ok : Held rs (parent r t) := .inr n
  have v := a.valid ok
  have fee := ((a.bounds r h).2 t).2.2
  rw [eq] at fee
  have cost : rank rs K (parent r t)=parent r t := inside ok
  exact bad (low _ v.1 v.2 (by rw [cost]; exact fee.trans_le ((Nat.mul_le_mul_left _ le).trans small)))

theorem Book.general (inv : Row314CriticalTransfer.Inv P) (low : Below (rank rs K) P b)
    (p : 0 < z) (small : K*(3*z+1) ≤ 2*rank rs K b) : P z ↔ P 1 := by
  obtain ⟨w,pw,u,l,h⟩ := lift_to_unit inv p
  have cmp := Nat.mul_le_mul_left K l
  rw [mul_left_comm K 2] at cmp
  exact h.trans (a.interval inv low pw u (by omega))

theorem Book.cash (inv : Row314CriticalTransfer.Inv P) (low : Below (rank rs K) P b) :
    ∀ x, 0 < x → 196609*x ≤ b → (P x ↔ P 1) := by
  intro z p h
  have cap := Nat.mul_le_mul_right (3*z+1) a.cap
  have le := a.floor b
  exact a.general inv low p (by omega)

theorem Book.outside (v : Valid b) (off : ¬Held rs b) : Paid rs K b := by
  intro P inv low
  have f : rank rs K b=9*K*b := by unfold rank price; rw [if_neg off]
  have p := v.1
  have l := a.interval inv low p (by have := v.2; omega)
    (by rw [f,mul_assoc]; omega)
  have r := a.interval inv low (z:=9*b-1) (by omega) (by omega)
    (by rw [f,mul_assoc,mul_left_comm 9]; exact Nat.mul_le_mul_left _ (by omega))
  exact l.trans r.symm

theorem Book.active (h : Active (rank rs K) b) : Held rs b ∧ rank rs K b=b := by
  obtain ⟨v,P,inv,low,bad⟩ := h
  have held : Held rs b := by
    by_contra off
    exact bad (a.outside v off P inv low)
  exact ⟨held,inside held⟩

theorem Book.distinct : Distinct (rank rs K) := by
  intro x y h g eq
  exact (a.active h).2.symm.trans (eq.trans (a.active g).2)

open Row314SparseReserve (old881 mixed balanced linear_lock)
open Row314SparseTransport (Transfer)
open OneFamilyRetainedSource (ForwardPaid)
open SparseReverseBlocks (buyer)

theorem Book.call (inv : Row314CriticalTransfer.Inv P) (low : Below (rank rs K) P b)
    (s : S c) (fixed : Lock c) (lt : c < b) : Q P c := by
  have h : Held rs c := .inl ⟨s,fixed⟩
  have v := a.valid h
  have eq : rank rs K c=c := inside h
  exact low c v.1 v.2 (by rw [eq]; exact lt.trans_le (a.floor _))

theorem Book.transfer (s : S b) (t : Transfer b c) (fixed : Lock c) : Paid rs K b := by
  intro P inv low
  have ok := a.call inv low (t.supported s) fixed t.less
  exact (t.left.labels inv).trans (ok.trans (t.right.labels inv).symm)

theorem Book.pair (p : Row314ReverseTernary.PairSmall 196609 b) :
    Paid rs K b :=
  fun _ inv low => SparseReversePaid.compare inv p (a.cash inv low)

theorem Book.clock (p : SparseReverseClock.Mixed b) :
    Paid rs K b :=
  fun _ inv low => SparseReverseClock.transfer inv p (a.cash inv low)

theorem Book.eight (h : SparseGate881Blocks.Lane b) : Paid rs K b := by
  obtain ⟨i,rfl,wit,p,arm⟩ := h
  intro P inv low
  have s := (SparseGate881Paid.guard wit).2.1
  exact SparseGate881Paid.use_gate inv p arm
    (a.call inv low s (old881 i) (SparseGate881.chart i).2.1) (a.cash inv low)

theorem Book.mix (u : SparseMixedPurchase.Lane b) : Paid rs K b := by
  obtain ⟨l,q,w,v,rfl,h,wit,ph⟩ := u
  intro P inv low
  have s := (SparseMixedPurchase.guard h wit).2.1
  exact SparseMixedPurchase.splice inv h ph (a.call inv low s (mixed h) h.less) (a.cash inv low)

theorem Book.balance (u : SparseBalancedPurchase.Lane b) : Paid rs K b := by
  obtain ⟨l,p,q,w,v,rfl,h,wit,ph⟩ := u
  intro P inv low
  have s := (SparseBalancedPurchase.guard h wit).2.1
  have r := balanced h
  have lt : buyer v < buyer l := by have := h.ratio.2; omega
  exact SparseBalancedPurchase.splice inv h ph (a.call inv low s r lt) (a.cash inv low)

theorem Book.linear (u : SparseLinearPurchase.Lane b) : Paid rs K b := by
  obtain ⟨l,d,q,z,w,v,rfl,h,wit,ph⟩ := u
  intro P inv low
  have s := (SparseLinearPurchase.guard h wit).2.1
  have r := linear_lock h
  have lt : buyer v < buyer l := by have := h.ratio.2; omega
  exact SparseLinearPurchase.splice inv h ph (a.call inv low s r lt) (a.cash inv low)

def Earlier (b : ℕ) : Prop :=
  Row314ReverseTernary.PairSmall 196609 b ∨ SparseReverseClock.Mixed b ∨
  SparseGate881Blocks.Lane b ∨ SparseMixedPurchase.Lane b ∨
  SparseBalancedPurchase.Lane b ∨ SparseLinearPurchase.Lane b ∨ ForwardPaid b ∨
  (S b ∧ ∃ c, Lock c ∧ Transfer b c)

theorem Book.replay (e : Earlier b) : Paid rs K b := by
  rcases e with p|q|r|t|v|w|⟨i,j,l,kl,h,kh⟩|⟨s,c,f,g⟩
  · exact a.pair p
  · exact a.clock q
  · exact a.eight r
  · exact a.mix t
  · exact a.balance v
  · exact a.linear w
  · intro P inv low
    exact ((label_iterate inv i b).trans (a.cash inv low _ l kl)).trans
      ((label_iterate inv j (9*b-1)).trans (a.cash inv low _ h kh)).symm
  exact a.transfer s g f

def Small (K b y : ℕ) : Prop :=
  ∃ z, 0 < z ∧ z%3≠0 ∧ K*z ≤ b ∧ Orbit y z

theorem Book.small (inv : Row314CriticalTransfer.Inv P) (low : Below (rank rs K) P b)
    (s : Small K b x) : P x ↔ P 1 := by
  obtain ⟨z,zp,u,h,o⟩ := s
  exact (o.labels inv).trans (a.interval inv low zp u (h.trans (a.floor _)))

def Required (rs : List RequestRay) (K b : ℕ) : Prop :=
  Held rs b ∧ ¬Earlier b ∧ ¬(Small K b b ∧ Small K b (9*b-1))

theorem Book.required (h : Active (rank rs K) b) : Required rs K b := by
  have ok := a.active h
  obtain ⟨_,P,inv,low,bad⟩ := h
  exact ⟨ok.1,fun e => bad (a.replay e P inv low),
    fun s => bad ((a.small inv low s.1).trans (a.small inv low s.2).symm)⟩

def Remaining (rs : List RequestRay) (K : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ b, Required rs K b → Below (rank rs K) P b → Q P b

theorem Book.all (inv : Row314CriticalTransfer.Inv P) (solve : Remaining rs K P) :
    ∀ d, Valid d → Q P d := by
  have h (k : ℕ) : ∀ d, Valid d → rank rs K d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have low : Below (rank rs K) P d := fun c p u lt => ih _ (lt.trans_eq eq) c ⟨p,u⟩ rfl
      by_contra miss
      exact miss (solve d (a.required ⟨v,P,inv,low,miss⟩) low)
  exact fun d v => h _ d v rfl

theorem Book.open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining rs K ReachesOne := by
  constructor
  · intro done d h _
    have ok := collatz_of_open_steps done.1 done.2
    have p := (a.valid h.1).1
    exact iff_of_true (ok _ p) (ok (9*d-1) (by omega))
  intro solve
  have inv := reachesOne_shortcut_invariant
  have receipts := a.all inv solve
  apply open_steps_of_collatz
  intro z p
  obtain ⟨w,pw,u,_,h⟩ := lift_to_unit inv p
  by_contra no
  have bad : ¬(ReachesOne w ↔ ReachesOne 1) :=
    fun s => no (h.mpr (s.mpr ⟨0,rfl⟩))
  obtain ⟨m,_,f⟩ := minimum pw u bad
  obtain ⟨r,_,t,_,q,diff⟩ := f.request a.cover inv
  exact diff (receipts _ (a.valid (.inr q)))

#print axioms descend
#print axioms position
#print axioms at_row
#print axioms lift_to_unit
#print axioms First.request
#print axioms Book.interval
#print axioms Book.general
#print axioms Book.active
#print axioms Book.distinct
#print axioms Book.replay
#print axioms Book.required
#print axioms Book.open_steps_iff
end CollatzConjecture.Row314UnitCore
