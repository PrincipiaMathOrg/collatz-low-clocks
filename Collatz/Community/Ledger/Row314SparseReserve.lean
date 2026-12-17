import Collatz.Community.Ledger.Row314FirstPaper
import Collatz.Community.Ledger.Row314OrbitSource
import Collatz.Community.Ledger.Row314SparseTransport
import Collatz.Community.Ledger.Row314Sparse89

namespace CollatzConjecture.Row314SparseReserve
open Row314CriticalTransfer (Inv Valid Active Distinct)
open Row314CommonRank (Below)
open Row314SourcePrice (Ticket price inside)
open Row314OrbitSource (Orbit)
open Row314FirstPaper (Raw)
open Row314SparseTransport (Transfer)
open TriplingMersenneSupport (S paperRequests)
open OneFamilyRetainedSource (Keep live ForwardPaid)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 30000000
set_option maxRecDepth 85000

def Reserve (c : ℕ) : Prop :=
  c/144%2048=825 ∨ (17+243*(c/144))%64=40 ∨ (17+243*(c/144))%16=0

def Clean (n : ℕ) : Prop :=
  ∀ z, 0<z → z<n → ¬Orbit n z

def Need (c : ℕ) : Prop :=
  ∃ n, Raw n c ∧ Clean n ∧ (Keep n → Ticket n c) ∧ ¬ForwardPaid c

def Sharp (c : ℕ) := S c ∧ (Reserve c ∨ Need c)

def Short (L n : ℕ) : Prop :=
  ∃ z i j, 0<z ∧ z<n ∧ i≤L ∧ j≤L ∧ shortcutStep^[i] n=shortcutStep^[j] z

def Finite (L c : ℕ) : Prop :=
  S c ∧ (Reserve c ∨ ∃ n, Raw n c ∧ ¬Short L n)

structure Menu (H : ℕ → Prop) : Prop where
  sub : ∀ ⦃c⦄, H c → S c
  fixed : ∀ ⦃c⦄, S c → Reserve c → H c
  core : ∀ ⦃c⦄, Need c → H c

variable {H P : ℕ → Prop} {n c b z : ℕ}

theorem sparse (h : Need c) : S c := by
  obtain ⟨m,r,_⟩ := h
  exact Row314FirstPaper.same_support.mp ⟨m,r⟩

theorem fine : Menu Sharp :=
  ⟨fun _ m => m.1,fun _ a b => ⟨a,.inl b⟩,fun _ m => ⟨sparse m,.inr m⟩⟩

theorem finite (L : ℕ) : Menu (Finite L) where
  sub := fun _ m => m.1
  fixed := fun _ a b => ⟨a,.inl b⟩
  core := by
    intro c m
    refine ⟨sparse m,.inr ?_⟩
    obtain ⟨n,r,no,_⟩ := m
    refine ⟨n,r,?_⟩
    rintro ⟨z,i,j,p,l,_,_,eq⟩
    exact no z p l ⟨i,j,eq⟩

theorem smallest (v : Menu H) (h : Sharp c) : H c :=
  h.2.elim (v.fixed h.1) (fun t => v.core t)

structure First (P : ℕ → Prop) (n : ℕ) : Prop where
  positive : 0<n
  differs : ¬(P n ↔ P 1)
  prior : ∀ z, 0<z → z<n → (P z ↔ P 1)

theorem minimum (p : 0<z) (no : ¬(P z ↔ P 1)) :
    ∃ n, n≤z ∧ First P n := by
  classical
  have ex : ∃ w, 0<w ∧ ¬(P w ↔ P 1) := ⟨z,p,no⟩
  obtain ⟨pos,bad⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,Nat.find_min' ex ⟨p,no⟩,pos,bad,?_⟩
  intro y yp lt
  by_contra h
  exact Nat.find_min ex lt ⟨yp,h⟩

theorem First.clean (f : First P n) (inv : Row314CriticalTransfer.Inv P) : Clean n :=
  fun _ p lt h => f.differs ((h.labels inv).trans (f.prior _ p lt))

theorem First.raw (f : First P n) (inv : Row314CriticalTransfer.Inv P) :
    ∃ c, Raw n c ∧ ¬Q P c := by
  have big : 1<n := by
    have p := f.positive
    by_contra h
    have e : n=1 := by omega
    exact f.differs (by rw [e])
  have life : live n := by
    apply (Row314SparseTransport.safe n n _).mpr
    intro i _ p
    exact le_of_not_gt (fun lt => f.clean inv _ p lt ⟨i,0,rfl⟩)
  by_contra none
  obtain ⟨y,yp,lt,eq⟩ := OneFamilyPaperSourceRule.sourceRule_paperRequests P inv n big (by
    intro r mem t src
    by_contra bad
    exact none ⟨_,⟨life,r,mem,t,src,rfl⟩,bad⟩)
  exact f.differs (eq.trans (f.prior y yp lt))

theorem First.request (f : First P n) (inv : Row314CriticalTransfer.Inv P) :
    ∃ c, Need c ∧ c<196609*n ∧ ¬Q P c := by
  have ex : ∃ c, Raw n c ∧ (Keep n → Ticket n c) ∧ ¬Q P c := by
    by_cases k : Keep n
    · obtain ⟨c,t,miss⟩ := Row314SourcePrice.obligation inv
        (n:=n) ⟨f.positive,k,f.differs,fun y lt p _ => f.prior y p lt⟩
      exact ⟨c,Row314FirstPaper.sub t,fun _ => t,miss⟩
    obtain ⟨c,r,miss⟩ := f.raw inv
    exact ⟨c,r,fun a => (k a).elim,miss⟩
  obtain ⟨d,r,e,bad⟩ := ex
  have lt := (Row314FirstPaper.raw.bounds r).2.2
  refine ⟨d,⟨n,r,f.clean inv,e,?_⟩,lt,bad⟩
  rintro ⟨i,j,lp,lc,rp,rc⟩
  have l := (label_iterate inv i d).trans (f.prior _ lp (by omega))
  have h := (label_iterate inv j (9*d-1)).trans (f.prior _ rp (by omega))
  exact bad (l.trans h.symm)

noncomputable abbrev rank (H : ℕ → Prop) := price H 196609
def Paid (H : ℕ → Prop) (b : ℕ) :=
  ∀ P, Row314CriticalTransfer.Inv P → Below (rank H) P b → Q P b

theorem floor (H : ℕ → Prop) (c : ℕ) : c≤rank H c := by
  unfold rank price
  split <;> omega

theorem Menu.valid (v : Menu H) (s : H c) : Valid c := by
  have a := TriplingOneFamilySparseRequests.sparse_profile (v.sub s)
  exact ⟨by omega,by omega⟩

/-- The price interval is available on all positive integers, including
odd multiples of three omitted by the retained-source induction. -/
theorem Menu.interval (v : Menu H) (inv : Row314CriticalTransfer.Inv P) (low : Below (rank H) P b)
    (p : 0<z) (small : 196609*z≤rank H b) : P z ↔ P 1 := by
  by_contra miss
  obtain ⟨m,le,f⟩ := minimum p miss
  obtain ⟨c,h,k,diff⟩ := f.request inv
  have s := v.core h
  have r : rank H c=c := inside s
  have valid := v.valid s
  exact diff (low c valid.1 valid.2 (by omega))

theorem Menu.cash (v : Menu H) (inv : Row314CriticalTransfer.Inv P) (low : Below (rank H) P b) :
    ∀ x, 0<x → 196609*x≤b → (P x ↔ P 1) :=
  fun _ p l => v.interval inv low p (l.trans (floor H b))

theorem Menu.outside (v : Menu H) (valid : Valid b) (off : ¬H b) : Paid H b := by
  intro P inv low
  have f : rank H b=9*196609*b := by unfold rank price; rw [if_neg off]
  have p := valid.1
  have l := v.interval inv low p (by omega)
  have r := v.interval inv low (z:=9*b-1) (by omega) (by omega)
  exact l.trans r.symm

theorem Menu.active (v : Menu H) (a : Active (rank H) c) : H c ∧ rank H c=c := by
  obtain ⟨valid,P,inv,low,no⟩ := a
  have s : H c := by
    by_contra off
    exact no (v.outside valid off P inv low)
  exact ⟨s,inside s⟩

theorem Menu.distinct (v : Menu H) : Distinct (rank H) := by
  intro c d x y eq
  exact (v.active x).2.symm.trans (eq.trans (v.active y).2)

theorem Menu.forward (v : Menu H) (pay : ForwardPaid b) : Paid H b := by
  intro P inv low
  obtain ⟨i,j,lp,lc,rp,rc⟩ := pay
  exact ((label_iterate inv i b).trans (v.cash inv low _ lp lc)).trans
    ((label_iterate inv j (9*b-1)).trans (v.cash inv low _ rp rc)).symm

theorem Menu.call (v : Menu H) (inv : Row314CriticalTransfer.Inv P) (low : Below (rank H) P b)
    (s : S c) (fixed : Reserve c) (lt : c<b) : Q P c := by
  have h := v.fixed s fixed
  have valid := v.valid h
  have r : rank H c=c := inside h
  exact low c valid.1 valid.2 (by rw [r]; exact lt.trans_le (floor _ _))

theorem Menu.transfer (v : Menu H) (t : Transfer b c) (fixed : Reserve c) : Paid H b := by
  by_cases s : H b
  · intro P inv low
    have paid := v.call inv low (t.supported (v.sub s)) fixed t.less
    exact (t.left.labels inv).trans (paid.trans (t.right.labels inv).symm)
  exact v.outside t.valid s

#print axioms fine
#print axioms finite
#print axioms smallest
#print axioms First.request
#print axioms Menu.interval
#print axioms Menu.outside
#print axioms Menu.distinct
#print axioms Menu.forward
#print axioms Menu.transfer
end CollatzConjecture.Row314SparseReserve

namespace CollatzConjecture.Row314SparseReserve
open Row314SourcePrice (inside price)
open Row314CriticalTransfer (Inv Valid Active Distinct)
open Row314CommonRank (Below)
open Row314SparseTransport (Transfer Old)
open TriplingMersenneSupport (S)
open OneFamilyRetainedSource (ForwardPaid)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
open SparseReverseBlocks (buyer tower)

set_option maxHeartbeats 30000000
set_option maxRecDepth 85000

variable {H P : ℕ → Prop} {k b c q w v z : ℕ}

theorem reserve_deep (bin : 2^q*w=tower v) (bound : 4≤q) : Reserve (buyer v) := by
  have d : 16 ∣ tower v := by
    rw [←bin]
    exact dvd_mul_of_dvd_left (show 2^4 ∣ 2^q from pow_dvd_pow 2 bound) _
  right; right
  rw [show buyer v/144=v by unfold buyer; omega]
  exact Nat.mod_eq_zero_of_dvd d

theorem reserve_mixed (h : SparseMixedGate.Link k q w v) : Reserve (buyer v) := by
  have x := h.depth
  by_cases high : 4≤q
  · exact reserve_deep h.bin high
  have r : q=3 := by omega
  subst q
  have a := h.tern
  have d := h.bin
  change 27*w=55+65536*k at a
  change 8*w=17+243*v at d
  right; left
  unfold buyer
  omega

/-- The four old rules with a lower gate, together with the 89 transfer,
only need these addresses. The other two old rules use the interval alone. -/
def Lock (d : ℕ) : Prop :=
  d/144%2048=825 ∨ d/144%8192=37 ∨
    (∃ k p q w, SparseBalancedGate.Link k p q w (d/144)) ∨
    (∃ k i q z w, SparseLinearGate.Link k i q z w (d/144)) ∨
    ∃ l q w, SparseMixedGate.Link l q w (d/144)

def Tight (d : ℕ) : Prop := S d ∧ (Lock d ∨ Need d)

structure Policy (H : ℕ → Prop) : Prop where
  sub : ∀ ⦃c⦄, H c → S c
  fixed : ∀ ⦃c⦄, S c → Lock c → H c
  core : ∀ ⦃c⦄, Need c → H c

theorem lock_in (s : S c) (p : Lock c) : Reserve c := by
  have r := TriplingOneFamilySparseRequests.sparse_profile s
  rcases p with f|h|⟨i,p,q,u,z⟩|⟨i,j,q,y,u,z⟩|⟨l,q,u,z⟩
  · exact .inl f
  · right; right
    omega
  · have eq : buyer (c/144)=c := by unfold buyer; omega
    have y0 := reserve_deep z.bin (by have := z.high; omega)
    rwa [eq] at y0
  · have eq : buyer (c/144)=c := by unfold buyer; omega
    have y0 := reserve_deep z.bin (by have := z.timer.high; omega)
    rwa [eq] at y0
  have eq : buyer (c/144)=c := by unfold buyer; omega
  have y := reserve_mixed z
  rwa [eq] at y

theorem Menu.policy (m : Menu H) : Policy H :=
  ⟨fun _ h => m.sub h,fun _ s h => m.fixed s (lock_in s h),fun _ t => m.core t⟩

theorem tight : Policy Tight :=
  ⟨fun _ m => m.1,fun _ a b => ⟨a,.inl b⟩,fun _ m => ⟨sparse m,.inr m⟩⟩

theorem tight_sub (p : Policy H) (h : Tight c) : H c :=
  h.2.elim (p.fixed h.1) (fun t => p.core t)

theorem balanced {p} (h : SparseBalancedGate.Link k p q w v) : Lock (buyer v) := by
  right; right; left
  rw [show buyer v/144=v by unfold buyer; omega]
  exact ⟨k,p,q,w,h⟩

theorem linear_lock {i} (h : SparseLinearGate.Link k i q z w v) : Lock (buyer v) := by
  right; right; right; left
  rw [show buyer v/144=v by unfold buyer; omega]
  exact ⟨k,i,q,z,w,h⟩

theorem mixed (h : SparseMixedGate.Link k q w v) : Lock (buyer v) := by
  right; right; right; right
  rw [show buyer v/144=v by unfold buyer; omega]
  exact ⟨k,q,w,h⟩

theorem Policy.valid (v : Policy H) (s : H c) : Valid c := by
  have a := TriplingOneFamilySparseRequests.sparse_profile (v.sub s)
  exact ⟨by omega,by omega⟩

/-- The price interval is available on all positive integers, including
odd multiples of three omitted by the retained-source induction. -/
theorem Policy.interval (v : Policy H) (inv : Row314CriticalTransfer.Inv P) (low : Below (rank H) P b)
    (p : 0<z) (small : 196609*z≤rank H b) : P z ↔ P 1 := by
  by_contra miss
  obtain ⟨m,le,f⟩ := minimum p miss
  obtain ⟨c,h,k,diff⟩ := f.request inv
  have s := v.core h
  have r : rank H c=c := inside s
  have valid := v.valid s
  exact diff (low c valid.1 valid.2 (by omega))

theorem Policy.cash (v : Policy H) (inv : Row314CriticalTransfer.Inv P) (low : Below (rank H) P b) :
    ∀ x, 0<x → 196609*x≤b → (P x ↔ P 1) :=
  fun _ p l => v.interval inv low p (l.trans (floor H b))

theorem Policy.outside (v : Policy H) (valid : Valid b) (off : ¬H b) : Paid H b := by
  intro P inv low
  have f : rank H b=9*196609*b := by unfold rank price; rw [if_neg off]
  have p := valid.1
  have l := v.interval inv low p (by omega)
  have r := v.interval inv low (z:=9*b-1) (by omega) (by omega)
  exact l.trans r.symm

theorem Policy.active (v : Policy H) (a : Active (rank H) c) : H c ∧ rank H c=c := by
  obtain ⟨valid,P,inv,low,no⟩ := a
  have s : H c := by
    by_contra off
    exact no (v.outside valid off P inv low)
  exact ⟨s,inside s⟩

theorem Policy.distinct (v : Policy H) : Distinct (rank H) := by
  intro c d x y eq
  exact (v.active x).2.symm.trans (eq.trans (v.active y).2)

theorem Policy.forward (v : Policy H) (pay : ForwardPaid b) : Paid H b := by
  intro P inv low
  obtain ⟨i,j,lp,lc,rp,rc⟩ := pay
  exact ((label_iterate inv i b).trans (v.cash inv low _ lp lc)).trans
    ((label_iterate inv j (9*b-1)).trans (v.cash inv low _ rp rc)).symm

theorem Policy.call (v : Policy H) (inv : Row314CriticalTransfer.Inv P) (low : Below (rank H) P b)
    (s : S c) (fixed : Lock c) (lt : c<b) : Q P c := by
  have h := v.fixed s fixed
  have valid := v.valid h
  have r : rank H c=c := inside h
  exact low c valid.1 valid.2 (by rw [r]; exact lt.trans_le (floor _ _))

theorem Policy.transfer (v : Policy H) (t : Transfer b c) (fixed : Lock c) : Paid H b := by
  by_cases s : H b
  · intro P inv low
    have paid := v.call inv low (t.supported (v.sub s)) fixed t.less
    exact (t.left.labels inv).trans (paid.trans (t.right.labels inv).symm)
  exact v.outside t.valid s

theorem old881 (j : ℕ) : Lock (SparseGate881.c j) := by
  left
  unfold SparseGate881.c
  omega

theorem Policy.pair (m : Policy H) (p : Row314ReverseTernary.PairSmall 196609 b) :
    Paid H b :=
  fun _ inv low => SparseReversePaid.compare inv p (m.cash inv low)

theorem Policy.clock (m : Policy H) (p : SparseReverseClock.Mixed b) :
    Paid H b :=
  fun _ inv low => SparseReverseClock.transfer inv p (m.cash inv low)

theorem Policy.eight (m : Policy H) (h : SparseGate881Blocks.Lane b) : Paid H b := by
  obtain ⟨i,rfl,wit,p,a⟩ := h
  intro P inv low
  have s := (SparseGate881Paid.guard wit).2.1
  exact SparseGate881Paid.use_gate inv p a
    (m.call inv low s (old881 i) (SparseGate881.chart i).2.1) (m.cash inv low)

theorem Policy.mix (m : Policy H) (u : SparseMixedPurchase.Lane b) : Paid H b := by
  obtain ⟨l,q,w,v,rfl,h,wit,ph⟩ := u
  intro P inv low
  have s := (SparseMixedPurchase.guard h wit).2.1
  exact SparseMixedPurchase.splice inv h ph (m.call inv low s (mixed h) h.less) (m.cash inv low)

theorem Policy.balance (m : Policy H) (u : SparseBalancedPurchase.Lane b) : Paid H b := by
  obtain ⟨l,p,q,w,v,rfl,h,wit,ph⟩ := u
  intro P inv low
  have s := (SparseBalancedPurchase.guard h wit).2.1
  have r := balanced h
  have lt : buyer v<buyer l := by have := h.ratio.2; omega
  exact SparseBalancedPurchase.splice inv h ph (m.call inv low s r lt) (m.cash inv low)

theorem Policy.linear (m : Policy H) (u : SparseLinearPurchase.Lane b) : Paid H b := by
  obtain ⟨l,d,q,z,w,v,rfl,h,wit,ph⟩ := u
  intro P inv low
  have s := (SparseLinearPurchase.guard h wit).2.1
  have r := linear_lock h
  have lt : buyer v<buyer l := by have := h.ratio.2; omega
  exact SparseLinearPurchase.splice inv h ph (m.call inv low s r lt) (m.cash inv low)

theorem Policy.eightyNine (m : Policy H) {j}
    (h : OneFamilyRetainedSource.live (Row314Gate89.U j))
    (left : Row314SparseTransport.Meet (Row314Gate89.B j) (Row314Gate89.C j)) :
    Paid H (Row314Gate89.B j) := by
  exact m.transfer (Row314Gate89.transfer h left)
    (by right; left; unfold Row314Gate89.C; omega)

theorem Policy.base (m : Policy H) : Paid H 12826 :=
  m.eightyNine (j:=0) Row314Gate89.base.1 Row314Gate89.base.2

def Required (H : ℕ → Prop) (c : ℕ) : Prop :=
  H c ∧ Old c ∧ ¬ForwardPaid c ∧ ∀ d, Lock d → ¬Transfer c d

theorem Policy.required (m : Policy H) (a : Active (rank H) b) : Required H b := by
  have s := (m.active a).1
  obtain ⟨valid,P,inv,low,bad⟩ := a
  have no (paid : Paid H b) : False := bad (paid P inv low)
  exact ⟨s,⟨valid.1,m.sub s,fun h => no (m.pair h),fun h => no (m.clock h),
    fun h => no (m.eight h),fun h => no (m.mix h),
    fun h => no (m.balance h),fun h => no (m.linear h)⟩,
    fun h => no (m.forward h),fun _ r t => no (m.transfer t r)⟩

theorem Policy.replay (m : Policy H) (valid : Valid b)
    (prior : ¬Old b ∨ ForwardPaid b ∨ ∃ d, Lock d ∧ Transfer b d) : Paid H b := by
  intro P inv low
  by_contra bad
  obtain ⟨_,o,f,t⟩ := m.required ⟨valid,P,inv,low,bad⟩
  rcases prior with no|paid|⟨d,r,u⟩
  · exact no o
  · exact f paid
  exact t d r u

def Remaining (H P : ℕ → Prop) : Prop :=
  ∀ b, Required H b → Below (rank H) P b → Q P b

theorem Policy.all (m : Policy H) (inv : Row314CriticalTransfer.Inv P) (solve : Remaining H P) :
    ∀ c, Valid c → Q P c := by
  have all (k : ℕ) : ∀ c, Valid c → rank H c=k → Q P c := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c valid eq
      have low : Below (rank H) P c := fun d p a lt => ih _ (lt.trans_eq eq) d ⟨p,a⟩ rfl
      by_contra miss
      exact miss (solve c (m.required ⟨valid,P,inv,low,miss⟩) low)
  exact fun c h => all _ c h rfl

theorem Policy.open_steps_iff (m : Policy H) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining H ReachesOne := by
  constructor
  · intro done c r _
    have pos := r.2.1.1
    have all := collatz_of_open_steps done.1 done.2
    exact iff_of_true (all _ pos) (all (9*c-1) (by omega))
  intro solve
  have inv := reachesOne_shortcut_invariant
  have ok := m.all inv solve
  apply open_steps_of_collatz
  intro z p
  by_contra no
  have one : ReachesOne 1 := ⟨0,rfl⟩
  obtain ⟨n,_,f⟩ := minimum (P:=ReachesOne) p (fun h => no (h.mpr one))
  obtain ⟨c,h,_,bad⟩ := f.request inv
  exact bad (ok c (m.valid (m.core h)))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining Sharp ReachesOne := fine.policy.open_steps_iff

theorem finite_iff (L : ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining (Finite L) ReachesOne := (finite L).policy.open_steps_iff

theorem tight_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining Tight ReachesOne := tight.open_steps_iff

#print axioms lock_in
#print axioms tight_sub
#print axioms tight_iff
#print axioms balanced
#print axioms linear_lock
#print axioms mixed
#print axioms Policy.pair
#print axioms Policy.clock
#print axioms Policy.eight
#print axioms Policy.mix
#print axioms Policy.balance
#print axioms Policy.linear
#print axioms Policy.eightyNine
#print axioms Policy.base
#print axioms Policy.replay
#print axioms Policy.required
#print axioms Policy.open_steps_iff
#print axioms open_steps_iff
#print axioms finite_iff
end CollatzConjecture.Row314SparseReserve
