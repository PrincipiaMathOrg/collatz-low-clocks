import Collatz.Community.Ledger.Row314MoreOwnRowBooks
import Collatz.Community.Ledger.Row314NearEightyTwo
import Collatz.Community.Ledger.Row314DirectRank
import Collatz.Community.Ledger.Row314FirstMeet
import Collatz.Community.Ledger.WalletBottomFork

/-!
Read the three established E books at the parameter where the
comparison is made. Preserve membership in the actual list of gates.
-/
namespace CollatzConjecture.Row314RelayBridge
open MenuGateCertificates (Leaf GateOk Other mine_at Cls)
open ThreeHeightSixGateCertificates (Form value upper endpoint Gate connects)
open Row314CriticalTransfer (Inv Valid Active)
open Row314FourIntervalCore (clock_label)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 120000
set_option maxHeartbeats 62000000
set_option exponentiation.threshold 8192

abbrev menu : List Cls := Row314MoreOwnRowBooks.EEven.menu

def Row (x : ℕ) : Prop := x%288=244

theorem unit {c : ℕ} (r : Row c) : Valid c := by
  unfold Row at r
  constructor <;> omega

theorem on_row {c : ℕ} (h : Other menu c) : Row c := by
  obtain ⟨x,m,e,_⟩ := h
  change x∈([⟨576,244,576,245⟩,⟨1152,1108,1152,1109⟩,⟨2304,1684,2304,1685⟩,⟨2304,532,512,20⟩,⟨4608,532,1024,20⟩] : List Cls) at m
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
  unfold Row
  rcases m with rfl|rfl|rfl|rfl|rfl <;> simp only [] at e <;> omega

namespace Odd
open private EOdd.ls EOdd.valid EOdd.cov_sound EOdd.all from Collatz.Community.Ledger.Row314OwnRowBooks

def book : List Leaf := EOdd.ls

theorem check {l : Leaf} (m : l ∈ book) : l.Valid menu := (EOdd.valid l m).1

theorem pick (t : ℕ) :
    ∃ l ∈ book, ∃ k, value l.source k=658+1152*t := by
  obtain ⟨l,m,e⟩ := EOdd.cov_sound EOdd.ls 14 0 1 (by decide) EOdd.all t (Nat.mod_one t) (by omega)
  obtain ⟨_,b,s⟩ := EOdd.valid l m
  refine ⟨l,m,t/l.period,?_⟩
  change l.base+l.step*l.seed+l.step*l.period*(t/l.period) = _
  rw [b,s]
  calc
    _ = 658+1152*(l.seed+l.period*(t/l.period)) := by ring
    _ = _ := by rw [← e]

end Odd

namespace Even
open private EEven.ls EEven.valid EEven.cov_sound EEven.all from Collatz.Community.Ledger.Row314MoreOwnRowBooks

def book : List Leaf := EEven.ls

theorem check {l : Leaf} (m : l ∈ book) : l.Valid menu := (EEven.valid l m).1

theorem pick (t : ℕ) (off : t%262144≠0) :
    ∃ l ∈ book, ∃ k, value l.source k=82+1152*t := by
  obtain ⟨l,m,e⟩ := EEven.cov_sound EEven.ls 20 0 1 (by decide) EEven.all t (Nat.mod_one t) (by omega)
  obtain ⟨_,b,s⟩ := EEven.valid l m
  refine ⟨l,m,t/l.period,?_⟩
  change l.base+l.step*l.seed+l.step*l.period*(t/l.period) = _
  rw [b,s]
  calc
    _ = 82+1152*(l.seed+l.period*(t/l.period)) := by ring
    _ = _ := by rw [← e]

end Even

namespace Ball
open private Ball.ls Ball.valid Ball.cov_sound Ball.all from Collatz.Community.Ledger.Row314NearEightyTwo

def book : List Leaf := Ball.ls

theorem check {l : Leaf} (m : l ∈ book) : l.Valid menu := (Ball.valid l m).1

theorem pick (t : ℕ) :
    ∃ l ∈ book, ∃ k, value l.source k=82+301989888*t := by
  obtain ⟨l,m,e⟩ := Ball.cov_sound Ball.ls 15 0 1 (by decide) Ball.all t (Nat.mod_one t) (by omega)
  obtain ⟨_,b,s⟩ := Ball.valid l m
  refine ⟨l,m,t/l.period,?_⟩
  change l.base+l.step*l.seed+l.step*l.period*(t/l.period) = _
  rw [b,s]
  calc
    _ = 82+301989888*(l.seed+l.period*(t/l.period)) := by ring
    _ = _ := by rw [← e]

end Ball

variable {P : ℕ → Prop} {b c d x y k : ℕ} {l : Leaf} {g : Gate} {f : Form}

def Listed (l : Leaf) : Prop := l∈Odd.book ∨ l∈Even.book ∨ l∈Ball.book

theorem checked (m : Listed l) : l.Valid menu :=
  m.elim Odd.check (fun v => v.elim Even.check Ball.check)

theorem pick (h : b%576=82) : ∃ l, Listed l ∧ ∃ k, value l.source k=b := by
  by_cases e : b%1152=658
  · obtain ⟨l,m,k,p⟩ := Odd.pick (b/1152)
    exact ⟨l,.inl m,k,p.trans (by omega)⟩
  by_cases t : (b/1152)%262144=0
  · obtain ⟨l,m,k,p⟩ := Ball.pick (b/301989888)
    exact ⟨l,.inr (.inr m),k,p.trans (by omega)⟩
  obtain ⟨l,m,k,p⟩ := Even.pick (b/1152) t
  exact ⟨l,.inr (.inl m),k,p.trans (by omega)⟩

theorem leg (i : Inv P) (w : GateOk menu f g) (pay : Q P (value g.form k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨⟨pos,dv,_⟩,_⟩ := w
  have a := clock_label i g.form g.clocks k dv
  have b := clock_label i (upper g.form) g.clocks k (dvd_mul_of_dvd_right dv 9)
  rw [upper_value g.form k pos] at b
  have same := a.symm.trans (pay.trans b)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using same
  · simpa [Gate.entry, Gate.exit, h] using same.symm

theorem walk (i : Inv P) {gs : List Gate} {u v : Form}
    (ok : gs.all (fun g => decide (GateOk menu f g))=true)
    (r : connects u gs v=true)
    (pay : ∀ g∈gs, Q P (value g.form k)) :
    P (value u k) ↔ P (value v k) := by
  induction gs generalizing u with
  | nil =>
    have h : u=v := of_decide_eq_true r
    rw [h]
  | cons g gs ih =>
    obtain ⟨j,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨w,next⟩ := Bool.and_eq_true_iff.mp r
    have e : u=g.entry := of_decide_eq_true w
    rw [e]
    exact (leg i (of_decide_eq_true j) (pay _ (List.mem_cons_self ..))).trans
      (ih tail next (fun h m => pay _ (List.mem_cons_of_mem _ m)))

def Call (b c : ℕ) : Prop :=
  ∃ l, Listed l ∧ ∃ k, value l.source k=b ∧ ∃ g∈l.gates, value g.form k=c

theorem terms (h : Call b c) : Row c ∧ c≤2^34*b := by
  obtain ⟨l,m,k,rfl,g,j,rfl⟩ := h
  have w : GateOk menu l.source g :=
    of_decide_eq_true (List.all_eq_true.mp (checked m).2.2.1 g j)
  obtain ⟨⟨_,_,_,base,step⟩,mine⟩ := w
  refine ⟨on_row (mine_at mine k),?_⟩
  calc
    _ ≤ 2^34*l.source.constant+(2^34*l.source.slope)*k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value; ring

theorem on_leaf (i : Inv P) (m : Listed l) (e : value l.source k=b)
    (pay : ∀ g∈l.gates, Q P (value g.form k)) : Q P b := by
  obtain ⟨p,v,w,path⟩ := checked m
  have a := clock_label i l.source l.clocks k v
  have d := clock_label i (upper l.source) l.clocks k (dvd_mul_of_dvd_right v 9)
  rw [upper_value l.source k p] at d
  rw [←e]
  exact a.trans ((walk i w path pay).trans d.symm)

theorem covered (i : Inv P) (h : b%576=82)
    (pay : ∀ c, Call b c → Q P c) : Q P b := by
  obtain ⟨l,m,k,e⟩ := pick h
  exact on_leaf i m e (fun g j => pay _ ⟨l,m,k,e,g,j,rfl⟩)

#print axioms unit
#print axioms on_row
#print axioms Odd.pick
#print axioms Even.pick
#print axioms Ball.pick
#print axioms checked
#print axioms pick
#print axioms leg
#print axioms walk
#print axioms terms
#print axioms on_leaf
#print axioms covered
end CollatzConjecture.Row314RelayBridge

/-! Replace every use of the first scaled ticket inside E by a strictly
smaller comparison on the same 224 row. Both endpoints agree separately. -/
namespace CollatzConjecture.Row314RelayTicket
open Row314RelayBridge (Row Call unit terms)
open Row314CriticalTransfer (Inv Valid)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314FourIntervalCore (clock_label)
open WalletScaledReceipts (r0 r1 r2 book)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open OneFamilyChainEndToEnd (label_iterate)
set_option maxRecDepth 68000
set_option maxHeartbeats 30000000

abbrev B : Form := ⟨19252,1236950581248⟩
abbrev D : Form := ⟨18388,1174136684544⟩

variable {P : ℕ → Prop} {b c d x k : ℕ}

theorem same (i : Inv P) (t : ℕ) :
    (P (value B t) ↔ P (value D t)) ∧
    (P (9*value B t-1) ↔ P (9*value D t-1)) := by
  have l : endpoint B 37=endpoint D 29 := by decide +kernel
  have u : endpoint (upper B) 37=endpoint (upper D) 29 := by decide +kernel
  have p := clock_label i B 37 t (by decide +kernel)
  have q := clock_label i D 29 t (by decide +kernel)
  have r := clock_label i (upper B) 37 t (by decide +kernel)
  have s := clock_label i (upper D) 29 t (by decide +kernel)
  rw [l] at p
  rw [upper_value B t (by decide),u] at r
  rw [upper_value D t (by decide)] at s
  exact ⟨p.trans q.symm,r.trans s.symm⟩

def Clean (d : ℕ) : Prop := Row d ∧ d%1236950581248≠19252

def Sub (c d : ℕ) : Prop :=
  (Clean c ∧ d=c) ∨ ∃ k, c=value B k ∧ d=value D k

theorem cheaper (t : ℕ) :
    Clean (value D t) ∧ value D t<value B t ∧ 256*value D t=243*value B t+29092 := by
  unfold Clean Row
  simp only [value,B,D]
  constructor
  · constructor <;> omega
  constructor <;> omega

theorem swap (r : Row c) : ∃ d, Sub c d := by
  by_cases h : c%1236950581248=19252
  · exact ⟨value D (c/1236950581248),.inr ⟨c/1236950581248,by simp only [value,B];omega,rfl⟩⟩
  exact ⟨c,.inl ⟨⟨r,h⟩,rfl⟩⟩

theorem clean (s : Sub c d) : Clean d ∧ d≤c := by
  rcases s with ⟨g,rfl⟩|⟨k,rfl,rfl⟩
  · exact ⟨g,le_rfl⟩
  exact ⟨(cheaper k).1,(cheaper k).2.1.le⟩

theorem labels (s : Sub c d) (i : Inv P) : Q P c ↔ Q P d := by
  rcases s with ⟨_,rfl⟩|⟨k,rfl,rfl⟩
  · exact Iff.rfl
  unfold Q
  rw [(same i k).1,(same i k).2]

theorem rzero (t : ℕ) :
    WalletScaledReceipts.B r0 t=value B (32*t) := by
  simp only [WalletScaledReceipts.B,r0,B,value]
  omega

theorem outside (h : Row d) : WalletBottomFork.Outside d := by
  unfold Row at h
  unfold WalletBottomFork.Outside
  constructor <;> omega

theorem avoids (h : Clean d) {r : WalletScaledReceipts.Ticket}
    (m : r∈book) (t : ℕ) : d≠WalletScaledReceipts.B r t := by
  obtain ⟨row,e⟩ := h
  unfold Row at row
  simp only [book,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl <;>
    simp only [WalletScaledReceipts.B,r0,r1,r2] <;> omega

theorem ticket (h : Clean d) : WalletUniformScale.ticket d=false := by
  cases e : WalletUniformScale.ticket d
  · rfl
  obtain ⟨r,m,u⟩ := List.any_eq_true.mp e
  obtain ⟨t,v⟩ := WalletScaledReceipts.owner (WalletScaledReceipts.valid m) u
  exact (avoids h m t v).elim

theorem pure (J : ℕ → ℕ) (h : Clean d) (i : Inv P)
    (ok : WalletUniformScale.accepts J d=true) : Q P d := by
  obtain ⟨mark,hit⟩ := Bool.and_eq_true_iff.mp ok
  rcases Bool.or_eq_true_iff.mp mark with test|tick
  · have paid := WalletFifteenGap.sound i (Bool.and_eq_true_iff.mp test).2
    have l := label_iterate i 6 (64*d)
    have r := label_iterate i 6 (9*(64*d)-1)
    rw [WalletUniformScale.lower] at l
    rw [WalletUniformScale.upper d (unit h.1).1] at r
    exact l.symm.trans (paid.trans (r.trans (WalletFifteenGap.sound i hit).symm))
  obtain ⟨r,m,o⟩ := List.any_eq_true.mp tick
  obtain ⟨t,e⟩ := WalletScaledReceipts.hit (WalletScaledReceipts.valid m) o
  unfold WalletScaledReceipts.A at e
  exact (avoids h m t (by omega)).elim

theorem residual (h : Clean d) (i : Inv P) (no : ¬Q P d) (J : ℕ → ℕ) :
    WalletUnifiedResidual.Residual J d := by
  obtain ⟨p,u⟩ := unit h.1
  refine ⟨p,u,.inl h.1,?_,ticket h,?_,?_⟩
  · cases e : WalletUniformScale.accepts J d
    · rfl
    exact (no (pure J h i e)).elim
  · intro k _
    unfold WalletNativeAffordable.b WalletFifteenGap.B
    have r : d%288=244 := h.1
    omega
  · intro t
    unfold WalletLiteralReciprocal.b
    have r : d%288=244 := h.1
    omega

/-- For any actual E parameter, no smaller-wallet ticket is required. -/
def Ask (b d : ℕ) : Prop := ∃ c, Call b c ∧ Sub c d

theorem fee (q : Ask b d) : Clean d ∧ d≤2^34*b := by
  obtain ⟨_,j,s⟩ := q
  exact ⟨(clean s).1,(clean s).2.trans (terms j).2⟩

theorem needed (i : Inv P) (e : b%576=82) (bad : ¬Q P b) :
    ∃ d, Ask b d ∧ ¬Q P d := by
  by_contra absent
  apply bad
  apply Row314RelayBridge.covered i e
  intro c hit
  obtain ⟨d,s⟩ := swap (terms hit).1
  apply (labels s i).mpr
  exact Classical.byContradiction (fun no => absent ⟨d,⟨c,hit,s⟩,no⟩)

#print axioms same
#print axioms cheaper
#print axioms swap
#print axioms clean
#print axioms labels
#print axioms rzero
#print axioms outside
#print axioms avoids
#print axioms ticket
#print axioms pure
#print axioms residual
#print axioms fee
#print axioms needed
end CollatzConjecture.Row314RelayTicket

namespace CollatzConjecture.Row314RelayOnly
open Row314RelayBridge (Row unit)
open Row314RelayTicket (Clean Ask fee swap labels clean residual outside)
open Row314CriticalOriginal (old original_distinct two_original)
open Row314CriticalTransfer (Valid Inv Active Distinct Link exists_link)
open Row314CommonRank (Below parent)
open Row314DirectRank (Guarded guarded)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
set_option maxRecDepth 110000
set_option maxHeartbeats 62000000
set_option exponentiation.threshold 8192

variable {P S : ℕ → Prop} {b c d y : ℕ}

/-- Restrict to a literal call, with the first ticket substituted. The
caller has to pass the previous original guards and need the comparison
at strictly more than its own price. -/
def Requested (d : ℕ) : Prop :=
  ∃ b, Guarded b ∧ b%576=82 ∧ Ask b d ∧ old b<old d

def Live (d : ℕ) : Prop :=
  ∃ b, Active old b ∧ Ask b d ∧ old b<old d

structure Pool (S : ℕ → Prop) : Prop where
  sound : ∀ d, S d → Clean d
  supply : ∀ d, Live d → S d

theorem literal : Pool Requested where
  sound := by
    rintro d ⟨_,_,_,t,_⟩
    exact (fee t).1
  supply := by
    rintro d ⟨b,a,t,l⟩
    exact ⟨b,guarded a,(two_original a).1,t,l⟩

theorem exactPool : Pool Live where
  sound := by
    rintro d ⟨_,_,t,_⟩
    exact (fee t).1
  supply := fun _ t => t

theorem full : Pool Clean where
  sound := fun _ t => t
  supply := exactPool.sound

theorem real (a : Active old b) : b≤old b := by
  rcases (two_original a).2 with e|e
  · exact e.ge
  rw [e]
  exact Nat.le_mul_of_pos_left _ Row314CriticalOriginal.lp

theorem old_paid (h : Row d) : ¬Active old d := by
  intro a
  have r := (two_original a).1
  unfold Row at h
  omega

theorem needs (a : Active old b) (i : Inv P) (l : Below old P b) (no : ¬Q P b) :
    ∃ y, Ask b y ∧ old b<old y ∧ Live y ∧ ¬Q P y := by
  obtain ⟨y,t,f⟩ := Row314RelayTicket.needed i (two_original a).1 no
  have r := (fee t).1.1
  have v := unit r
  have w : old b<old y := by
    rcases lt_trichotomy (old b) (old y) with lt|eq|lt
    · exact lt
    · exact (old_paid r ⟨v,P,i,fun x p u t => l x p u (t.trans_eq eq.symm),f⟩).elim
    exact (f (l _ v.1 v.2 lt)).elim
  exact ⟨y,t,w,⟨b,a,t,w⟩,f⟩

/-- Only the given pool has face price. Off it the original lower-set
order is retained. No global lower bound on old is required. -/
noncomputable def rank (S : ℕ → Prop) (b : ℕ) : ℕ := by
  classical
  exact if S b then b else (2^34+1)*old b

def Prior (S P : ℕ → Prop) (d : ℕ) : Prop :=
  ∀ y, S y → y<d → Q P y

theorem face (h : S d) : rank S d=d := by rw [rank,if_pos h]

theorem restore (g : Pool S) (i : Inv P) (p : Prior S P d)
    (v : Valid b) (lt : 2^34*old b<d) : Q P b := by
  classical
  by_contra no
  have ex : ∃ k, ∃ x, Valid x ∧ old x=k ∧ k≤old b ∧ ¬Q P x :=
    ⟨_,b,v,rfl,le_rfl,no⟩
  obtain ⟨x,vx,e,h,f⟩ := Nat.find_spec ex
  have l : Below old P x := by
    intro c u r t
    by_contra deny
    have w := t.trans_eq e
    exact Nat.find_min ex w ⟨c,⟨u,r⟩,rfl,w.le.trans h,deny⟩
  have a : Active old x := ⟨vx,P,i,l,f⟩
  obtain ⟨y,t,_,h',bad⟩ := needs a i l f
  have k := (real a).trans (e.trans_le h)
  have hi := (fee t).2
  exact bad (p _ (g.supply _ h') (by omega))

theorem prior_iff (g : Pool S) (i : Inv P) (d : ℕ) :
    (∀ y, Valid y → rank S y<d → Q P y) ↔ Prior S P d := by
  constructor
  · intro p y h t
    exact p _ (unit (g.sound _ h).1) ((face h).trans_lt t)
  intro p y v t
  by_cases h : S y
  · exact p y h ((face h).symm.trans_lt t)
  rw [rank,if_neg h] at t
  exact restore g i p v (by omega)

theorem active (g : Pool S) (a : Active (rank S) d) : S d := by
  by_contra h
  obtain ⟨v,P,i,l,no⟩ := a
  have p := (prior_iff g i (rank S d)).mp (fun y r => l y r.1 r.2)
  by_cases z : old d=0
  · have olda : Active old d := ⟨v,P,i,fun y _ _ t => False.elim (by omega),no⟩
    have le := real olda
    have := v.1
    omega
  apply no
  apply restore g i p v
  rw [rank,if_neg h]
  omega

theorem cost (g : Pool S) (a : Active (rank S) d) : rank S d=d :=
  face (active g a)

theorem distinct (g : Pool S) : Distinct (rank S) := by
  intro b d u v e
  exact (cost g u).symm.trans (e.trans (cost g v))

theorem budget (g : Pool S) (i : Inv P) (h : S d) :
    Below (rank S) P d ↔ Prior S P d := by
  rw [←prior_iff g i d]
  constructor
  · intro l y v t
    exact l y v.1 v.2 (t.trans_eq (face h).symm)
  intro p y u r t
  exact p _ ⟨u,r⟩ (t.trans_eq (face h))

theorem row_budget (i : Inv P) (h : Clean d) :
    Below (rank Clean) P d ↔ (∀ y, Row y → y<d → Q P y) := by
  rw [budget full i h]
  constructor
  · intro p y r t
    obtain ⟨c,s⟩ := swap r
    exact (labels s i).mpr (p c (clean s).1 ((clean s).2.trans_lt t))
  exact fun all y v t => all _ v.1 t

/-- A link need not be a literal call. Its physical price is bounded by
a literal call of its own issuing buyer, evaluated at the same parameter. -/
theorem receipt (g : Pool S) (w : Link old b (rank S) d) :
    Guarded b ∧ b%576=82 ∧ old b<old d ∧
    ∃ y, Ask b y ∧ old b<old y ∧ S y ∧ d≤y ∧ y≤2^34*b ∧
      (∃ P : ℕ → Prop, Inv P ∧ Below old P b ∧ Below (rank S) P d ∧
        ¬Q P b ∧ ¬Q P y ∧ ¬Q P d) := by
  obtain ⟨P,i,l,r,no⟩ := w.separated
  obtain ⟨y,t,h,m,bad⟩ := needs w.active i l no
  have f := active g w.flip.active
  have s := g.supply y m
  have q : d≤y := le_of_not_gt (fun lt => bad ((budget g i f).mp r _ s lt))
  have price : old b<old d := by
    rcases w.first_cost.eq_or_lt with e|lt
    · have a : Active old d :=
        ⟨w.second,P,i,fun z p u t => l z p u (t.trans_eq e.symm),
          fun ok => no ((w.agreement i l r).mpr ok)⟩
      exact (old_paid (g.sound _ f).1 a).elim
    exact lt
  exact ⟨guarded w.active,(two_original w.active).1,price,y,t,h,s,q,(fee t).2,
    P,i,l,r,no,bad,fun ok => no ((w.agreement i l r).mpr ok)⟩

def Need (S : ℕ → Prop) (d : ℕ) : Prop :=
  S d ∧ (∀ J, WalletUnifiedResidual.Residual J d) ∧ WalletBottomFork.Outside d ∧
  ¬Active old d ∧
  ∃ b, Link old b (rank S) d ∧ Guarded b ∧ b%576=82 ∧ old b<old d ∧
    (∃ y, Ask b y ∧ old b<old y ∧ S y ∧ d≤y ∧ y≤2^34*b)

theorem necessary (g : Pool S) (a : Active (rank S) d) : Need S d := by
  obtain ⟨b,w,_⟩ := exists_link a original_distinct
  have f := active g a
  have c := g.sound _ f
  obtain ⟨P,i,_,no⟩ := a.2
  obtain ⟨gb,e,t,y,h,l,p,le,hi,_⟩ := receipt g w.flip
  exact ⟨f,residual c i no,outside c.1,old_paid c.1,b,w.flip,gb,e,t,y,h,l,p,le,hi⟩

theorem transfer (g : Pool S) (a : Active old b) :
    ∃! d, Link old b (rank S) d ∧ Need S d := by
  obtain ⟨d,w,u⟩ := exists_link a (distinct g)
  exact ⟨d,⟨w,necessary g w.flip.active⟩,fun _ h => u _ h.1⟩

theorem issuer (g : Pool S) (a : Active (rank S) d) :
    ∃! b, Link old b (rank S) d := by
  obtain ⟨b,w,u⟩ := exists_link a original_distinct
  exact ⟨b,w.flip,fun _ h => u _ h.flip⟩

def Remaining (S P : ℕ → Prop) :=
  ∀ d, Need S d → Prior S P d → Q P d

theorem all_valid (g : Pool S) (i : Inv P) (solve : Remaining S P) :
    ∀ b, Valid b → Q P b := by
  have h (k : ℕ) : ∀ d, Valid d → rank S d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have l : Below (rank S) P d := fun c p u t => ih _ (t.trans_eq eq) c ⟨p,u⟩ rfl
      by_contra no
      have a : Active (rank S) d := ⟨v,P,i,l,no⟩
      exact no (solve d (necessary g a) ((budget g i (active g a)).mp l))
  exact fun d v => h _ d v rfl

theorem open_steps_iff (g : Pool S) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining S ReachesOne := by
  constructor
  · intro done d h _
    have ok := collatz_of_open_steps done.1 done.2
    have p := (unit (g.sound d h.1).1).1
    exact iff_of_true (ok _ p) (ok (9*d-1) (by omega))
  intro solve
  have gates := all_valid g reachesOne_shortcut_invariant solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent; omega,by unfold parent; omega⟩

theorem sparse (S : ℕ → Prop) :
    PairedWalk.Sparse (Need S) := by
  have late : WalletDeadlinePairs.Diverges (fun k => k) :=
    fun n => ⟨n,fun _ l => l⟩
  exact (WalletUnifiedResidual.sparse _ late).subset (fun _ h => h.2.1 _)

theorem literal_only : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Requested ReachesOne :=
  open_steps_iff literal

theorem only224 : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Clean ReachesOne :=
  open_steps_iff full

/-- Two variants without semantic activity or a link in the open clause.
The wide one uses every smaller comparison on the single row. -/
def Callback (S P : ℕ → Prop) : Prop :=
  ∀ d, S d → (∀ J, WalletUnifiedResidual.Residual J d) →
    WalletBottomFork.Outside d → Prior S P d → Q P d

theorem callback_iff (g : Pool S) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Callback S ReachesOne := by
  constructor
  · intro done d h _ _ _
    have ok := collatz_of_open_steps done.1 done.2
    have p := (unit (g.sound _ h).1).1
    exact iff_of_true (ok _ p) (ok (9*d-1) (by omega))
  intro f
  exact (open_steps_iff g).mpr (fun d h => f d h.1 h.2.1 h.2.2.1)

theorem wallet224_iff (J : ℕ → ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ d, Row d → WalletUnifiedResidual.Residual J d → WalletBottomFork.Outside d →
      (∀ y, Row y → y<d → Q ReachesOne y) → Q ReachesOne d) := by
  constructor
  · intro done d r _ _ _
    have ok := collatz_of_open_steps done.1 done.2
    have p := (unit r).1
    exact iff_of_true (ok _ p) (ok (9*d-1) (by omega))
  intro f
  apply (callback_iff full).mpr
  intro d h t o p
  exact f d h.1 (t J) o ((row_budget reachesOne_shortcut_invariant h).mp
    ((budget full reachesOne_shortcut_invariant h).mpr p))

/-- An input from the old E profile, including the Hart address family,
is always paid at these prices. -/
theorem height_one (g : Pool S) (e : b%576=82) (i : Inv P)
    (l : Below (rank S) P b) : Q P b := by
  by_contra no
  have a : Active (rank S) b := ⟨⟨by omega,by omega⟩,P,i,l,no⟩
  have r : b%288=244 := (g.sound _ (active g a)).1
  omega

#print axioms callback_iff
#print axioms wallet224_iff
#print axioms height_one
#print axioms literal
#print axioms exactPool
#print axioms full
#print axioms real
#print axioms old_paid
#print axioms needs
#print axioms restore
#print axioms prior_iff
#print axioms active
#print axioms cost
#print axioms distinct
#print axioms budget
#print axioms row_budget
#print axioms receipt
#print axioms necessary
#print axioms transfer
#print axioms issuer
#print axioms all_valid
#print axioms open_steps_iff
#print axioms sparse
#print axioms literal_only
#print axioms only224
end CollatzConjecture.Row314RelayOnly
