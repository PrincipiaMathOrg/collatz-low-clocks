import Collatz.Community.Ledger.Row314UnitSingle

namespace CollatzConjecture.Row314OrbitRank
open Row314UnitSingle (Plan Root Early Bridge)
open Row314CriticalTransfer (Valid Inv Active Distinct Link)
open private align from Collatz.Community.Ledger.Row314CriticalTransfer
open Row314OrbitSource (Orbit self invariant)
open Row314CommonRank (Below)
open Row314UnitCore (First minimum lift_to_unit)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
set_option maxRecDepth 90000
set_option maxHeartbeats 48000000

structure ProgramData (Check : Plan → ℕ → ℕ → Prop) (Base : ℕ → Prop) where
  plan : Plan
  pick : ℕ → Option ℕ
  right : ∀ {n c}, pick n=some c → Check plan n c
  total : ∀ {n}, Base n → ∃ c, pick n=some c

abbrev Program := ProgramData Bridge Root

def single : Program where
  plan := Row314UnitSingle.spec
  pick := Row314UnitSingle.choose
  right := Row314UnitSingle.selected
  total := by
    intro n h
    obtain ⟨c,q,_⟩ := Row314UnitSingle.issue h
    exact ⟨c,q⟩

def Agree (P : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ z, 0 < z → z%3≠0 → z < m → (P z ↔ P 1)

variable {a : Program} {n c d i y k : ℕ} {P : ℕ → Prop}

theorem Agree.mono (s : Agree P n) (le : i ≤ n) : Agree P i :=
  fun z p u l => s z p u (l.trans_le le)

theorem root_agree (r : Root n) : Agree (Orbit n) n := by
  intro z zp u lt
  exact iff_of_false (r.2.2 _ zp u lt) (r.2.2 1 (by decide) (by decide) r.1)

theorem short (inv : Inv P) (v : Valid c) : Q P c ↔ (P c ↔ P (6*c-1)) := by
  have pos := v.1
  have e := inv (6*c-1)
  rw [OneFamilyRetainedSource.step_odd (by omega : (6*c-1)%2=1),
    show (3*(6*c-1)+1)/2=9*c-1 by omega] at e
  exact iff_congr Iff.rfl e.symm

theorem cheap (inv : Inv P) (v : Valid c) (s : Agree P (6*c)) : Q P c := by
  obtain ⟨p,u⟩ := v
  apply (short inv ⟨p,u⟩).mpr
  exact (s _ p (by omega) (by omega)).trans
    (s (6*c-1) (by omega) (by omega) (by omega)).symm

/-- First unit input issuing the request, capped at a sufficient price
for both arms. No orbit tests or reachability oracle enter this function. -/
def search (F : ℕ → Option ℕ) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let m:=search F d j
    if m < j then m else if j%3≠0 ∧ F j=some d then j else j+1

def rank (a : Program) (d : ℕ) : ℕ := search a.pick d (6*d)

theorem scan (F : ℕ → Option ℕ) (d j : ℕ) :
    search F d j ≤ j ∧
    (search F d j < j → (search F d j)%3≠0 ∧ F (search F d j)=some d) ∧
    (∀ i, i < j → i%3≠0 → F i=some d → search F d j ≤ i) := by
  induction j with
  | zero => simp [search]
  | succ j ih =>
    obtain ⟨b,h,p⟩ := ih
    simp only [search]
    split
    · rename_i lt
      refine ⟨b.trans (Nat.le_succ _),fun _ => h lt,?_⟩
      intro i il u f
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ il) with l|rfl
      · exact p i l u f
      exact b
    rename_i no
    have ej : search F d j=j := le_antisymm b (le_of_not_gt no)
    split
    · rename_i hit
      refine ⟨Nat.le_succ _,fun _ => hit,?_⟩
      intro i il u f
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ il) with l|rfl
      · exact ej.symm.trans_le (p i l u f)
      exact le_rfl
    rename_i miss
    refine ⟨le_rfl,fun l => (lt_irrefl _ l).elim,?_⟩
    intro i il u f
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ il) with l|rfl
    · exact (not_le_of_gt l (ej.symm.trans_le (p i l u f))).elim
    exact (miss ⟨u,f⟩).elim

theorem upper (a : Program) (d : ℕ) : rank a d ≤ 6*d := (scan a.pick d _).1

theorem at_price (lt : rank a d < 6*d) :
    rank a d%3≠0 ∧ a.pick (rank a d)=some d := (scan a.pick d _).2.1 lt

theorem paid_by (u : n%3≠0) (hit : a.pick n=some d) : rank a d ≤ n := by
  rcases lt_or_ge n (6*d) with h|h
  · exact (scan a.pick d (6*d)).2.2 n h u hit
  exact (upper a d).trans h

theorem earlier (a : Program) (inv : Inv P) (s : Agree P k)
    (v : Valid d) (l : rank a d < k) : Q P d := by
  rcases (upper a d).eq_or_lt with e|lt
  · exact cheap inv v (s.mono (e.symm.trans_le l.le))
  obtain ⟨u,r⟩ := at_price lt
  obtain ⟨z,⟨pz,uz,lz⟩,eq⟩ := (a.right r).labels inv
  exact eq.mpr ((s _ (pz.trans lz) u l).trans (s z pz uz (lz.trans l)).symm)

theorem prior (a : Program) (inv : Inv P)
    (low : Below (rank a) P c) : Agree P (rank a c) := by
  intro z zp u lt
  by_contra no
  obtain ⟨m,le,first⟩ := minimum zp u no
  obtain ⟨d,h⟩ := a.total ⟨first.large,first.unit,first.clean inv⟩
  have v := (a.right h).1.1
  have yes := low d v.1 v.2 ((paid_by first.unit h).trans_lt (le.trans_lt lt))
  obtain ⟨x,⟨px,ux,lx⟩,eq⟩ := (a.right h).labels inv
  exact first.differs ((eq.mp yes).trans (first.prior _ px ux lx))

theorem below_iff (a : Program) (inv : Inv P) (c : ℕ) :
    Below (rank a) P c ↔ Agree P (rank a c) :=
  ⟨prior a inv,fun s d p u l => earlier a inv s ⟨p,u⟩ l⟩

theorem at_root (r : Root n) (pick : a.pick n=some d) :
    rank a d=n ∧ Active (rank a) d := by
  have le := paid_by r.2.1 pick
  have v := (a.right pick).1.1
  have fail : ¬Q (Orbit n) d := by
    obtain ⟨z,⟨p,u,lt⟩,eq⟩ := (a.right pick).labels (invariant n)
    exact fun h => r.2.2 _ p u lt ((eq.mp h).mp (self _))
  have full := root_agree r
  have e : rank a d=n := le_antisymm le
    (le_of_not_gt (fun lt => fail (earlier a (invariant n) full v lt)))
  exact ⟨e,v,Orbit n,invariant n,(below_iff a (invariant n) d).mpr (full.mono le),fail⟩

theorem record (inv : Inv P) (v : Valid d) (low : Below (rank a) P d)
    (bad : ¬Q P d) :
    a.pick (rank a d)=some d ∧ rank a d < 6*d ∧ First P (rank a d) := by
  have s := prior a inv low
  have lt : rank a d < 6*d := lt_of_not_ge (fun no => bad (cheap inv v (s.mono no)))
  obtain ⟨u,h⟩ := at_price lt
  obtain ⟨x,⟨p,f,l⟩,eq⟩ := (a.right h).labels inv
  exact ⟨h,lt,lt_of_le_of_lt (Nat.succ_le_of_lt p) l,u,fun yes => bad (eq.mpr (yes.trans (s x p f l).symm)),s⟩

theorem active (h : Active (rank a) d) :
    Root (rank a d) ∧ a.pick (rank a d)=some d ∧ rank a d < 6*d := by
  obtain ⟨v,P,inv,low,no⟩ := h
  obtain ⟨pick,lt,f⟩ := record inv v low no
  exact ⟨⟨f.large,f.unit,f.clean inv⟩,pick,lt⟩

theorem exact_cases (a : Program) (d : ℕ) :
    Active (rank a) d ↔ ∃ n, Root n ∧ a.pick n=some d := by
  constructor
  · intro h
    exact ⟨rank a d,(active h).1,(active h).2.1⟩
  rintro ⟨_,r,q⟩
  exact (at_root r q).2

theorem unique (a : Program) (r : Root n) :
    ∃! d, Active (rank a) d ∧ rank a d=n := by
  obtain ⟨d,p⟩ := a.total r
  obtain ⟨eq,h⟩ := at_root r p
  refine ⟨d,⟨h,eq⟩,?_⟩
  rintro c ⟨ac,e⟩
  have q := (active ac).2.1
  rw [e] at q
  exact Option.some.inj (q.symm.trans p)

theorem distinct (a : Program) : Distinct (rank a) := by
  intro d c hd hc eq
  have u := (active hd).2.1
  rw [eq] at u
  exact Option.some.inj (u.symm.trans (active hc).2.1)

theorem required (h : Active (rank single) d) :
    d%72≠10 ∧ d < 257*rank single d ∧ d ≤ 256*rank single d+179 ∧
    rank single d < 6*d := by
  have f := active h
  have b := (single.right f.2.1).1
  exact ⟨b.2.1,b.2.2.1,b.2.2.2,f.2.2⟩

theorem pinned (inv : Inv P) (h : Root n) (hit : a.pick n=some d)
    (low : Below (rank a) P d) : Q P d ↔ (P n ↔ P 1) := by
  obtain ⟨z,⟨p,u,l⟩,eq⟩ := (a.right hit).labels inv
  have full := prior a inv low
  rw [(at_root h hit).1] at full
  exact eq.trans (iff_congr Iff.rfl (full z p u l))

theorem exchange {b : Program} (r : Root n) (l : a.pick n=some d) (h : b.pick n=some c) :
    Link (rank a) d (rank b) c := by
  have ad := at_root r l
  have bc := at_root r h
  have fd := (a.right l).1.1
  have fc := (b.right h).1.1
  have low : Below (rank a) (Orbit n) d :=
    (below_iff _ (invariant n) _).mpr ((root_agree r).mono ad.1.le)
  have right : Below (rank b) (Orbit n) c :=
    (below_iff _ (invariant n) _).mpr ((root_agree r).mono bc.1.le)
  have bad : ¬Q (Orbit n) d := fun hq =>
    r.2.2 1 (by decide) (by decide) r.1 (((pinned (invariant n) r l low).mp hq).mp (self _))
  apply align fd fc ⟨Orbit n,invariant n,low,right,bad⟩
  intro P inv la lb ok
  exact (pinned inv r l la).mpr ((pinned inv r h lb).mp ok)

variable {V : ℕ → ℕ} {x : ℕ}

/-- The source attached to a previous buyer is independent of the chosen
one-comparison cover. This holds even for opposite orientations. -/
theorem across {b : Program} (l : Link V x (rank a) d)
    (hit : b.pick (rank a d)=some c) : Link V x (rank b) c := by
  obtain ⟨r,h,_⟩ := active l.flip.active
  have pos := at_root r hit
  have eq (F : ℕ → Prop) (inv : Inv F) :
      Below (rank a) F d ↔ Below (rank b) F c := by
    rw [below_iff a inv,below_iff b inv,pos.1]
  obtain ⟨P,inv,low,first,bad⟩ := l.separated
  apply align l.first pos.2.1 ⟨P,inv,low,(eq P inv).mp first,bad⟩
  intro F u left right yes
  have t := (eq F u).mpr right
  exact (l.agreement u left t).mpr
    ((pinned u r h t).mpr ((pinned u r hit right).mp yes))

def Origin (V : ℕ → ℕ) (x n : ℕ) :=
  ∃ d, Link V x (rank single) d ∧ rank single d=n

theorem assigned (h : Active V x) : ∃! n, Origin V x n := by
  obtain ⟨d,l,u⟩ := Row314CriticalTransfer.exists_link h (distinct single)
  refine ⟨rank single d,⟨d,l,rfl⟩,?_⟩
  rintro _ ⟨c,k,rfl⟩
  rw [u c k]

theorem Origin.root (o : Origin V x n) : Root n := by
  obtain ⟨_,l,rfl⟩ := o
  exact (active l.flip.active).1

theorem Origin.link (o : Origin V x n) (a : Program) :
    ∃ d, a.pick n=some d ∧ Link V x (rank a) d := by
  obtain ⟨_,l,rfl⟩ := o
  obtain ⟨d,h⟩ := a.total (active l.flip.active).1
  exact ⟨d,h,across l h⟩

theorem Origin.unique (o : Origin V x n) (e : Origin V y n) (sep : Distinct V) : x=y := by
  obtain ⟨d,l,rfl⟩ := o
  obtain ⟨c,g,h⟩ := e
  have eq := distinct single g.flip.active l.flip.active h
  subst c
  exact l.flip.unique g.flip sep

theorem represented (s : Distinct V) (r : Root n) :
    ∃! x, Origin V x n := by
  obtain ⟨d,w⟩ := single.total r
  obtain ⟨e,h⟩ := at_root r w
  obtain ⟨x,l,_⟩ := Row314CriticalTransfer.exists_link h s
  have o : Origin V x n := ⟨d,l.flip,e⟩
  exact ⟨x,o,fun _ t => t.unique o s⟩

theorem Origin.obstruction (o : Origin V x n) :
    ∃ P : ℕ → Prop, Inv P ∧ Below V P x ∧ ¬Q P x ∧ First P n := by
  obtain ⟨d,l,rfl⟩ := o
  obtain ⟨P,inv,low,both,bad⟩ := l.separated
  have no : ¬Q P d := fun y => bad ((l.agreement inv low both).mpr y)
  exact ⟨P,inv,low,bad,(record inv l.second both no).2.2⟩

theorem Origin.price {p : Plan} (o : Origin V x n)
    (q : Bridge p n c) : V x ≤ V c := by
  obtain ⟨P,inv,low,_,f⟩ := o.obstruction
  obtain ⟨z,⟨zp,u,l⟩,eq⟩ := q.labels inv
  have v := q.1.1
  refine le_of_not_gt (fun lt => f.differs ?_)
  exact (eq.mp (low c v.1 v.2 lt)).trans (f.prior z zp u l)

def Remaining (a : Program) (P : ℕ → Prop) : Prop :=
  ∀ n d, Root n → a.pick n=some d → Below (rank a) P d → Q P d

private theorem upper_pos {d : ℕ} (h : 0 < d) : 0 < 9*d-1 := by omega

theorem open_steps_iff (a : Program) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining a ReachesOne := by
  constructor
  · intro done n d _ hit _
    have ok := collatz_of_open_steps done.1 done.2
    have p := (a.right hit).1.1.1
    exact iff_of_true (ok _ p) (ok _ (upper_pos p))
  intro solve
  have inv := reachesOne_shortcut_invariant
  apply open_steps_of_collatz
  intro z p
  obtain ⟨w,pw,u,_,h⟩ := lift_to_unit inv p
  by_contra no
  have bad : ¬(ReachesOne w ↔ ReachesOne 1) :=
    fun s => no (h.mpr (s.mpr ⟨0,rfl⟩))
  obtain ⟨m,_,f⟩ := minimum pw u bad
  have r : Root m := ⟨f.large,f.unit,f.clean inv⟩
  obtain ⟨d,q⟩ := a.total r
  have low : Below (rank a) ReachesOne d :=
    (below_iff a inv d).mpr (by rw [(at_root r q).1]; exact f.prior)
  exact f.differs ((pinned inv r q low).mp (solve m d r q low))

#print axioms scan
#print axioms prior
#print axioms below_iff
#print axioms at_root
#print axioms record
#print axioms exact_cases
#print axioms unique
#print axioms distinct
#print axioms required
#print axioms pinned
#print axioms exchange
#print axioms across
#print axioms assigned
#print axioms represented
#print axioms Origin.obstruction
#print axioms Origin.price
#print axioms open_steps_iff
end CollatzConjecture.Row314OrbitRank
