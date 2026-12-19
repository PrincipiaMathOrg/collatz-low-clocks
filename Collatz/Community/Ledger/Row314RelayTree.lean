import Collatz.Community.Ledger.Row314RankCut
import Collatz.Community.Ledger.Row314FirstCut
import Collatz.Community.Ledger.Row314FirstMeet
import Collatz.Community.Ledger.Row314RelaySpan
import Collatz.Community.Ledger.Row314CommonSparse
import Collatz.Community.Ledger.Row314WideRank

namespace CollatzConjecture.Row314RelayTree
open Row314CriticalTransfer (Active Valid Inv Distinct)
open Row314CommonRank (Below)
open Row314RankCut (Side outside separated)
open Row314OrbitSource (Orbit self invariant)
open Row314OrbitRank (single)
open Row314UnitSingle (Root)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 50000000
set_option maxRecDepth 66000

variable {U : ℕ → ℕ} {P : ℕ → Prop} {x y z w u v b c k l : ℕ}

theorem collapse (i : Inv P) (ok : ∀ b, Active U b → Q P b) (px : 0<x) :
    P x ↔ P 1 := by
  classical
  have all (d : ℕ) (v : Valid d) : Q P d := by
    by_contra no
    have ex : ∃ j, ∃ y, Valid y ∧ U y=j ∧ ¬Q P y := ⟨_,d,v,rfl,no⟩
    obtain ⟨a,t,e,bad⟩ := Nat.find_spec ex
    have h : Below U P a := by
      intro r p u l
      by_contra f
      exact Nat.find_min ex (l.trans_eq e) ⟨r,⟨p,u⟩,rfl,f⟩
    exact bad (ok a ⟨t,P,i,h,bad⟩)
  obtain ⟨j,p,t,_,q⟩ := Row314UnitCore.lift_to_unit i px
  apply q.trans
  by_contra no
  obtain ⟨n,_,f⟩ := Row314UnitCore.minimum p t no
  have r : Root n := ⟨f.large,f.unit,f.clean i⟩
  obtain ⟨d,h⟩ := single.total r
  obtain ⟨a,⟨pos,unit,lt⟩,e⟩ := (single.right h).labels i
  exact f.differs ((e.mp (all _ (single.right h).1.1)).trans (f.prior a pos unit lt))

/-- The two possible orientations of a comparison. -/
def Ends (b z w : ℕ) := (z=b ∧ w=9*b-1) ∨ (z=9*b-1 ∧ w=b)

theorem Ends.rev (g : Ends b z w) : Ends b w z :=
  g.elim (fun t => .inr ⟨t.2,t.1⟩) (fun t => .inl ⟨t.2,t.1⟩)

theorem Ends.positive (g : Ends b z w) (p : 0<b) : 0<z ∧ 0<w := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem Ends.labels (g : Ends b z w) (h : Q P b) : P z ↔ P w := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  exact h.symm

theorem Ends.test (g : Ends b z w) (h : P z ↔ P w) : Q P b := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  exact h.symm

theorem Ends.compare (g : Ends b z w) (f : Ends b u v) : w=v ∨ w=u := by
  unfold Ends at *
  rcases g with ⟨a,d⟩|⟨a,d⟩ <;> rcases f with ⟨e,h⟩|⟨e,h⟩ <;> omega

/-- A length counts only active comparisons. Each intervening ordinary
orbit contact can have two independent finite clocks. -/
def Walk (U : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,x,y => Orbit x y
  | k+1,x,y => ∃ b z w, Active U b ∧ Ends b z w ∧ Orbit x z ∧ Walk U k w y

theorem changeStart (a : Orbit u x) (h : Walk U k x y) : Walk U k u y := by
  cases k with
  | zero => exact a.chain h
  | succ k =>
    obtain ⟨b,z,w,e,g,t,rest⟩ := h
    exact ⟨b,z,w,e,g,a.chain t,rest⟩

theorem connected (U : ℕ → ℕ) (px : 0<x) (py : 0<y) : ∃ k, Walk U k x y := by
  let R := fun u => ∃ k, Walk U k u y
  have i : Inv R := by
    intro a
    have t : Orbit a (shortcutStep a) := ⟨1,0,rfl⟩
    exact ⟨fun ⟨k,h⟩ => ⟨k,changeStart t.rev h⟩,
      fun ⟨k,h⟩ => ⟨k,changeStart t h⟩⟩
  have ok : ∀ a, Active U a → Q R a := by
    intro a e
    constructor
    · rintro ⟨j,l⟩
      exact ⟨j+1,a,9*a-1,a,e,.inr ⟨rfl,rfl⟩,self _,l⟩
    rintro ⟨j,l⟩
    exact ⟨j+1,a,a,9*a-1,e,.inl ⟨rfl,rfl⟩,self _,l⟩
  exact (collapse i ok px).mpr ((collapse i ok py).mp ⟨0,self y⟩)

noncomputable def distance (U : ℕ → ℕ) (x y : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, Walk U k x y then Nat.find h else 0

theorem shortest (U : ℕ → ℕ) (px : 0<x) (py : 0<y) :
    Walk U (distance U x y) x y := by
  classical
  have h := connected U px py
  rw [distance,dif_pos h]
  exact Nat.find_spec h

theorem minimal (h : Walk U k x y) : distance U x y ≤ k := by
  classical
  have t : ∃ j, Walk U j x y := ⟨k,h⟩
  rw [distance,dif_pos t]
  exact Nat.find_min' t h

theorem zero (U : ℕ → ℕ) (px : 0<x) (py : 0<y) :
    distance U x y=0 ↔ Orbit x y := by
  constructor
  · intro t
    have h := shortest U px py
    rw [t] at h
    exact h
  intro a
  exact Nat.eq_zero_of_le_zero (minimal (U:=U) (x:=x) (y:=y) (k:=0) a)

def Along (U : ℕ → ℕ) (x y b : ℕ) :=
  Active U b ∧ ¬(Side U b x ↔ Side U b y)

def Adjacent (U : ℕ → ℕ) (x y b : ℕ) :=
  Along U x y b ∧ ∃ z w, Ends b z w ∧ Orbit x z

/-- Every walk crossing the cut of b reaches the far endpoint of b.
Discard the prefix through its first such crossing. -/
theorem shorten (s : Distinct U) (a : Active U b) (g : Ends b z w)
    (h : Walk U k x y) (near : Side U b x ↔ Side U b z)
    (far : ¬(Side U b x ↔ Side U b y)) : ∃ j, j<k ∧ Walk U j w y := by
  induction k generalizing x with
  | zero =>
    have t : Orbit x y := h
    exact (far (t.labels (Row314RankCut.invariant U b))).elim
  | succ k ih =>
    obtain ⟨c,u,v,hc,f,i,r⟩ := h
    have eq := i.labels (Row314RankCut.invariant U b)
    by_cases e : c=b
    · subst c
      rcases g.compare f with same|wrong
      · exact ⟨k,Nat.lt_succ_self k,same.symm ▸ r⟩
      have hz : Side U b z ↔ Side U b w := near.symm.trans (wrong.symm ▸ eq)
      exact (separated s a (g.test hz)).elim
    have step := eq.trans (f.labels (outside hc e))
    obtain ⟨j,l,p⟩ := ih r (step.symm.trans near) (fun t => far (step.trans t))
    exact ⟨j,Nat.lt_succ_of_lt l,p⟩

theorem adjacent (s : Distinct U) (px : 0<x) (py : 0<y) (no : ¬Orbit x y) :
    ∃ b, Adjacent U x y b := by
  have p := shortest U px py
  cases e : distance U x y with
  | zero => exact (no ((zero U px py).mp e)).elim
  | succ k =>
    rw [e] at p
    obtain ⟨b,z,w,a,g,hit,rest⟩ := p
    refine ⟨b,⟨a,?_⟩,z,w,g,hit⟩
    intro same
    have near := hit.labels (Row314RankCut.invariant U b)
    have far : ¬(Side U b w ↔ Side U b y) :=
      fun t => separated s a (g.test (near.symm.trans (same.trans t.symm)))
    obtain ⟨j,lt,r⟩ := shorten s a g.rev rest Iff.rfl far
    have le := minimal (changeStart hit r)
    omega

theorem beside (h : Adjacent U x y b) (ne : b≠c) :
    (Side U c b ↔ Side U c x) ∧ (Side U c (9*b-1) ↔ Side U c x) := by
  obtain ⟨⟨a,_⟩,z,w,g,t⟩ := h
  have e := t.labels (Row314RankCut.invariant U c)
  have k := outside a ne
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨e.symm,k.symm.trans e.symm⟩
  exact ⟨k.trans e.symm,e.symm⟩

theorem unique (px : 0<x) (py : 0<y) (h : Adjacent U x y b) (g : Adjacent U x y c) :
    b=c := by
  by_contra ne
  let R := fun t => (Side U b t ↔ Side U b x) ∨ (Side U c t ↔ Side U c x)
  have i : Inv R := fun d =>
    or_congr (iff_congr (Row314RankCut.invariant U b d) Iff.rfl)
      (iff_congr (Row314RankCut.invariant U c d) Iff.rfl)
  have ok : ∀ d, Active U d → Q R d := by
    intro d a
    by_cases eb : d=b
    · subst d
      obtain ⟨l,r⟩ := beside h ne
      exact iff_of_true (.inr l) (.inr r)
    by_cases ec : d=c
    · subst d
      obtain ⟨l,r⟩ := beside g (Ne.symm ne)
      exact iff_of_true (.inl l) (.inl r)
    exact or_congr (iff_congr (outside a eb) Iff.rfl) (iff_congr (outside a ec) Iff.rfl)
  have ry := (collapse i ok py).mpr ((collapse i ok px).mp (.inl Iff.rfl))
  exact ry.elim (fun t => h.1.2 t.symm) (fun t => g.1.2 t.symm)

theorem single_edge (s : Distinct U) (px : 0<x) (py : 0<y) (no : ¬Orbit x y) :
    ∃! b, Adjacent U x y b := by
  obtain ⟨b,t⟩ := adjacent s px py no
  exact ⟨b,t,fun _ h => unique px py h t⟩

theorem drop (s : Distinct U) (px : 0<x) (py : 0<y)
    (h : Along U x y b) (g : Ends b z w) (t : Orbit x z) :
    distance U x y=distance U w y + 1 := by
  have pw := (g.positive h.1.1.1).2
  obtain ⟨j,lt,q⟩ := shorten s h.1 g (shortest U px py)
    (t.labels (Row314RankCut.invariant U b)) h.2
  have l := minimal q
  have p : Walk U (distance U w y+1) x y :=
    ⟨b,z,w,h.1,g,t,shortest U pw py⟩
  have m := minimal p
  omega

theorem rest (s : Distinct U) (h : Along U x y b) (g : Ends b z w)
    (t : Orbit x z) (c : ℕ) : Along U w y c ↔ Along U x y c ∧ c≠b := by
  by_cases eq : c=b
  · subst c
    have near := t.labels (Row314RankCut.invariant U b)
    have off : ¬(Side U b z ↔ Side U b w) := fun k => separated s h.1 (g.test k)
    have far := h.2
    unfold Along
    tauto
  have same := (t.labels (Row314RankCut.invariant U c)).trans
    (g.labels (outside h.1 (Ne.symm eq)))
  unfold Along
  tauto

/-- Only the edges whose individual cuts separate x and y are needed. -/
theorem labels (s : Distinct U) (i : Inv P) (px : 0<x) (py : 0<y)
    (ok : ∀ c, Along U x y c → Q P c) : P x ↔ P y := by
  have aux (k : ℕ) : ∀ d, 0<d → distance U d y=k →
      (∀ c, Along U d y c → Q P c) → (P d ↔ P y) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d pd eq pay
      by_cases hit : Orbit d y
      · exact hit.labels i
      obtain ⟨b,h,z,w,g,t⟩ := adjacent s pd py hit
      have lower := drop s pd py h g t
      have tail := ih (distance U w y) (by omega) w (g.positive h.1.1.1).2 rfl
        (fun c l => pay c (((rest s h g t c).mp l).1))
      exact (t.labels i).trans ((g.labels (pay _ h)).trans tail)
  exact aux _ x px rfl ok

/-- Paying all but one edge along this path leaves precisely that
comparison, for invariant labels in either orientation. -/
theorem sole (s : Distinct U) (i : Inv P) (px : 0<x) (py : 0<y)
    (a : Along U x y b) (ok : ∀ c, Along U x y c → c≠b → Q P c) :
    Q P b ↔ (P x ↔ P y) := by
  constructor
  · intro h
    apply labels s i px py
    intro c g
    by_cases e : c=b
    · exact e.symm ▸ h
    exact ok _ g e
  intro eq
  by_contra no
  have m : Inv (Row314RankCut.mix P (Side U b)) :=
    fun c => iff_congr (i c) (Row314RankCut.invariant U b c)
  have all (c : ℕ) (g : Along U x y c) : Q (Row314RankCut.mix P (Side U b)) c := by
    by_cases e : c=b
    · subst c
      exact Row314RankCut.both no (separated s a.1)
    exact Row314RankCut.together (ok _ g e) (outside g.1 e)
  have same := labels s m px py all
  unfold Row314RankCut.mix at same
  exact a.2 (by tauto)

theorem contact (a : Adjacent U x y b) : ¬Q (Orbit x) b := by
  obtain ⟨⟨act,_⟩,z,w,g,t⟩ := a
  intro e
  have other := (g.labels e).mp t
  obtain ⟨_,P,i,_,bad⟩ := act
  exact bad (g.test ((t.labels i).symm.trans (other.labels i)))

theorem incident (a : Along U x y b) (hit : Orbit x b ∨ Orbit x (9*b-1)) :
    Adjacent U x y b := by
  refine ⟨a,?_⟩
  rcases hit with t|t
  · exact ⟨_,_,.inl ⟨rfl,rfl⟩,t⟩
  exact ⟨_,_,.inr ⟨rfl,rfl⟩,t⟩

theorem swap (a : Along U x y b) : Along U y x b :=
  ⟨a.1,fun h => a.2 h.symm⟩

#print axioms labels
#print axioms sole
#print axioms contact
#print axioms incident
#print axioms collapse
#print axioms connected
#print axioms shortest
#print axioms zero
#print axioms shorten
#print axioms adjacent
#print axioms unique
#print axioms single_edge
#print axioms drop
#print axioms rest
end CollatzConjecture.Row314RelayTree

namespace CollatzConjecture.Row314RelayEnds
open Row314CriticalTransfer (Valid Inv Active Distinct)
open Row314CriticalOriginal (old original_distinct)
open Row314RelayTree (Along Adjacent Ends distance single_edge)
open Row314FirstCut (Genuine root)
open Row314OrbitRank (Origin Agree)
open Row314OrbitSource (Orbit self invariant)
open Row314RankCut (Side)
open Row314UpperCriterion (Moved)
open Row314JointUnit (Source)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 60000000
set_option maxRecDepth 70000
variable {U : ℕ → ℕ} {P : ℕ → Prop} {a b c d n j x y : ℕ}

theorem not_one (f : Genuine n) : ¬Orbit n 1 :=
  fun h => (root f).2.2 1 (by decide) (by decide) f.large h

theorem max_edge (s : Distinct U) (f : Genuine n) (q : Origin U b n) :
    Along U n 1 b ∧ ∀ c, Along U n 1 c → U c≤U b := by
  refine ⟨⟨Row314FirstCut.active q,Row314FirstCut.fails s q f⟩,?_⟩
  intro c e
  by_contra! lt
  have i := Row314RankCut.invariant U c
  have l : Below U (Side U c) b := fun y p u t => Row314RankCut.below U c y p u (t.trans lt)
  have v := (Row314FirstCut.active q).1
  exact e.2 ((Row314FirstCut.identifies f q i l).mp (Row314RankCut.below U c b v.1 v.2 lt))

theorem by_one (h : Adjacent U 1 n c) :
    (ReachesOne c ∧ ¬ReachesOne (9*c-1)) ∨ (ReachesOne (9*c-1) ∧ ¬ReachesOne c) := by
  have no := Row314RelayTree.contact h
  have reaches (x : ℕ) : Orbit 1 x ↔ ReachesOne x := by
    refine ⟨fun a => (a.labels OneFamilyChainEndToEnd.reachesOne_shortcut_invariant).mp
      ⟨0,rfl⟩,fun a => (Row314FirstCut.label (invariant 1) a).mpr (self 1)⟩
  unfold Q at no
  rw [reaches,reaches] at no
  tauto

theorem by_unit (h : Adjacent U n 1 a) :
    (Orbit n a ∧ ¬Orbit n (9*a-1)) ∨ (Orbit n (9*a-1) ∧ ¬Orbit n a) := by
  have no := Row314RelayTree.contact h
  unfold Q at no
  tauto

theorem cost_bound (f : Genuine n) (a : Along U n 1 c)
    {p : Row314UnitSingle.Plan} (t : Row314UnitSingle.Bridge p n d) :
    U c≤U d ∧ (Active U d → d=c) := by
  have i := Row314RankCut.invariant U c
  obtain ⟨z,⟨pos,unit,lt⟩,e⟩ := t.labels i
  have fail : ¬Q (Side U c) d :=
    fun h => a.2 ((e.mp h).trans (Row314FirstCut.earlier f i z pos unit lt))
  have v := t.1.1
  exact ⟨le_of_not_gt (fun l => fail (Row314RankCut.below U c d v.1 v.2 l)),
    fun ad => Classical.byContradiction (fun ne => fail (Row314RankCut.outside ad ne))⟩

/-- Two actual boundary comparisons. They are characterized by their
orbit contact and by their cut. Their prices need not be maximal. -/
structure Boundary (U : ℕ → ℕ) (n b a c : ℕ) : Prop where
  source : Origin U b n
  maximum : Along U n 1 b
  priced : ∀ y, Along U n 1 y → U y≤U b
  left : Adjacent U n 1 a
  right : Adjacent U 1 n c
  first : ∀ d, Adjacent U n 1 d → d=a
  last : ∀ d, Adjacent U 1 n d → d=c

theorem boundary (s : Distinct U) (f : Genuine n) (q : Origin U b n) :
    ∃ a c, Boundary U n b a c := by
  have p : 0<n := by have := f.large;omega
  obtain ⟨a,l,one⟩ := single_edge s p (Nat.succ_pos _) (not_one f)
  obtain ⟨c,r,two⟩ := single_edge s (Nat.succ_pos _) p (fun h => not_one f h.rev)
  obtain ⟨e,m⟩ := max_edge s f q
  exact ⟨a,c,q,e,m,l,r,one,two⟩

theorem opposite (a : Along U n 1 d) (r : ReachesOne d ∨ ReachesOne (9*d-1)) :
    Adjacent U 1 n d := by
  apply Row314RelayTree.incident (Row314RelayTree.swap a)
  exact r.imp (fun t => (Row314FirstCut.label (invariant 1) t).mpr (self _))
    (fun t => (Row314FirstCut.label (invariant 1) t).mpr (self _))

theorem earlier (s : Distinct U) (w : Boundary U n b a c)
    (h : Along U n 1 d) (ne : d≠b) : U d<U b :=
  lt_of_le_of_ne (w.priced d h) (fun t => ne (s h.1 w.maximum.1 t))

theorem paid_side (w : Boundary U n b a c) (h : Along U n 1 d) (ne : d≠c) :
    ¬ReachesOne d ∧ ¬ReachesOne (9*d-1) :=
  ⟨fun t => ne (w.last _ (opposite h (.inl t))),fun t => ne (w.last _ (opposite h (.inr t)))⟩

theorem unit_side (w : Boundary U n b a c) (h : Along U n 1 d) (ne : d≠a) :
    ¬Orbit n d ∧ ¬Orbit n (9*d-1) :=
  ⟨fun t => ne (w.first _ (Row314RelayTree.incident h (.inl t))),
   fun t => ne (w.first _ (Row314RelayTree.incident h (.inr t)))⟩

theorem one_step (s : Distinct U) (f : Genuine n) (w : Boundary U n b a c) (eq : a=c) :
    a=b ∧ distance U n 1=1 := by
  subst c
  obtain ⟨z,u,g,t⟩ := w.left.2
  have no : ¬Orbit 1 z := fun h => not_one f (t.chain h.rev)
  have yes : Orbit 1 u := by
    by_contra absent
    exact Row314RelayTree.contact w.right (g.test (iff_of_false no absent))
  have p : 0<n := by have := f.large;omega
  have j := Row314RelayTree.drop s p (by decide) w.left.1 g t
  have free := (Row314RelayTree.zero U (g.positive w.left.1.1.1.1).2 (by decide)).mpr yes.rev
  refine ⟨?_,by omega⟩
  by_contra ne
  have e := g.labels (Row314RankCut.outside w.left.1.1 ne)
  have v := Row314RankCut.invariant U b
  exact w.maximum.2 ((t.labels v).trans (e.trans (yes.labels v).symm))

theorem split (s : Distinct U) (f : Genuine n) (w : Boundary U n b a c) :
    (a=c ∧ a=b ∧ distance U n 1=1) ∨
    (a≠c ∧ (U a<U b ∨ U c<U b) ∧ (¬ReachesOne a ∧ ¬ReachesOne (9*a-1)) ∧
      (¬Orbit n c ∧ ¬Orbit n (9*c-1))) := by
  by_cases eq : a=c
  · exact .inl ⟨eq,one_step s f w eq⟩
  have back := Row314RelayTree.swap w.right.1
  refine .inr ⟨eq,?_,paid_side w w.left.1 eq,unit_side w back (Ne.symm eq)⟩
  by_cases same : a=b
  · exact .inr (earlier s w back (fun t => eq (same.trans t.symm)))
  exact .inl (earlier s w w.left.1 same)

theorem route (s : Distinct U) (f : Genuine n) (w : Boundary U n b a c) :
    ∃ z u, Ends a z u ∧ Orbit n z ∧
      distance U n 1=distance U u 1+1 ∧
      ∀ j, Along U u 1 j ↔ Along U n 1 j ∧ j≠a := by
  obtain ⟨z,u,g,t⟩ := w.left.2
  exact ⟨z,u,g,t,Row314RelayTree.drop s (by have := f.large;omega) (by decide) w.left.1 g t,
    Row314RelayTree.rest s w.left.1 g t⟩

/-- The chosen boundary edge has its exact price. In addition a cut witness
allows the other active comparisons and the genuine earlier units. -/
def Test (U : ℕ → ℕ) (n d : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Inv P → Below U P d → Agree P n →
    (∀ j, Active U j → j≠d → Q P j) → Q P d

theorem necessary (s : Distinct U) (f : Genuine n) (h : Along U n 1 d) : ¬Test U n d :=
  fun pay => Row314RankCut.separated s h.1 (pay _ (Row314RankCut.invariant U d)
    (Row314RankCut.below U d) (Row314FirstCut.earlier f (Row314RankCut.invariant U d))
    (fun _ a ne => Row314RankCut.outside a ne))

theorem equivalent (s : Distinct U) (f : Genuine n) (h : Along U n 1 d)
    (i : Inv P) (paid : ∀ j, Along U n 1 j → j≠d → Q P j) :
    Q P d ↔ (P n ↔ P 1) :=
  Row314RelayTree.sole s i (by have := f.large;omega) (by decide) h paid

def Gate (U : ℕ → ℕ) (n : ℕ) (G : ℕ → Prop) : Prop :=
  ∃ j a c, Boundary U n j a c ∧ G j ∧ G a ∧ G c ∧
    (∀ y, Along U n 1 y → G y) ∧
    (a=c ∧ a=j ∧ distance U n 1=1 ∨
      a≠c ∧ (U a<U j ∨ U c<U j) ∧ (¬ReachesOne a ∧ ¬ReachesOne (9*a-1)) ∧
        (¬Orbit n c ∧ ¬Orbit n (9*c-1)))

theorem gate (s : Distinct U) (f : Genuine n) {G : ℕ → Prop}
    (guard : ∀ j, Active U j → G j) : Gate U n G := by
  obtain ⟨b,q,_⟩ := Row314FirstCut.source f s
  obtain ⟨a,c,w⟩ := boundary s f q
  exact ⟨b,a,c,w,guard _ w.maximum.1,guard _ w.left.1.1,guard _ w.right.1.1,
    fun _ h => guard _ h.1,split s f w⟩

/-- Choose the order and the actual contact after seeing the unit. -/
def Choice (n : ℕ) : Prop :=
  ∃ U, Distinct U ∧ ∃ j a c, Boundary U n j a c ∧ (Test U n a ∨ Test U n c)

theorem impossible (f : Genuine n) (t : Choice n) : False := by
  obtain ⟨U,s,j,a,c,w,yes⟩ := t
  exact yes.elim (necessary s f w.left.1) (necessary s f (Row314RelayTree.swap w.right.1))

def Remaining : Prop :=
  ∀ n b, Source b n → Agree ReachesOne n →
    ∀ d, Moved b n d → Gate old n Row314CommonSparse.Guarded →
      Gate Row314CommonSparse.cost n Row314CommonSparse.Needed → Choice n

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · intro done n b h q
    exact (Row314FirstCut.absent done (Row314FirstCut.genuine_of_prior h.paired q)).elim
  intro solve
  apply Row314RelayCrown.open_steps_iff.mpr
  intro n b h q d m _
  have f := Row314FirstCut.genuine_of_prior h.paired q
  exact (impossible f (solve n b h q d m
    (gate original_distinct f (fun _ a => Row314CommonSparse.guarded a))
    (gate Row314CommonSparse.distinct f (fun _ a => Row314CommonSparse.needed a)))).elim

#print axioms max_edge
#print axioms by_one
#print axioms by_unit
#print axioms cost_bound
#print axioms boundary
#print axioms one_step
#print axioms split
#print axioms route
#print axioms necessary
#print axioms equivalent
#print axioms gate
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayEnds

namespace CollatzConjecture.Row314RelaySwap
open Row314CriticalTransfer (Valid Inv Active Distinct)
open Row314MinimumRank (Paid paid_iff)
open Row314CommonRank (Below)
open Row314RankCut (Side)
open Row314RelayTree (Along)
open Row314OrbitRank (Origin)
open Row314FirstCut (Genuine)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 48000000
set_option maxRecDepth 75000

variable {U V : ℕ → ℕ} {b c d y n : ℕ} {P : ℕ → Prop}

def Cross (U : ℕ → ℕ) (b d : ℕ) : Prop := Valid d ∧ Along U d (9*d-1) b

def Swap (U V : ℕ → ℕ) (b d : ℕ) :=
  ∀ y, Active V y ↔ (Active U y ∧ y≠b) ∨ y=d

noncomputable def rank (U : ℕ → ℕ) (b d y : ℕ) : ℕ := by
  classical
  exact if Active U y ∧ y≠b then 3*U y else if y=d then 3*U d+1
    else 3*(U y+U d)+2

theorem kept (d : ℕ) (a : Active U y) (ne : y≠b) : rank U b d y=3*U y := by
  rw [rank,if_pos ⟨a,ne⟩]

theorem floor (U : ℕ → ℕ) (b d y : ℕ) : 3*U y ≤ rank U b d y := by
  unfold rank
  split
  · exact le_rfl
  split
  · rename_i h
    rw [h]
    omega
  omega

theorem prior (h : Cross U b d) : U b ≤ U d :=
  le_of_not_gt (fun t => h.2.2 (Row314RankCut.below U b d h.1.1 h.1.2 t))

theorem cost (h : Cross U b d) : rank U b d d=3*U d+1 := by
  have no : ¬(Active U d ∧ d≠b) := fun z => h.2.2 (Row314RankCut.outside z.1 z.2)
  rw [rank,if_neg no,if_pos rfl]

theorem available (h : Cross U b d) :
    Below (rank U b d) P d ↔ (∀ c, Active U c → c≠b → U c≤U d → Q P c) := by
  constructor
  · intro l c a ne t
    exact l _ a.1.1 a.1.2 (by rw [kept d a ne,cost h];omega)
  intro paid c p u lt
  rw [cost h] at lt
  by_cases k : Active U c ∧ c≠b
  · rw [kept d k.1 k.2] at lt
    exact paid c k.1 k.2 (by omega)
  rw [rank,if_neg k] at lt
  split at lt <;> omega

theorem agreement (s : Distinct U) (h : Cross U b d) (i : Inv P)
    (l : Below (rank U b d) P d) : Q P b ↔ Q P d := by
  have p := h.1.1
  apply Row314RelayTree.sole s i p (by omega) h.2
  intro c a ne
  exact (available h).mp l c a.1 ne (prior (show Cross U c d from ⟨h.1,a⟩))

/-- Only the proposed exchange occurs. No tail of unrelated active
comparisons is displaced. -/
theorem exact_swap (s : Distinct U) (h : Cross U b d) : Swap U (rank U b d) b d := by
  intro y
  constructor
  · intro a
    by_cases k : Active U y ∧ y≠b
    · exact .inl k
    by_cases e : y=d
    · exact .inr e
    obtain ⟨v,P,i,l,no⟩ := a
    have eq : rank U b d y=3*(U y+U d)+2 := by rw [rank,if_neg k,if_neg e]
    have less : rank U b d d < rank U b d y := by rw [cost h,eq];omega
    have low : Below (rank U b d) P d := fun c p u t => l c p u (t.trans less)
    have qb := (agreement s h i low).mpr (l d h.1.1 h.1.2 less)
    exfalso
    apply no
    have pos := v.1
    apply Row314RelayTree.labels (y:=9*y-1) s i pos (by omega)
    intro c g
    by_cases t : c=b
    · exact t.symm ▸ qb
    have bound := prior (show Cross U c y from ⟨v,g⟩)
    exact l _ g.1.1.1 g.1.1.2 (by rw [kept d g.1 t,eq];omega)
  rintro (⟨a,ne⟩|rfl)
  · have v := a.1
    obtain ⟨P,i,l,no⟩ := a.2
    refine ⟨v,P,i,?_,no⟩
    intro c p u t
    rw [kept d a ne] at t
    have bound := floor U b d c
    exact l _ p u (by omega)
  exact ⟨h.1,Side U b,Row314RankCut.invariant U b,(available h).mpr
    (fun _ a ne _ => Row314RankCut.outside a ne),h.2.2⟩

theorem distinct (s : Distinct U) (h : Cross U b d) : Distinct (rank U b d) := by
  intro y z a g eq
  rcases (exact_swap s h _).mp a with ⟨ay,u⟩|ey <;>
    rcases (exact_swap s h _).mp g with ⟨az,v⟩|ez
  · rw [kept d ay u,kept d az v] at eq
    exact s ay az (by omega)
  · rw [kept d ay u,ez,cost h] at eq
    omega
  · rw [kept d az v,ey,cost h] at eq
    omega
  exact ey.trans ez.symm

theorem iff_exchange (s : Distinct U) (a : Active U b) (v : Valid d) (ne : d≠b) :
    Cross U b d ↔ ∃ V, Distinct V ∧ Swap U V b d := by
  constructor
  · intro h
    exact ⟨_,distinct s h,exact_swap s h⟩
  rintro ⟨V,_,t⟩
  have p : Paid V b := (paid_iff a.1).mpr (by
    intro bad
    rcases (t b).mp bad with ⟨_,e⟩|e
    · exact e rfl
    exact ne e.symm)
  obtain ⟨c,k,paid,_,_,hit⟩ := Row314RankCut.replacement s a p
  rcases (t c).mp k with ⟨u,_⟩|e
  · exact ((paid_iff k.1).mp paid u).elim
  subst c
  exact ⟨v,a,hit⟩

def Best (U : ℕ → ℕ) (b d : ℕ) : Prop :=
  Cross U b d ∧ ∀ c, Cross U b c → d≤c

theorem best (s : Distinct U) (a : Active U b) : ∃! d, Best U b d := by
  classical
  have ex : ∃ d, Cross U b d := ⟨b,a.1,a,Row314RankCut.separated s a⟩
  have here := Nat.find_spec ex
  exact ⟨_,⟨here,fun c t => Nat.find_min' ex t⟩,fun d h =>
    le_antisymm (h.2 _ here) (Nat.find_min' ex h.1)⟩

/-- An arbitrary replacement order paying b must acquire a previously
paid address at least as large as the best one-caller exchange. -/
theorem optimal (s : Distinct U) (h : Best U b d) (p : Paid V b) :
    ∃ c, Active V c ∧ Paid U c ∧ d≤c ∧ V c≤V b := by
  obtain ⟨c,a,q,_,t,no⟩ := Row314RankCut.replacement s h.1.2.1 p
  exact ⟨c,a,q,h.2 _ ⟨a.1,h.1.2.1,no⟩,t⟩

theorem bridge (f : Genuine n) (h : Along U n 1 b)
    {p : Row314UnitSingle.Plan} (w : Row314UnitSingle.Bridge p n d) : Cross U b d := by
  have i := Row314RankCut.invariant U b
  obtain ⟨z,⟨pos,u,lt⟩,e⟩ := w.labels i
  exact ⟨w.1.1,h.1,fun q => h.2 ((e.mp q).trans (Row314FirstCut.earlier f i z pos u lt))⟩

theorem wide (h : Along U n 1 b) (pos : 0<n) (u : n%3≠0) :
    ∃ d, Cross U b d ∧ Row314WideRank.Offer d ∧ d%72≠10 ∧ d<22*n := by
  obtain ⟨d,o,l,no⟩ := Row314WideRank.request (Row314RankCut.invariant U b) pos u h.2
  obtain ⟨v,j⟩ := Row314WideRank.eligible o
  exact ⟨d,⟨v,h.1,no⟩,o,j,l⟩

theorem fresh (s : Distinct U) (h : Along U n 1 b) (pos : 0<n) (u : n%3≠0)
    (row : b%72=10) :
    ∃ d V, d<22*n ∧ Row314WideRank.Offer d ∧ Paid U d ∧ Distinct V ∧ Swap U V b d := by
  obtain ⟨d,t,o,off,l⟩ := wide h pos u
  have ne : d≠b := by omega
  have p : Paid U d := (paid_iff t.1).mpr (fun a => t.2.2 (Row314RankCut.outside a ne))
  exact ⟨d,_,l,o,p,distinct s t,exact_swap s t⟩

#print axioms available
#print axioms agreement
#print axioms exact_swap
#print axioms distinct
#print axioms iff_exchange
#print axioms best
#print axioms optimal
#print axioms bridge
#print axioms wide
#print axioms fresh
end CollatzConjecture.Row314RelaySwap
