import Collatz.Community.Ledger.RayPivotDeletion
import Mathlib.Data.Finset.Card

/-! Budget certificates for an arbitrary family of undirected multigraphs.
The type I of helper indices is shared. Vertices vary between graphs. -/
namespace CollatzConjecture.RaySharedCut
open RayPivotDeletion (Word walk)
variable {I V J : Type} {g : RayPivotDeletion.Graph I V} {S T : Finset I} {x y z : V} {i l : I}

/-- The equivalence relation contracted at a node. -/
def same (g : RayPivotDeletion.Graph I V) (S : Finset I) (x y : V) : Prop :=
  ∀ U : V → Prop, (∀ i ∈ S, U (g i false) ↔ U (g i true)) → (U x ↔ U y)

theorem stay : same g S x x := fun _ _ => Iff.rfl
theorem flipSide (p : same g S x y) : same g S y x := fun U c => (p U c).symm
theorem seq (p : same g S x y) (q : same g S y z) : same g S x z :=
  fun U c => (p U c).trans (q U c)
theorem edge (h : i ∈ S) (b : Bool) : same g S (g i b) (g i (!b)) := by
  intro U c
  cases b
  · exact c i h
  · exact (c i h).symm
theorem more (sub : S ⊆ T) (p : same g S x y) : same g T x y :=
  fun U c => p U (fun j m => c j (sub m))

def path (g : RayPivotDeletion.Graph I V) (S : Finset I) (x y : V) :=
  ∃ w : Word I, walk g y x w ∧ ∀ a ∈ w, a.1 ∈ S

theorem same_iff : same g S x y ↔ path g S x y := by
  constructor
  · intro h
    apply (h (fun z => path g S z y) ?_).mpr
    · exact ⟨[],rfl,by simp⟩
    intro j hj
    constructor
    · rintro ⟨w,r,m⟩
      refine ⟨(j,true)::w,⟨rfl,r⟩,?_⟩
      simpa only [List.forall_mem_cons] using And.intro hj m
    · rintro ⟨w,r,m⟩
      refine ⟨(j,false)::w,⟨rfl,r⟩,?_⟩
      simpa only [List.forall_mem_cons] using And.intro hj m
  · rintro ⟨w,r,m⟩
    induction w generalizing x with
    | nil => rw [show x=y from r];exact stay
    | cons a w ih =>
      rcases a with ⟨j,b⟩
      rw [RayPivotDeletion.walk] at r
      rw [r.1]
      exact seq (edge (m (j,b) (by simp)) b) (ih r.2 (fun d e=>m d (List.mem_cons_of_mem _ e)))

def direct (g : RayPivotDeletion.Graph I V) (S : Finset I) (x y : V) (i : I) :=
  ∃ b, same g S x (g i b) ∧ same g S (g i (!b)) y

def through (g : RayPivotDeletion.Graph I V) (S : Finset I) (x y : V) (i l : I) :=
  ∃ b c, same g S x (g i b) ∧ same g S (g i (!b)) (g l c) ∧ same g S (g l (!c)) y

variable [DecidableEq I]

theorem one_edge : same g (insert i S) x y ↔ same g S x y ∨ direct g S x y i := by
  constructor
  · intro h
    let U := fun z => same g S x z ∨ direct g S x z i
    have step : ∀ b : Bool, U (g i b) → U (g i (!b)) := by
      intro b r
      rcases r with p|⟨c,p,q⟩
      · exact .inr ⟨b,p,stay⟩
      by_cases e : c=b
      · subst c; exact .inr ⟨b,p,stay⟩
      have z : c=(!b) := by cases b <;> cases c <;> simp_all
      exact .inl (z ▸ p)
    have closed : ∀ a d, U a → same g S a d → U d := by
      rintro a d (p|⟨b,p,q⟩) m
      · exact .inl (seq p m)
      · exact .inr ⟨b,p,seq q m⟩
    apply (h U ?_).mp (Or.inl stay)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact ⟨step false,step true⟩
    · exact ⟨fun r=>closed _ _ r (edge m false),fun r=>closed _ _ r (edge m true)⟩
  · have sub : S ⊆ insert i S := Finset.subset_insert _ _
    rintro (p|⟨b,p,q⟩)
    · exact more sub p
    · exact seq (more sub p) (seq (edge (Finset.mem_insert_self _ _) b) (more sub q))

theorem two_edges :
    same g (insert i (insert l S)) x y ↔
    same g S x y ∨ direct g S x y i ∨ direct g S x y l ∨
    through g S x y i l ∨ through g S x y l i := by
  rw [one_edge]
  constructor
  · rintro (p|⟨b,p,q⟩)
    · rcases one_edge.mp p with r|r
      · exact .inl r
      · exact .inr (.inr (.inl r))
    rcases one_edge.mp p with a|⟨c,a,u⟩ <;> rcases one_edge.mp q with d|⟨e,v,d⟩
    · exact .inr (.inl ⟨b,a,d⟩)
    · exact .inr (.inr (.inr (.inl ⟨b,e,a,v,d⟩)))
    · exact .inr (.inr (.inr (.inr ⟨c,b,a,u,d⟩)))
    · by_cases h : c=e
      · subst e; exact .inr (.inr (.inl ⟨c,a,d⟩))
      have h' : c=(!e) := by cases c <;> cases e <;> simp_all
      rw [h'] at a
      exact .inl (seq a d)
  · rintro (p|⟨b,a,d⟩|p|⟨b,c,a,u,d⟩|⟨c,b,a,u,d⟩)
    · exact .inl (one_edge.mpr (.inl p))
    · exact .inr ⟨b,one_edge.mpr (.inl a),one_edge.mpr (.inl d)⟩
    · exact .inl (one_edge.mpr (.inr p))
    · exact .inr ⟨b,one_edge.mpr (.inl a),one_edge.mpr (.inr ⟨c,u,d⟩)⟩
    · exact .inr ⟨b,one_edge.mpr (.inr ⟨c,a,u⟩),one_edge.mpr (.inl d)⟩

#print axioms same_iff
#print axioms one_edge
#print axioms two_edges

structure Family (J I : Type) where
  V : J → Type
  edges : (j : J) → RayPivotDeletion.Graph I (V j)
  src : (j : J) → V j
  dst : (j : J) → V j

namespace Family
variable (F : Family J I) {A R : Finset I} {k : ℕ}

def live (S : Finset I) := ∀ j, same (F.edges j) S (F.src j) (F.dst j)
def feasible (S A : Finset I) (k : ℕ) :=
  ∃ R : Finset I, R ⊆ A ∧ R.card ≤ k ∧ F.live (S ∪ R)

def directAt (S : Finset I) (j : J) (i : I) :=
  direct (F.edges j) S (F.src j) (F.dst j) i

def bridge (S : Finset I) (i : I) :=
  ∀ j, same (F.edges j) S (F.src j) (F.dst j) ∨ F.directAt S j i

def pairAt (S : Finset I) (j : J) (i l : I) :=
  through (F.edges j) S (F.src j) (F.dst j) i l ∨
  through (F.edges j) S (F.src j) (F.dst j) l i

def pairOK (S : Finset I) (i l : I) :=
  ∀ j, same (F.edges j) S (F.src j) (F.dst j) ∨
    F.directAt S j i ∨ F.directAt S j l ∨ F.pairAt S j i l

theorem single : F.live (insert i S) ↔ F.bridge S i :=
  forall_congr' fun _ => one_edge
theorem double : F.live (insert i (insert l S)) ↔ F.pairOK S i l :=
  forall_congr' fun _ => two_edges

omit [DecidableEq I] in
theorem grow (sub : S ⊆ T) (p : F.live S) : F.live T :=
  fun j => more sub (p j)

theorem noneLeft : F.feasible S A 0 ↔ F.live S := by
  constructor
  · rintro ⟨R,_,h,r⟩
    have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simpa [e] using r
  · intro h; exact ⟨∅,by simp,by simp,by simpa⟩

theorem takeOne (m : i ∈ R) (sub : R ⊆ A) (size : R.card ≤ k+1)
    (p : F.live (S ∪ R)) : F.feasible (insert i S) A k := by
  refine ⟨R.erase i,Finset.Subset.trans (Finset.erase_subset _ _) sub,?_,?_⟩
  · have := Finset.card_erase_add_one m;omega
  apply F.grow _ p
  intro a ha
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase] at *
  tauto

theorem next_iff :
    F.feasible S A (k+1) ↔ F.live S ∨ ∃ i ∈ A, F.feasible (insert i S) A k := by
  constructor
  · rintro ⟨R,sub,size,p⟩
    rcases R.eq_empty_or_nonempty with h|⟨i,m⟩
    · exact .inl (by simpa [h] using p)
    · exact .inr ⟨i,sub m,F.takeOne m sub size p⟩
  · rintro (p|⟨i,m,R,sub,size,p⟩)
    · exact ⟨∅,by simp,by simp,by simpa⟩
    refine ⟨insert i R,Finset.insert_subset m sub,?_,?_⟩
    · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right size 1)
    simpa [Finset.insert_union,Finset.union_insert] using p

theorem last : F.feasible S A 1 ↔ F.live S ∨ ∃ i ∈ A, F.bridge S i := by
  rw [F.next_iff]
  simp only [F.noneLeft,F.single]

theorem reversed : F.live (insert l (insert i S)) ↔ F.pairOK S i l := by
  rw [Finset.insert_comm,F.double]

theorem lastTwo : F.feasible S A 2 ↔ F.live S ∨
    ∃ i ∈ A, F.bridge S i ∨ ∃ l ∈ A, F.pairOK S i l := by
  rw [F.next_iff]
  simp only [F.next_iff,F.noneLeft,F.reversed,F.single]

def rigid (S A : Finset I) (j : J) :=
  ¬same (F.edges j) S (F.src j) (F.dst j) ∧ ∀ i ∈ A, ¬F.directAt S j i

omit [DecidableEq I] in
theorem middle {j : J} (h : F.rigid S A j) (hi : i ∈ A) (hl : l ∈ A)
    (p : F.pairOK S i l) : F.pairAt S j i l :=
  (((p j).resolve_left h.1).resolve_left (h.2 i hi)).resolve_left (h.2 l hl)

/-- The same second index must work across all rigid graphs.
The practical per-graph middle test follows even if different mates
are allowed during the early pruning phase. -/
def screen (S A : Finset I) (k : ℕ) (i : I) :=
  k = 1 → ∀ j, F.rigid S A j → ∃ l ∈ A, F.pairAt S j i l

theorem passes (hi : i ∈ A) (ok : F.feasible (insert i S) A k) :
    F.screen S A k i := by
  intro hk j r
  subst k
  rw [F.next_iff] at ok
  rcases ok with ok|⟨l,m,ok⟩
  · exact False.elim (((F.single.mp ok j).resolve_left r.1) |> r.2 i hi)
  · exact ⟨l,m,F.middle r hi m (F.reversed.mp (F.noneLeft.mp ok))⟩

/-- An ordered cut is allowed to contain extra indices. -/
structure Slice (S A : Finset I) (order : List I) where
  j : J
  side : F.V j → Prop
  separates : ¬(side (F.src j) ↔ side (F.dst j))
  closed : ∀ i ∈ S, side (F.edges j i false) ↔ side (F.edges j i true)
  covers : ∀ i ∈ A, ¬(side (F.edges j i false) ↔ side (F.edges j i true)) → i ∈ order

variable {order : List I}

omit [DecidableEq I] in
theorem earliest (hit : ∃ i ∈ order, i ∈ R) :
    ∃ pre i post, order = pre ++ i::post ∧ i ∈ R ∧ ∀ a ∈ pre, a ∉ R := by
  induction order with
  | nil => simp at hit
  | cons i t ih =>
    by_cases h : i ∈ R
    · exact ⟨[],i,t,rfl,h,by simp⟩
    obtain ⟨l,hl,m⟩ := hit
    have lt := (List.mem_cons.mp hl).resolve_left (fun e => h (e ▸ m))
    obtain ⟨p,a,q,r,u,v⟩ := ih ⟨l,lt,m⟩
    refine ⟨i::p,a,q,by rw [r];rfl,u,?_⟩
    simpa only [List.forall_mem_cons] using And.intro h v

theorem cut_hit (c : F.Slice S A order) (sub : R ⊆ A) (ok : F.live (S ∪ R)) :
    ∃ i ∈ order, i ∈ R := by
  by_contra bad
  apply c.separates
  apply ok c.j c.side
  intro a m
  rcases Finset.mem_union.mp m with h|h
  · exact c.closed a h
  by_contra cross
  exact bad ⟨a,c.covers a (sub h) cross,h⟩

/-- After branching remove the chosen index and all earlier siblings.
Other allowed indices need not be in the cut. -/
def rest (A : Finset I) (pre : List I) (i : I) := A \ insert i pre.toFinset

theorem cut_step (c : F.Slice S A order) (ok : F.feasible S A (k+1)) :
    ∃ pre i post, order = pre ++ i::post ∧ i ∈ A ∧ F.screen S A k i ∧
      F.feasible (insert i S) (rest A pre i) k := by
  obtain ⟨R,sub,size,conn⟩ := ok
  obtain ⟨pre,i,post,e,m,avoid⟩ := earliest (F.cut_hit c sub conn)
  refine ⟨pre,i,post,e,sub m,F.passes (sub m) (F.takeOne m sub size conn),?_⟩
  refine ⟨R.erase i,?_,?_,?_⟩
  · intro a ha
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
    refine Finset.mem_sdiff.mpr ⟨sub mem,?_⟩
    intro q
    have w := (Finset.mem_insert.mp q).resolve_left ne
    exact avoid a (List.mem_toFinset.mp w) mem
  · have := Finset.card_erase_add_one m;omega
  apply F.grow _ conn
  intro a ha
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase] at *
  tauto

end Family

omit [DecidableEq I] in
/-- A port untouched by the chosen indices is a singleton component.
Thus a two-edge middle test there needs literal vertex equality. -/
theorem untouched (p : same g S x y) (free : ∀ a ∈ S, ∀ b, g a b ≠ x) : y=x := by
  apply (p (fun v => v=x) ?_).mp rfl
  intro a m
  exact iff_of_false (free a m false) (free a m true)

namespace Family
variable (F : Family J I) {A R : Finset I} {k : ℕ} {order : List I}

/-- Negative proof tree. Each split may use any separating side closed
under the currently chosen indices, in any order covering its boundary. -/
inductive Reject (F : Family J I) : Finset I → Finset I → ℕ → Prop
  | zero {S A : Finset I} (openPair : ¬F.live S) : Reject F S A 0
  | one {S A : Finset I} (openPair : ¬F.live S)
      (noIndex : ∀ i ∈ A, ¬F.bridge S i) : Reject F S A 1
  | two {S A : Finset I} (openPair : ¬F.live S)
      (noIndex : ∀ i ∈ A, ¬F.bridge S i)
      (noPair : ∀ i ∈ A, ∀ l ∈ A, ¬F.pairOK S i l) : Reject F S A 2
  | split {S A : Finset I} {order : List I} {k : ℕ} (c : F.Slice S A order)
      (children : ∀ pre i post, order = pre ++ i::post → i ∈ A →
        F.screen S A k i → Reject F (insert i S) (rest A pre i) k) :
      Reject F S A (k+1)

theorem sound (r : F.Reject S A k) : ¬F.feasible S A k := by
  induction r with
  | zero h => exact fun p => h (F.noneLeft.mp p)
  | one h no =>
    intro p
    obtain ⟨i,m,w⟩ := (F.last.mp p).resolve_left h
    exact no i m w
  | two h no pairs =>
    intro p
    obtain ⟨i,m,w⟩ := (F.lastTwo.mp p).resolve_left h
    obtain ⟨l,u,q⟩ := w.resolve_left (no i m)
    exact pairs i m l u q
  | split c _ ih =>
    intro p
    obtain ⟨pre,i,post,e,m,test,ok⟩ := F.cut_step c p
    exact ih pre i post e m test ok

omit [DecidableEq I] in
/-- Every unjoined graph supplies an eligible cut. The canonical cut
uses the current source component and only its available boundary. -/
theorem boundary (h : ¬F.live S) (A : Finset I) :
    ∃ order, Nonempty (F.Slice S A order) := by
  classical
  unfold live at h
  obtain ⟨j,p⟩ := not_forall.mp h
  let U := same (F.edges j) S (F.src j)
  let crosses := fun i => ¬(U (F.edges j i false) ↔ U (F.edges j i true))
  refine ⟨(A.filter crosses).toList,⟨⟨j,U,fun t => p (t.mp stay),?_,?_⟩⟩⟩
  · intro i m
    exact ⟨fun q=>seq q (edge m false),fun q=>seq q (edge m true)⟩
  · intro i m r
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨m,r⟩)

theorem complete (h : ¬F.feasible S A k) : F.Reject S A k := by
  induction k generalizing S A with
  | zero => exact .zero (fun p => h (F.noneLeft.mpr p))
  | succ k ih =>
    rw [F.next_iff] at h
    obtain ⟨order,⟨c⟩⟩ := F.boundary (fun p => h (.inl p)) A
    refine .split c ?_
    intro pre i post _ m _
    apply ih
    rintro ⟨R,sub,len,works⟩
    exact h (.inr ⟨i,m,R,fun a mem=>(Finset.mem_sdiff.mp (sub mem)).1,len,works⟩)

theorem rejection : F.Reject S A k ↔ ¬F.feasible S A k :=
  ⟨F.sound,F.complete⟩

/-- The root statement concerns words of unbounded length. Budget is
the cardinality of the common set of indices, not the sum of path lengths. -/
theorem no_subpool (r : F.Reject ∅ A k) (P : Finset I) (avail : P ⊆ A)
    (size : P.card ≤ k) :
    ∃ j, ¬path (F.edges j) P (F.src j) (F.dst j) := by
  apply not_forall.mp
  intro all
  apply F.sound r
  refine ⟨P,avail,size,?_⟩
  rw [Finset.empty_union]
  exact fun j => same_iff.mpr (all j)

#print axioms last
#print axioms lastTwo
#print axioms middle
#print axioms passes
#print axioms cut_step
#print axioms sound
#print axioms complete
#print axioms no_subpool

end Family

open RaySynchronousPivot
variable {A : Type} (E : RayPivotDeletion.Graph I A) (L : A → Port) (s t : A)
  (D U : J → ℤ) (H : J → ℕ)

def streams : Family J I where
  V := fun _ => Port
  edges := fun j => RayPivotDeletion.project E (RayPivotDeletion.atDepth L (D j) (U j) (H j))
  src := fun j => RayPivotDeletion.atDepth L (D j) (U j) (H j) s
  dst := fun j => RayPivotDeletion.atDepth L (D j) (U j) (H j) t

def pays (P : Finset I) :=
  ∀ j, ∃ w : Word I, RayPivotDeletion.along E L s t (D j) (U j) w ∧ ∀ a ∈ w, a.1 ∈ P

variable {Z R : J → ℤ} {period : J → ℕ}
  (odd : ∀ j, D j % 2 = 1)
  (addr : ∀ j, U j = D j * R j + 2^(H j) * Z j)
  (cycles : ∀ j a, returns (D j) (period j)
    (RayPivotDeletion.atDepth L (D j) (U j) (H j) a))

omit [DecidableEq I] in
include odd addr cycles in
theorem shared_horizon (P : Finset I) :
    (streams E L s t D U H).live P ↔ pays E L s t D U P := by
  apply forall_congr'
  intro j
  rw [same_iff]
  apply exists_congr
  intro w
  exact and_congr (RayPivotDeletion.horizon E L s t (D j) (U j)
    (odd j) (addr j) (cycles j)).symm Iff.rfl

include odd addr cycles in
theorem shared_rejection (B : Finset I) (k : ℕ) :
    (streams E L s t D U H).Reject ∅ B k ↔
      ∀ P : Finset I, P ⊆ B → P.card ≤ k → ¬pays E L s t D U P := by
  rw [Family.rejection]
  simp only [Family.feasible,Finset.empty_union,not_exists,not_and,
    shared_horizon E L s t D U H odd addr cycles]

#print axioms shared_horizon
#print axioms shared_rejection
end CollatzConjecture.RaySharedCut
