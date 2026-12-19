import Collatz.Community.Ledger.K24Delta
import Mathlib

/-! Two extra undirected edges, with loops allowed. Base connectivity means
the equivalence closure of the base relation (one generator per edge suffices).
Quot.mk takes a vertex to its actual base component, including isolated vertices. -/
namespace CollatzConjecture.K24Join
open Relation
set_option Elab.async false
set_option maxHeartbeats 1000000
variable {V A : Type*}

def hit (f : A × A) (C E : A) : Prop :=
  (f.1=C ∧ f.2=E) ∨ (f.1=E ∧ f.2=C)

def tag (p : V → A) (f : V × V) : A × A := (p f.1,p f.2)

def extra (r : V → V → Prop) (f g : V × V) (v w : V) :=
  r v w ∨ (v=f.1 ∧ w=f.2) ∨ (v=g.1 ∧ w=g.2)

def via (C E : A) (f g : A × A) := ∃ X, hit f C X ∧ hit g E X

def good (C E : A) (f g : A × A) :=
  hit f C E ∨ hit g C E ∨ via C E f g ∨ via C E g f

theorem swap (C E : A) (f g : A × A) : good C E f g ↔ good C E g f := by
  unfold good
  tauto

/-- Identify the two endpoints of a single edge. -/
noncomputable def merge (f : A × A) (x : A) : A := by
  classical
  exact if x=f.1 then f.2 else x

theorem merge_eq (f : A × A) (x y : A) :
    merge f x = merge f y ↔ x=y ∨ hit f x y := by
  classical
  unfold merge hit
  split_ifs <;> grind

noncomputable def collapse (f g : A × A) (x : A) :=
  merge (tag (merge f) g) (merge f x)

theorem collapse_left (f g : A × A) : collapse f g f.1=collapse f g f.2 := by
  unfold collapse
  rw [(merge_eq f f.1 f.2).mpr (.inr (.inl ⟨rfl,rfl⟩))]

theorem collapse_right (f g : A × A) : collapse f g g.1=collapse f g g.2 :=
  (merge_eq _ _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))

theorem through {C E : A} {f g : A × A} (h : hit (tag (merge f) g) (merge f C) (merge f E)) :
    C=E ∨ good C E f g := by
  have aux (x y : A) (e : hit g x y) (a : merge f x=merge f C) (b : merge f y=merge f E) :
      C=E ∨ good C E f g := by
    rcases (merge_eq _ _ _).mp a with rfl|ha <;> rcases (merge_eq _ _ _).mp b with rfl|hb
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (.inr ⟨y,e,by unfold hit at *; grind⟩)))
    · exact .inr (.inr (.inr (.inl ⟨x,by unfold hit at *; grind,by unfold hit at *; grind⟩)))
    · unfold good
      unfold hit at *
      grind
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact aux _ _ (.inl ⟨rfl,rfl⟩) a b
  · exact aux _ _ (.inr ⟨rfl,rfl⟩) b a

theorem necessary {r : V → V → Prop} {p : V → A}
    (base : ∀ v w, r v w → p v=p w) {c e : V} {f g : V × V}
    (path : EqvGen (extra r f g) c e) :
    p c=p e ∨ good (p c) (p e) (tag p f) (tag p g) := by
  let F:=tag p f
  let G:=tag p g
  have eq : collapse F G (p c)=collapse F G (p e) := by
    induction path with
    | rel v w h =>
      rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [base v w h]
      · exact collapse_left F G
      · exact collapse_right F G
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  rcases (merge_eq _ _ _).mp eq with h|h
  · rcases (merge_eq _ _ _).mp h with h|h
    · exact .inl h
    · exact .inr (.inl h)
  · exact through h

variable {B : Type*}

theorem equal_of_hit {m : A → B} {f : A × A} {C E : A}
    (a : m f.1=m f.2) (h : hit f C E) : m C=m E := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  · exact a.symm

theorem equal_of_good {m : A → B} {f g : A × A} {C E : A}
    (a : m f.1=m f.2) (b : m g.1=m g.2) (h : good C E f g) : m C=m E := by
  rcases h with h|h|⟨X,u,v⟩|⟨X,u,v⟩
  · exact equal_of_hit a h
  · exact equal_of_hit b h
  · exact (equal_of_hit a u).trans (equal_of_hit b v).symm
  · exact (equal_of_hit b u).trans (equal_of_hit a v).symm

/-- Exact component classification, with the noncritical case included. -/
theorem classify (r : V → V → Prop) (c e : V) (f g : V × V) :
    EqvGen (extra r f g) c e ↔
      EqvGen r c e ∨ good (Quot.mk r c) (Quot.mk r e)
        (tag (Quot.mk r) f) (tag (Quot.mk r) g) := by
  rw [← Quot.eq (r:=r)]
  constructor
  · exact necessary (fun _ _ h => Quot.sound h)
  · let m : Quot r → Quot (extra r f g) :=
      Quot.lift (Quot.mk (extra r f g)) (fun _ _ h => Quot.sound (.inl h))
    intro ok
    apply Quot.eq.mp
    change m (Quot.mk r c)=m (Quot.mk r e)
    rcases ok with h|h
    · rw [h]
    · apply equal_of_good _ _ h
      · exact Quot.sound (.inr (.inl ⟨rfl,rfl⟩))
      · exact Quot.sound (.inr (.inr ⟨rfl,rfl⟩))

theorem critical {r : V → V → Prop} {c e : V} (fail : ¬EqvGen r c e) (f g : V × V) :
    EqvGen (extra r f g) c e ↔ good (Quot.mk r c) (Quot.mk r e)
      (tag (Quot.mk r) f) (tag (Quot.mk r) g) := by
  rw [classify, or_iff_right fail]

def proper (C E : A) (f g : A × A) :=
  ∃ X, X≠C ∧ X≠E ∧ hit f C X ∧ hit g E X

theorem split_via {C E : A} {f g : A × A} (v : via C E f g) :
    hit f C E ∨ hit g C E ∨ proper C E f g := by
  obtain ⟨X,a,b⟩:=v
  by_cases h : X=C
  · subst X
    exact .inr (.inl (by unfold hit at *; grind))
  by_cases k : X=E
  · subst X
    exact .inl a
  exact .inr (.inr ⟨X,h,k,a,b⟩)

theorem disjoint {C E : A} {f g : A × A} (v : proper C E f g) :
    ¬hit f C E ∧ ¬hit g C E := by
  obtain ⟨X,a,b,u,w⟩:=v
  unfold hit at *
  grind

theorem direct_or_proper (C E : A) (f g : A × A) :
    good C E f g ↔ (hit f C E ∨ hit g C E) ∨ (proper C E f g ∨ proper C E g f) := by
  constructor
  · rintro (h|h|v|v)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · have := split_via v
      tauto
    · have := split_via v
      tauto
  · rintro ((h|h)|⟨X,_,_,u,v⟩|⟨X,_,_,u,v⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨X,u,v⟩))
    · exact .inr (.inr (.inr ⟨X,u,v⟩))

theorem any_partner {C E : A} {f : A × A} (a : hit f C E) (g : A × A) :
    good C E f g := .inl a

theorem lower_partner {C E X : A} {f : A × A} (ne : C≠E) (a : hit f C X) (u : X≠E)
    (g : A × A) : good C E f g ↔ hit g C E ∨ hit g E X := by
  constructor
  · rintro (h|h|⟨Y,y,z⟩|⟨Y,y,z⟩)
    · unfold hit at *; grind
    · exact .inl h
    · unfold hit at *; grind
    · unfold hit at *; grind
  · rintro (h|h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨X,a,h⟩))

theorem upper_partner {C E X : A} {f : A × A} (ne : C≠E) (a : hit f E X) (u : X≠C)
    (g : A × A) : good C E f g ↔ hit g C E ∨ hit g C X := by
  constructor
  · rintro (h|h|⟨Y,y,z⟩|⟨Y,y,z⟩)
    · unfold hit at *; grind
    · exact .inl h
    · unfold hit at *; grind
    · unfold hit at *; grind
  · rintro (h|h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr ⟨X,h,a⟩))

def touches (f : A × A) (C : A) := f.1=C ∨ f.2=C

theorem absent_partner {C E : A} {f : A × A}
    (a : ¬touches f C) (b : ¬touches f E) (g : A × A) :
    good C E f g ↔ hit g C E := by
  refine ⟨?_,fun h => .inr (.inl h)⟩
  unfold touches at *
  rintro (h|h|⟨Y,y,z⟩|⟨Y,y,z⟩) <;> unfold hit at * <;> grind

/-- The anchor's table over the whole critical set. -/
theorem all_tests {I : Type*} (R : I → V → V → Prop) (c e : I → V)
    (f g : I → V × V) :
    (∀ i, EqvGen (extra (R i) (f i) (g i)) (c i) (e i)) ↔
    ∀ i, ¬EqvGen (R i) (c i) (e i) →
      good (Quot.mk (R i) (c i)) (Quot.mk (R i) (e i))
        (tag (Quot.mk (R i)) (f i)) (tag (Quot.mk (R i)) (g i)) := by
  constructor
  · exact fun p i h => (critical h _ _).mp (p i)
  · intro p i
    rw [classify]
    exact or_iff_not_imp_left.mpr (p i)

/-- An executable test with four endpoint comparisons, including loops. -/
def accepts [DecidableEq A] (C E : A) (f g : A × A) : Bool :=
  let link := fun x y => (g.1==x && g.2==y) || (g.1==y && g.2==x)
  link C E ||
    (if f.1=C then f.2==E || link E f.2
     else if f.2=C then f.1==E || link E f.1
     else if f.1=E then link C f.2
     else if f.2=E then link C f.1
     else false)

theorem accepts_iff [DecidableEq A] {C E : A} (ne : C≠E) (f g : A × A) :
    accepts C E f g=true ↔ good C E f g := by
  unfold accepts
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  by_cases hh : hit f C E
  · rw [iff_true_intro (any_partner hh g)]
    unfold hit at hh
    split_ifs <;> grind
  unfold hit at hh
  split_ifs
  all_goals
    first
    | (rw [lower_partner ne (show hit f C f.2 by unfold hit; grind) (by grind)]; unfold hit; grind)
    | (rw [lower_partner ne (show hit f C f.1 by unfold hit; grind) (by grind)]; unfold hit; grind)
    | (rw [upper_partner ne (show hit f E f.2 by unfold hit; grind) (by grind)]; unfold hit; grind)
    | (rw [upper_partner ne (show hit f E f.1 by unfold hit; grind) (by grind)]; unfold hit; grind)
    | (rw [absent_partner (by unfold touches; grind) (by unfold touches; grind)]; unfold hit; grind)

open NativeUpperPathAPI (Form Match side check)
open K24Delta (intercept coeff)

abbrev Key := ℕ × ℕ
def key (r h : ℕ) (f : Form) : Key := (intercept r h f, coeff r h f)
def valid (h : ℕ) (f : Form) := 2^(f.e+h)*(f.s*2^h/2^(f.e+h))=f.s*2^h

theorem match_key {r h : ℕ} {f g : Form} :
    Match r h f g ↔ valid h f ∧ valid h g ∧ key r h f=key r h g := by
  simp only [key,Prod.mk.injEq]
  rfl

def ports (r h : ℕ) (f : Form) := (key r h (side false f),key r h (side true f))
def graph (P : Array Form) (r h : ℕ) (x y : Key) :=
  ∃ i : Fin P.size, (x,y)=ports r h P[i.val]
def aligned (P : Array Form) (h : ℕ) :=
  ∀ i : Fin P.size, ∀ b, valid h (side b P[i])

theorem check_path {P : Array Form} {r h : ℕ} {f g : Form} {w : List ℕ}
    (ok : check P r h g f w=true) : EqvGen (graph P r h) (key r h f) (key r h g) := by
  induction w generalizing f with
  | nil =>
    have a := (match_key.mp (show Match r h f g from of_decide_eq_true ok)).2.2
    rw [a]
    exact EqvGen.refl _
  | cons i w ih =>
    by_cases hi : i/2<P.size
    · simp only [check,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [(match_key.mp ok.1).2.2]
      apply EqvGen.trans _ _ _ _ (ih ok.2)
      have e : EqvGen (graph P r h) (key r h (side false P[i/2])) (key r h (side true P[i/2])) :=
        EqvGen.rel _ _ ⟨⟨i/2,hi⟩,rfl⟩
      cases (i%2==1)
      · exact e
      · exact EqvGen.symm _ _ e
    · simp [check,hi] at ok

def Can (P : Array Form) (r h : ℕ) (g : Form) (x : Key) :=
  ∀ f, valid h f → key r h f=x → ∃ w, check P r h g f w=true

theorem cross {P : Array Form} {r h : ℕ} {g : Form}
    (ok : aligned P h) (i : Fin P.size) (b : Bool)
    (rest : Can P r h g (key r h (side (!b) P[i]))) :
    Can P r h g (key r h (side b P[i])) := by
  intro f hf hkey
  obtain ⟨w,hw⟩ := rest _ (ok i (!b)) rfl
  have hm := match_key.mpr ⟨hf,ok i b,hkey⟩
  refine ⟨(2*i.val+b.toNat)::w, ?_⟩
  have d : (2*i.val+b.toNat)/2=i.val := by cases b <;> simp; omega
  have t : ((2*i.val+b.toNat)%2==1)=b := by cases b <;> simp
  simp only [check,d,t,dite_eq_left i.isLt,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hm,hw⟩

theorem can_iff {P : Array Form} {r h : ℕ} (g : Form) (ok : aligned P h)
    {x y : Key} (p : EqvGen (graph P r h) x y) : Can P r h g x ↔ Can P r h g y := by
  induction p with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | rel a b edge =>
    obtain ⟨i,hi⟩:=edge
    simp only [ports,Prod.mk.injEq] at hi
    rw [hi.1,hi.2]
    exact ⟨cross ok i true,cross ok i false⟩

theorem path_check {P : Array Form} {r h : ℕ} {f g : Form}
    (ok : aligned P h) (hf : valid h f) (hg : valid h g) :
    (∃ w, check P r h g f w=true) ↔ EqvGen (graph P r h) (key r h f) (key r h g) := by
  constructor
  · exact fun ⟨_,a⟩ => check_path a
  · intro path
    have fin : Can P r h g (key r h g) := by
      intro z hz eq
      exact ⟨[],decide_eq_true (match_key.mpr ⟨hz,hg,eq⟩)⟩
    exact ((can_iff g ok path).mpr fin) f hf rfl

theorem push (P : Array Form) (f : Form) (r h : ℕ) (x y : Key) :
    graph (P.push f) r h x y ↔ graph P r h x y ∨ (x,y)=ports r h f := by
  constructor
  · rintro ⟨⟨i,hi⟩,edge⟩
    simp only [Array.size_push] at hi
    by_cases q:i<P.size
    · left
      refine ⟨⟨i,q⟩,?_⟩
      simpa only [Fin.val_mk,Array.getElem_push_lt q] using edge
    · right
      have e:i=P.size:=by omega
      subst i
      simpa only [Fin.val_mk,Array.getElem_push_eq] using edge
  · rintro (⟨⟨i,hi⟩,edge⟩|edge)
    · refine ⟨⟨i,by simp;omega⟩,?_⟩
      simpa only [Fin.val_mk,Array.getElem_push_lt hi] using edge
    · refine ⟨⟨P.size,by simp⟩,?_⟩
      simpa only [Fin.val_mk,Array.getElem_push_eq] using edge

theorem push_two (P : Array Form) (f g : Form) (r h : ℕ) :
    graph ((P.push f).push g) r h=extra (graph P r h) (ports r h f) (ports r h g) := by
  funext x y
  apply propext
  rw [push,push]
  simp only [extra,ports,Prod.mk.injEq,or_assoc]

theorem partner_check {P : Array Form} {r h : ℕ} {c e f g : Form}
    (ok : aligned ((P.push f).push g) h) (hc : valid h c) (he : valid h e)
    (fail : ¬EqvGen (graph P r h) (key r h c) (key r h e)) :
    (∃ w, check ((P.push f).push g) r h e c w=true) ↔
      let q := Quot.mk (graph P r h)
      good (q (key r h c)) (q (key r h e))
        (tag q (ports r h f)) (tag q (ports r h g)) := by
  rw [path_check ok hc he,push_two,critical fail]

/-- Any coarser label assignment gives a necessary test. -/
theorem screen {P : Array Form} {r h : ℕ} {c e f g : Form} {w : List ℕ}
    (ok : check ((P.push f).push g) r h e c w=true)
    (p : Key → A) (base : ∀ i : Fin P.size,
      p (ports r h P[i]).1=p (ports r h P[i]).2)
    (ne : p (key r h c) ≠ p (key r h e)) :
    good (p (key r h c)) (p (key r h e)) (tag p (ports r h f)) (tag p (ports r h g)) := by
  have a:=check_path ok
  rw [push_two] at a
  refine (necessary (p:=p) ?_ a).resolve_left ne
  rintro x y ⟨i,hi⟩
  simp only [ports,Prod.mk.injEq] at hi
  rw [hi.1,hi.2]
  exact base i

theorem map_hit (m : A → B) {f : A × A} {C E : A} (a : hit f C E) :
    hit (tag m f) (m C) (m E) := by
  rcases a with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg m a,congrArg m b⟩
  · exact .inr ⟨congrArg m a,congrArg m b⟩

/-- A reusable rejection test where different components can share an ID. -/
theorem reject [DecidableEq A] {P : Array Form} {r h : ℕ} {c e f g : Form}
    (p : Key → A) (base : ∀ i : Fin P.size,
      p (ports r h P[i]).1=p (ports r h P[i]).2)
    (ne : p (key r h c) ≠ p (key r h e))
    (no : accepts (p (key r h c)) (p (key r h e)) (tag p (ports r h f)) (tag p (ports r h g))=false)
    (w : List ℕ) : check ((P.push f).push g) r h e c w=false := by
  by_contra! hn
  have hw : check ((P.push f).push g) r h e c w=true := by simpa using hn
  have t := (accepts_iff ne _ _).mpr (screen hw p base ne)
  rw [no] at t
  contradiction

/-- Exact component IDs give a decision procedure, provided the forms align. -/
theorem numbered [DecidableEq A] {P : Array Form} {r h : ℕ} {c e f g : Form}
    (ok : aligned ((P.push f).push g) h) (hc : valid h c) (he : valid h e)
    (p : Key → A) (ids : ∀ x y, p x=p y ↔ EqvGen (graph P r h) x y)
    (ne : p (key r h c) ≠ p (key r h e)) :
    (∃ w, check ((P.push f).push g) r h e c w=true) ↔
      accepts (p (key r h c)) (p (key r h e)) (tag p (ports r h f)) (tag p (ports r h g))=true := by
  rw [accepts_iff ne]
  constructor
  · rintro ⟨w,hw⟩
    apply screen hw p _ ne
    intro i
    apply (ids _ _).mpr
    exact EqvGen.rel _ _ ⟨i,rfl⟩
  · classical
    let R := graph P r h
    let lift : A → Quot R := fun a =>
      if h : ∃ x, p x=a then Quot.mk R h.choose else Quot.mk R (0,0)
    have lp (x : Key) : lift (p x)=Quot.mk R x := by
      have hx : ∃ y,p y=p x:=⟨x,rfl⟩
      simp only [lift,dite_eq_left hx]
      exact Quot.eq.mpr ((ids _ _).mp hx.choose_spec)
    have sep : ¬EqvGen R (key r h c) (key r h e) := fun b => ne ((ids _ _).mpr b)
    intro t
    apply (partner_check ok hc he sep).mpr
    suffices u : good (lift (p (key r h c))) (lift (p (key r h e)))
        (tag lift (tag p (ports r h f))) (tag lift (tag p (ports r h g))) by
      simpa only [tag,lp] using u
    rcases t with a|b|⟨x,a,b⟩|⟨x,a,b⟩
    · exact .inl (map_hit lift a)
    · exact .inr (.inl (map_hit lift b))
    · exact .inr (.inr (.inl ⟨lift x,map_hit lift a,map_hit lift b⟩))
    · exact .inr (.inr (.inr ⟨lift x,map_hit lift a,map_hit lift b⟩))

#print axioms reject
#print axioms numbered
#print axioms classify
#print axioms direct_or_proper
#print axioms all_tests
#print axioms accepts_iff
#print axioms partner_check
#print axioms screen
end CollatzConjecture.K24Join
