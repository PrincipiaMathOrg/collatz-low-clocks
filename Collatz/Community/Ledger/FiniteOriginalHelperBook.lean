import Collatz.Community.Ledger.TwoHelperPath
import Mathlib.Data.List.Dedup
import Collatz.Community.Ledger.SingleHelperOrbitNormalForm
namespace CollatzConjecture.FiniteOriginalHelperBook
open Row314CommonRank (parent)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open SingleHelperOrbitNormalForm (AtMostOne Transfer)
open Function

def Supports (fs : List ℕ) (x y : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → (∀ c∈fs, Q P c) → (P x ↔ P y)

private theorem refl (fs : List ℕ) (x : ℕ) : Supports fs x x := fun _ _ _=>Iff.rfl
private theorem flip {fs : List ℕ} {x y : ℕ} (a : Supports fs x y) : Supports fs y x :=
  fun P inv b=>(a P inv b).symm
private theorem chain {fs : List ℕ} {x y z : ℕ} (l : Supports fs x y) (r : Supports fs y z) :
    Supports fs x z := fun P inv b=>(l P inv b).trans (r P inv b)
private theorem transport {fs : List ℕ} {u v : ℕ} (uv : Supports fs u v) (z : ℕ) :
    Supports fs u z ↔ Supports fs v z := ⟨chain (flip uv),chain uv⟩
private theorem step (fs : List ℕ) (n : ℕ) : Supports fs n (shortcutStep n) := fun _ inv _=>inv n
private theorem member {fs : List ℕ} {c : ℕ} (mem : c∈fs) : Supports fs c (9*c-1) := fun _ _ book=>book c mem

def tip (c : ℕ) (dir : Bool) : ℕ := if dir then 9*c-1 else c

theorem append_iff (fs : List ℕ) (c x y : ℕ) :
    Supports (c::fs) x y ↔ Supports fs x y ∨
    ∃ dir : Bool, Supports fs x (tip c dir) ∧ Supports fs y (tip c (!dir)) := by
  classical
  constructor
  · intro action
    let H:=Supports fs x c ∨ Supports fs x (9*c-1)
    let P:=fun z=>Supports fs z x ∨ (H ∧ (Supports fs z c ∨ Supports fs z (9*c-1)))
    have respected {u v : ℕ} (uv : Supports fs u v) : P u ↔ P v :=
      or_congr (transport uv _) (and_congr_right fun _=>or_congr (transport uv _) (transport uv _))
    have edge : Q P c := by
      by_cases h : H
      · exact iff_of_true (.inr ⟨h,.inl (refl fs c)⟩) (.inr ⟨h,.inr (refl fs _)⟩)
      · have nc : ¬P c := by
          rintro (m|m)
          · exact h (.inl (flip m))
          · exact h m.1
        have nd : ¬P (9*c-1) := by
          rintro (m|m)
          · exact h (.inr (flip m))
          · exact h m.1
        exact iff_of_false nc nd
    have reach:= (action P (fun n=>respected (step fs n)) (by
      intro v mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact edge
      · exact respected (member mem))).mp (.inl (refl fs x))
    rcases reach with direct | ⟨xc|xd,yc|yd⟩
    · exact .inl (flip direct)
    · exact .inl (chain xc (flip yc))
    · exact .inr ⟨false,xc,yd⟩
    · exact .inr ⟨true,xd,yc⟩
    · exact .inl (chain xd (flip yd))
  · rintro (direct|⟨dir,l,r⟩) P inv book
    · exact direct P inv (fun a mem=>book a (List.mem_cons_of_mem c mem))
    have before := fun a (mem : a∈fs)=>book a (List.mem_cons_of_mem c mem)
    have raw:=book c (.head _)
    cases dir
    · exact (l P inv before).trans (raw.trans (r P inv before).symm)
    · exact (l P inv before).trans (raw.symm.trans (r P inv before).symm)

private theorem inv_meets (z a : ℕ) : Meets a z ↔ Meets (shortcutStep a) z := by
  constructor
  · rintro ⟨i,j,eq⟩
    cases i with
    | zero =>
      refine ⟨0,j+1,?_⟩
      simpa only [iterate_succ_apply',iterate_zero_apply] using congrArg shortcutStep eq
    | succ i => exact ⟨i,j,by simpa only [iterate_succ_apply] using eq⟩
  · rintro ⟨i,j,eq⟩
    exact ⟨i+1,j,by simpa only [iterate_succ_apply] using eq⟩

theorem empty_iff (x y : ℕ) : Supports [] x y ↔ Meets x y := by
  constructor
  · intro p
    exact (p (fun v=>Meets v y) (inv_meets y) (by simp)).mpr ⟨0,0,rfl⟩
  · rintro ⟨i,j,eq⟩ P inv _
    have go (n k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
    exact (go x i).trans (eq ▸ (go y j).symm)

theorem singleton_iff (x y c : ℕ) : Supports [c] x y ↔ Transfer x y c (9*c-1) := by
  constructor
  · intro p P inv e
    exact p P inv (by intro v mem;have hv:=List.mem_singleton.mp mem;subst v;exact e)
  · intro p P inv b;exact p P inv (b c (.head _))

private theorem ordinary {x y : ℕ} (m : Meets x y) (fs : List ℕ) : Supports fs x y :=
  fun P inv _=>(empty_iff _ _).mpr m P inv (by simp)

private theorem flip_meets {x y : ℕ} (m : Meets x y) : Meets y x := by
  obtain ⟨i,j,e⟩:=m;exact ⟨j,i,e.symm⟩

private theorem follow_tip {fs : List ℕ} {c : ℕ} (mem : c∈fs) (d : Bool) :
    Supports fs (tip c d) (tip c (!d)) := by
  cases d with
  | false => exact member mem
  | true => exact flip (member mem)

private theorem reach_center {x c : ℕ} {d : Bool} (m : Meets x (tip c d)) :
    Supports [c] x c := by
  cases d with
  | false => exact ordinary m _
  | true => exact chain (ordinary m _) (flip (member (.head _)))

def OneLink (x y c : ℕ) : Prop :=
  ∃ p : Bool, Meets x (tip c p) ∧ Meets y (tip c (!p))
def Ordered (x y c d : ℕ) : Prop :=
  ∃ p q : Bool, Meets x (tip c p) ∧ Meets (tip c (!p)) (tip d q) ∧ Meets y (tip d (!q))

theorem one_split (x y c : ℕ) : Supports [c] x y ↔ Meets x y ∨ OneLink x y c := by
  rw [append_iff]
  simp only [empty_iff,OneLink]

private theorem ordered_support {fs : List ℕ} {x y c d : ℕ} (firstMem : c∈fs) (lastMem : d∈fs)
    (hit : Ordered x y c d) : Supports fs x y := by
  obtain ⟨p,q,l,m,r⟩:=hit
  exact chain (ordinary l fs) (chain (follow_tip firstMem p) (chain (ordinary m fs)
    (chain (follow_tip lastMem q) (flip (ordinary r fs)))))

/-- Two designated helpers suffice exactly when a single one suffices
or one of their two orders and four independent orientations gives three
ordinary orbit meetings. The three contacts may use arbitrary clocks. -/
theorem two_iff (x y c d : ℕ) : Supports [c,d] x y ↔
    Supports [c] x y ∨ Supports [d] x y ∨ Ordered x y c d ∨ Ordered x y d c := by
  constructor
  · intro allowed
    rcases (append_iff [d] c x y).mp allowed with justD | ⟨p,left,right⟩
    · exact .inr (.inl justD)
    rcases (one_split _ _ _).mp left with xl | ⟨s,xd,ld⟩
    · rcases (one_split _ _ _).mp right with yr | ⟨u,yd,rd⟩
      · exact .inl ((one_split _ _ _).mpr (.inr ⟨p,xl,yr⟩))
      · exact .inr (.inr (.inl ⟨p,!u,xl,rd,by simpa using yd⟩))
    · rcases (one_split _ _ _).mp right with yr | ⟨u,yd,_⟩
      · exact .inr (.inr (.inr ⟨s,p,xd,flip_meets ld,yr⟩))
      · exact .inr (.inl (chain (reach_center xd) (flip (reach_center yd))))
  · rintro (l|r|cFirst|dFirst)
    · exact fun P inv book=>l P inv (fun v mem=>book v (by have hv:=List.mem_singleton.mp mem;subst v;exact .head _))
    · exact fun P inv book=>r P inv (fun v mem=>book v (List.mem_cons_of_mem c mem))
    · exact ordered_support (.head _) (.tail _ (.head _)) cFirst
    · exact ordered_support (.tail _ (.head _)) (.head _) dFirst

def Eligible (W : ℕ → ℕ) (h c : ℕ) : Prop := 0<c ∧ c%9=1 ∧ W c<W (parent h)
def Two (W : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ c d, Eligible W h c ∧ Eligible W h d ∧ Supports [c,d] (parent h) (9*parent h-1)

theorem residual_two (W : ℕ → ℕ) (h : ℕ) (unpaid : ¬Row314PaidCrossed.PaidCrossed W h)
    (apart : ¬Meets (parent h) (9*parent h-1)) : Two W h ↔
    ∃ c d, c≠d ∧ Eligible W h c ∧ Eligible W h d ∧ Ordered (parent h) (9*parent h-1) c d := by
  have noOne (c : ℕ) (eligible : Eligible W h c) : ¬Supports [c] (parent h) (9*parent h-1) := by
    intro only
    exact apart ((SingleHelperOrbitNormalForm.residual_iff W h unpaid).mp
      (.inr ⟨c,eligible.1,eligible.2.1,eligible.2.2,(singleton_iff _ _ _).mp only⟩))
  constructor
  · rintro ⟨c,d,cok,dok,support⟩
    have distinct : c≠d := by
      rintro rfl
      apply noOne c cok
      intro P inv book
      exact support P inv (by intro v mem;exact book v (by simpa using mem))
    rcases (two_iff _ _ _ _).mp support with cOnly|dOnly|cd|dc
    · exact (noOne c cok cOnly).elim
    · exact (noOne d dok dOnly).elim
    · exact ⟨c,d,distinct,cok,dok,cd⟩
    · exact ⟨d,c,Ne.symm distinct,dok,cok,dc⟩
  · rintro ⟨c,d,_,cok,dok,cd⟩
    exact ⟨c,d,cok,dok,(two_iff _ _ _ _).mpr (.inr (.inr (.inl cd)))⟩

#print axioms append_iff
#print axioms two_iff
#print axioms residual_two
end CollatzConjecture.FiniteOriginalHelperBook

namespace CollatzConjecture.FiniteOriginalCertificates
open Relation
open ThreeLowPairRank (Q)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
open FiniteOriginalHelperBook (Supports Eligible Ordered Two tip)

def Uniform (fit : ℕ → Prop) (x y : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → (∀ c, fit c → Q P c) → (P x ↔ P y)

private def E (fit : ℕ → Prop) (a z : ℕ) := z=shortcutStep a ∨ (fit a ∧ z=9*a-1)

private theorem weaken {fs gs : List ℕ} {x y : ℕ} (sub : ∀ c∈fs, c∈gs) (ok : Supports fs x y) :
    Supports gs x y := fun P inv book=>ok P inv (fun c hc=>book c (sub c hc))

theorem finite_iff (fit : ℕ → Prop) (x y : ℕ) : Uniform fit x y ↔
    ∃ fs : List ℕ, fs.Nodup ∧ (∀ c∈fs, fit c) ∧ Supports fs x y := by
  classical
  constructor
  · intro all
    let G:=E fit
    have move {u v : ℕ} (edge : G u v) : EqvGen G x u ↔ EqvGen G x v := by
      have link:=EqvGen.rel _ _ edge
      exact ⟨fun p=>EqvGen.trans _ _ _ p link,fun p=>EqvGen.trans _ _ _ p (EqvGen.symm _ _ link)⟩
    have path : EqvGen G x y := (all (EqvGen G x) (fun n=>move (.inl rfl))
      (fun c hc=>move (.inr ⟨hc,rfl⟩))).mp (.refl x)
    have extract {u v : ℕ} (hit : EqvGen G u v) :
        ∃ fs : List ℕ, (∀ c∈fs, fit c) ∧ Supports fs u v := by
      induction hit with
      | rel a z e =>
        rcases e with rfl|⟨ha,rfl⟩
        · exact ⟨[],by simp,fun P inv _=>inv a⟩
        · exact ⟨[a],by simpa using ha,fun P inv b=>b a (.head _)⟩
      | refl a => exact ⟨[],by simp,fun _ _ _=>Iff.rfl⟩
      | symm _ _ _ ih =>
        obtain ⟨fs,ok,s⟩:=ih
        exact ⟨fs,ok,fun P inv b=>(s P inv b).symm⟩
      | trans _ _ _ _ _ lhs rhs =>
        obtain ⟨fs,f,p⟩:=lhs
        obtain ⟨gs,g,q⟩:=rhs
        refine ⟨fs++gs,?_,?_⟩
        · intro a mem
          exact (List.mem_append.mp mem).elim (f a) (g a)
        · intro P inv b
          exact (p P inv (fun a mem=>b a (List.mem_append_left _ mem))).trans
            (q P inv (fun a mem=>b a (List.mem_append_right _ mem)))
    obtain ⟨fs,f,s⟩:=extract path
    exact ⟨fs.dedup, List.nodup_dedup _,fun a mem=>f a (List.mem_dedup.mp mem),
      weaken (fun _ mem=>List.mem_dedup.mpr mem) s⟩
  · rintro ⟨fs,_,ok,cert⟩ P inv available
    exact cert P inv (fun c mem=>available c (ok c mem))

private theorem flip {x y : ℕ} (m : Meets x y) : Meets y x := by
  obtain ⟨i,j,e⟩:=m;exact ⟨j,i,e.symm⟩

theorem ordered_iff (b c d : ℕ) : Ordered b (9*b-1) c d ↔ ∃ p q : Bool, TwoHelperPath.Path b c d p q := by
  constructor
  · rintro ⟨p,q,l,m,r⟩
    refine ⟨p,!q,l,?_,flip r⟩
    cases q <;> exact m
  · rintro ⟨p,q,l,m,r⟩
    refine ⟨p,!q,l,m,?_⟩
    cases q <;> exact flip r

/-- Both donor orders are allowed by the ordered existential. Each of the
four limb orientations belongs to the original physical two-helper Path. -/
theorem actual_two (W : ℕ → ℕ) (h : ℕ) (unpaid : ¬Row314PaidCrossed.PaidCrossed W h)
    (apart : ¬Meets (parent h) (9*parent h-1)) : Two W h ↔
    ∃ c d, c≠d ∧ Eligible W h c ∧ Eligible W h d ∧ ∃ p q : Bool, TwoHelperPath.Path (parent h) c d p q := by
  rw [FiniteOriginalHelperBook.residual_two W h unpaid apart]
  simp only [ordered_iff]

/-- The original absolute wallet admits an arbitrary certificate exactly
when some finite sheet of distinct affordable helpers suffices. -/
theorem at_budget (W : ℕ → ℕ) (budget x : ℕ) :
    Uniform (fun c=>0<c ∧ c%9=1 ∧ W c<budget) x (9*x-1) ↔
    ∃ fs : List ℕ, fs.Nodup ∧ (∀ c∈fs, 0<c ∧ c%9=1 ∧ W c<budget) ∧ Supports fs x (9*x-1) :=
  finite_iff _ _ _
#print axioms finite_iff
#print axioms actual_two
#print axioms at_budget
end CollatzConjecture.FiniteOriginalCertificates
