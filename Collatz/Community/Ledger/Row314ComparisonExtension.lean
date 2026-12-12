import Collatz.Community.Ledger.Row314CriticalTransfer

namespace CollatzConjecture.Row314ComparisonExtension
open Row314CriticalTransfer (Inv)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

abbrev Rule := ℕ → ℕ → Prop

def Allowed (R : Rule) (P : ℕ → Prop) : Prop :=
  Inv P ∧ ∀ x y, R x y → (P x ↔ P y)

def Same (R : Rule) (a b : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Allowed R P → (P a ↔ P b)

structure Series where
  left : ℕ → ℕ
  right : ℕ → ℕ

def Series.At (F : Series) (P : ℕ → Prop) (i : ℕ) : Prop :=
  P (F.left i) ↔ P (F.right i)

def extend (R : Rule) (F : Series) (n : ℕ) : Rule :=
  fun x y => R x y ∨ ∃ i, i<n ∧ x=F.left i ∧ y=F.right i

variable {R : Rule} {P : ℕ → Prop} {F : Series} {x y z i j n k : ℕ}

theorem allowed_iff : Allowed (extend R F n) P ↔
    Allowed R P ∧ ∀ i, i<n → F.At P i := by
  constructor
  · intro a
    exact ⟨⟨a.1,fun b c r => a.2 b c (.inl r)⟩,
      fun i lt => a.2 _ _ (.inr ⟨i,lt,rfl,rfl⟩)⟩
  rintro ⟨a,b⟩
  refine ⟨a.1,?_⟩
  rintro u v (r|⟨i,lt,rfl,rfl⟩)
  · exact a.2 u v r
  exact b i lt

theorem Same.refl (R : Rule) (x : ℕ) : Same R x x :=
  fun _ _ => Iff.rfl

theorem Same.rev (h : Same R x y) : Same R y x :=
  fun P a => (h P a).symm

theorem Same.chain (h : Same R x y) (g : Same R y z) : Same R x z :=
  fun P a => (h P a).trans (g P a)

theorem Same.up (h : Same R x y) (F : Series) (n : ℕ) :
    Same (extend R F n) x y := fun P a => h P (allowed_iff.mp a).1

theorem Same.later (h : Same (extend R F i) x y) (le : i≤j) :
    Same (extend R F j) x y := by
  intro P a
  obtain ⟨old,low⟩ := allowed_iff.mp a
  exact h P (allowed_iff.mpr ⟨old,fun d lt => low d (lt.trans_le le)⟩)

theorem component (R : Rule) (x : ℕ) : Allowed R (Same R x) := by
  have changeLabel (u v : ℕ) (h : Same R u v) : Same R x u ↔ Same R x v :=
    ⟨fun k => k.chain h,fun k => k.chain h.rev⟩
  exact ⟨fun u => changeLabel _ _ (fun _ a => a.1 u),
    fun u v r => changeLabel _ _ (fun _ a => a.2 u v r)⟩

def Align (R : Rule) (x y a b : ℕ) : Prop :=
  (Same R x a ∧ Same R y b) ∨ (Same R x b ∧ Same R y a)

theorem Align.agree {a b} (matchup : Align R x y a b) (ok : Allowed R P) :
    (P x ↔ P y) ↔ (P a ↔ P b) := by
  rcases matchup with ⟨l,r⟩|⟨l,r⟩
  · rw [l P ok,r P ok]
  rw [l P ok,r P ok]
  exact iff_comm

theorem align {a b} (apart : ¬Same R x y)
    (closes : ∀ P, Allowed R P → (P a ↔ P b) → (P x ↔ P y)) :
    Align R x y a b := by
  have incident (u : ℕ) (sep : ¬(Same R u x ↔ Same R u y)) :
      Same R u a ∨ Same R u b := by
    by_contra none
    exact sep (closes _ (component R u)
      (iff_of_false (fun h => none (.inl h)) (fun h => none (.inr h))))
  have l := incident x (fun h => apart (h.mp (Same.refl R x)))
  have r := incident y (fun h => apart (h.mpr (Same.refl R y)).rev)
  rcases l with l|l <;> rcases r with r|r
  · exact (apart (l.chain r.rev)).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  exact (apart (l.chain r.rev)).elim

/-- The whole strict initial segment is usable. The next comparison
would connect both endpoints, whichever admissible label is chosen. -/
structure Key (R : Rule) (x y : ℕ) (F : Series) (n : ℕ) : Prop where
  apart : ¬Same (extend R F n) x y
  arms : Align (extend R F n) x y (F.left n) (F.right n)

theorem Key.agreement (p : Key R x y F n) (a : Allowed (extend R F n) P) :
    (P x ↔ P y) ↔ F.At P n := p.arms.agree a

theorem Key.after (p : Key R x y F n) : Same (extend R F (n+1)) x y := by
  intro P a
  obtain ⟨old,ok⟩ := allowed_iff.mp a
  have early : Allowed (extend R F n) P :=
    allowed_iff.mpr ⟨old,fun d lt => ok d (by omega)⟩
  exact (p.agreement early).mpr (ok _ (by omega))

theorem Key.unique (p : Key R x y F i) (q : Key R x y F j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (q.apart (p.after.later h)).elim
  · exact h
  exact (p.apart (q.after.later h)).elim

theorem select (apart : ¬Same R x y) (full : Same (extend R F (k+1)) x y) :
    ∃ n, n≤k ∧ Key R x y F n := by
  classical
  have existsN : ∃ n, Same (extend R F (n+1)) x y := ⟨k,full⟩
  let n := Nat.find existsN
  have done : Same (extend R F (n+1)) x y := Nat.find_spec existsN
  have sep : ¬Same (extend R F n) x y := by
    intro early
    by_cases zero : n=0
    · apply apart
      intro P a
      exact early P (allowed_iff.mpr ⟨a,fun i lt => (show False by omega).elim⟩)
    apply Nat.find_min existsN (show n-1<n by omega)
    rw [Nat.sub_add_cancel (show 1≤n by omega)]
    exact early
  refine ⟨n,Nat.find_min' existsN full,sep,align sep ?_⟩
  intro P a hit
  obtain ⟨old,before⟩ := allowed_iff.mp a
  apply done P
  apply allowed_iff.mpr
  refine ⟨old,?_⟩
  intro i lt
  by_cases eq : i=n
  · subst i; exact hit
  exact before i (by omega)

structure Boundary (R : Rule) (x y m : ℕ) : Prop where
  large : 1 < m
  least : ∀ z, 0<z → Same R m z → m≤z
  split : ¬(Same R m x ↔ Same R m y)

theorem boundary (xp : 0<x) (yp : 0<y) (apart : ¬Same R x y) :
    ∃ m, Boundary R x y m := by
  classical
  obtain ⟨u,up,side,diff⟩ : ∃ u, 0<u ∧ (u=x ∨ u=y) ∧ ¬Same R u 1 := by
    by_cases e : Same R x 1
    · exact ⟨y,yp,.inr rfl,fun g => apart (e.chain g.rev)⟩
    exact ⟨x,xp,.inl rfl,e⟩
  have existsM : ∃ z, 0<z ∧ Same R u z := ⟨u,up,Same.refl R u⟩
  let m := Nat.find existsM
  obtain ⟨mp,hit⟩ : 0 < m ∧ Same R u m := Nat.find_spec existsM
  have ne : m≠1 := fun eq => diff (eq ▸ hit)
  refine ⟨m,by omega,fun z zp hz => Nat.find_min' existsM ⟨zp,hit.chain hz⟩,?_⟩
  intro both
  rcases side with rfl|rfl
  · exact apart (hit.chain (both.mp hit.rev))
  exact apart ((both.mpr hit.rev).rev.chain hit.rev)

#print axioms component
#print axioms align
#print axioms Key.unique
#print axioms select
#print axioms boundary
end CollatzConjecture.Row314ComparisonExtension
