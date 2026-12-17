import Mathlib.Tactic
namespace CollatzConjecture.OriginalBudgetMinima
structure Filtration where
  R : ℕ→ℕ→ℕ→Prop
  refl : ∀ B x, R B x x
  symm : ∀ {B x y},R B x y → R B y x
  trans : ∀ {B x y z},R B x y → R B y z → R B x z
  mono : ∀ {B T x y}, B≤T → R B x y → R T x y
namespace Filtration
variable (F : Filtration)
private theorem inhabited (B n : ℕ) : ∃ m,F.R B n m := ⟨n,F.refl B n⟩
noncomputable def least (B n : ℕ) : ℕ := by classical exact Nat.find (F.inhabited B n)
theorem hit (B n : ℕ) : F.R B n (F.least B n) := by classical exact Nat.find_spec (F.inhabited B n)
theorem le {B n m : ℕ} (go : F.R B n m) : F.least B n≤m := by classical exact Nat.find_min' (F.inhabited B n) go
theorem eq_iff {B u v : ℕ} : F.least B u=F.least B v ↔ F.R B u v := by
  constructor
  · intro eq
    have a:=F.hit B u
    rw [eq] at a
    exact F.trans a (F.symm (F.hit B v))
  · intro path
    exact Nat.le_antisymm (F.le (F.trans path (F.hit B v))) (F.le (F.trans (F.symm path) (F.hit B u)))
noncomputable def elder (B l r : ℕ) := max (F.least B l) (F.least B r)
def Change (B a : ℕ) := (∀ z,F.R B a z → a≤z) ∧ ∃ z,z<a ∧ F.R (B+1) a z

theorem of_edge {B l r : ℕ} (closed : ¬F.R B l r) (opened : F.R (B+1) l r) :
    F.Change B (F.elder B l r) := by
  have distinct : F.least B l≠F.least B r := fun eq=>closed (F.eq_iff.mp eq)
  have next : F.R (B+1) (F.least B l) (F.least B r) :=
    F.trans (F.mono (by omega) (F.symm (F.hit B l))) (F.trans opened (F.mono (by omega) (F.hit B r)))
  rcases lt_or_gt_of_ne distinct with a|a
  · rw [elder,max_eq_right a.le]
    exact ⟨fun z e=>F.le (F.trans (F.hit B r) e),_,a,F.symm next⟩
  · rw [elder,max_eq_left a.le]
    exact ⟨fun z e=>F.le (F.trans (F.hit B l) e),_,a,next⟩

theorem unique {a B T : ℕ} (e : F.Change B a) (d : F.Change T a) : B=T := by
  have no {i j : ℕ} (p : F.Change i a) (q : F.Change j a) : ¬i<j := by
    intro ij
    obtain ⟨z,lt,go⟩:=p.2
    exact lt.not_ge (q.1 z (F.mono (by omega) go))
  exact Nat.le_antisymm (Nat.le_of_not_gt (no d e)) (Nat.le_of_not_gt (no e d))

theorem exists_change {a : ℕ} (first : ∀ z,F.R 0 a z → a≤z)
    (ever : ∃ T,∃ z,z<a ∧ F.R T a z) : ∃ B,F.Change B a := by
  classical
  let k:=Nat.find ever
  have hit : ∃ z,z<a ∧ F.R k a z := Nat.find_spec ever
  have positive : 0<k := by
    by_contra! zero
    have e : k=0 := by omega
    obtain ⟨v,lt,go⟩:=hit
    rw [e] at go
    exact lt.not_ge (first _ go)
  obtain ⟨B,eq⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  refine ⟨B,?_,?_⟩
  · intro z path
    apply le_of_not_gt
    intro smaller
    have bound : k≤B := Nat.find_min' ever ⟨z,smaller,path⟩
    omega
  · simpa only [eq] using hit

def Touch (B l r z : ℕ) := F.R B l z ∨ F.R B r z
def After (B l r x y : ℕ) := F.R B x y ∨ (F.Touch B l r x ∧ F.Touch B l r y)
private theorem transport {B l r a b : ℕ} (e : F.R B a b) (h : F.Touch B l r a) : F.Touch B l r b := by
  rcases h with l|r
  · exact .inl (F.trans l e)
  · exact .inr (F.trans r e)
theorem after_refl (B l r x : ℕ) : F.After B l r x x := .inl (F.refl B x)
theorem after_symm {B l r x y : ℕ} (h : F.After B l r x y) : F.After B l r y x := by
  rcases h with h|h
  · exact .inl (F.symm h)
  · exact .inr ⟨h.2,h.1⟩
theorem after_trans {B l r x y z : ℕ} (a : F.After B l r x y) (b : F.After B l r y z) :
    F.After B l r x z := by
  rcases a with a|a <;> rcases b with b|b
  · exact .inl (F.trans a b)
  · exact .inr ⟨F.transport (F.symm a) b.1,b.2⟩
  · exact .inr ⟨a.1,F.transport b a.2⟩
  · exact .inr ⟨a.1,b.2⟩
theorem elder_of_change {B a l r : ℕ} (change : F.Change B a)
    (only : ∀ x y,F.R (B+1) x y → F.After B l r x y) : F.elder B l r=a := by
  obtain ⟨v,lt,opened⟩:=change.2
  have no : ¬F.R B a v := fun e=>lt.not_ge (change.1 v e)
  have touch:=(only a v opened).resolve_left no
  have least_a : F.least B a=a := Nat.le_antisymm (F.le (F.refl B a)) (change.1 _ (F.hit B a))
  have side {p q : ℕ} (atA : F.R B p a) (atV : F.R B q v) : max (F.least B p) (F.least B q)=a := by
    have big:=(F.eq_iff.mpr atA).trans least_a
    have little:=(F.le atV).trans_lt lt
    rw [big,max_eq_left little.le]
  rcases touch.1 with la|ra <;> rcases touch.2 with lv|rv
  · exact (no (F.trans (F.symm la) lv)).elim
  · exact side la rv
  · unfold elder;rw [max_comm];exact side ra lv
  · exact (no (F.trans (F.symm ra) rv)).elim
#print axioms of_edge
#print axioms unique
#print axioms exists_change
#print axioms elder_of_change
end Filtration
end CollatzConjecture.OriginalBudgetMinima
