import Collatz.Community.Ledger.Row314CarrySixCatalog

namespace CollatzConjecture.Row314ShieldTrees
open ThreeHeightSixGateCertificates (Form value)
inductive Tree (α : Type) where
  | leaf (a : α)
  | pair (left right : Tree α)

def mem {α} (a : α) : Tree α → Prop
  | .leaf b => a=b
  | .pair l r => mem a l ∨ mem a r

def all {α} (f : α → Prop) : Tree α → Prop
  | .leaf b => f b
  | .pair l r => all f l ∧ all f r

def any {α} (f : α → Bool) : Tree α → Bool
  | .leaf b => f b
  | .pair l r => any f l || any f r

theorem read {α} {P : α → Prop} {a : α} {t : Tree α} (checked : all P t) (h : mem a t) : P a := by
  induction t with
  | leaf b => exact h ▸ checked
  | pair l r hl hr => exact h.elim (hl checked.1) (hr checked.2)

theorem select {α} (f : α → Bool) (t : Tree α) :
    any f t=true ↔ ∃ a,mem a t ∧ f a=true := by
  induction t with
  | leaf b => simp [any,mem]
  | pair l r hl hr =>
    simp only [any,Bool.or_eq_true,hl,hr,mem]
    constructor
    · rintro (⟨a,h,v⟩ | ⟨a,h,v⟩)
      · exact ⟨a,Or.inl h,v⟩
      · exact ⟨a,Or.inr h,v⟩
    · rintro ⟨a,h|h,v⟩
      · exact Or.inl ⟨a,h,v⟩
      · exact Or.inr ⟨a,h,v⟩

def index (x : ℕ) (f : Form) := (x-f.constant)/f.slope

def onRay (x : ℕ) (f : Form) := decide (x=value f (index x f))

theorem recover (f : Form) (t : ℕ) (ht : 0<f.slope) : index (value f t) f=t := by
  simp [index,value,Nat.mul_div_cancel_left _ ht]

theorem onRay_iff (x : ℕ) (f : Form) : onRay x f=true ↔ ∃ t,x=value f t := by
  rw [onRay,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨t,rfl⟩
    by_cases h : f.slope=0
    · simp [value,h]
    · rw [recover f t (Nat.pos_of_ne_zero h)]

end CollatzConjecture.Row314ShieldTrees
