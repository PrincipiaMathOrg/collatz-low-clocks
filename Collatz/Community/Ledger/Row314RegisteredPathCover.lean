import Collatz.Community.Ledger.Row314B02OddPaths

namespace CollatzConjecture.Row314RegisteredPathCover
open Row314B02OddPaths (Line value comp upper Rel Trace Room Stock ValidPrice Covers
  comp_value upper_value purchased ordinary chain flip halves)
open Row314AffineWordReplay (run)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false

structure Loan (α : Type) where
  slot : α
  index : Line
  clock : ℕ
  backward : Bool

def terminal (h : ℕ) (x : Line) : Line := (run h x.1 x.2).getD (0,0)
def donor {α : Type} (book : α → Line) (l : Loan α) := comp (book l.slot) l.index
def ends {α : Type} (book : α → Line) (l : Loan α) : Line × Line :=
  let c := donor book l
  let lo := terminal l.clock c
  let hi := terminal l.clock (upper c)
  if l.backward then (hi,lo) else (lo,hi)

def Admissible {α : Type} (book : α → Line) (b : Line) (l : Loan α) : Prop :=
  let c := donor book l
  ValidPrice c b ∧ Trace l.clock c (terminal l.clock c) ∧
    Trace l.clock (upper c) (terminal l.clock (upper c))
instance {α : Type} (book : α → Line) (b : Line) (l : Loan α) :
    Decidable (Admissible book b l) := by unfold Admissible; infer_instance

private theorem step {α : Type} {book : α → Line} {P : ℕ → Prop} (inv : Inv P)
    (funds : ∀ s, Stock (book s)) (b : Line) (l : Loan α) (ok : Admissible book b l) :
    Rel P b (ends book l).1 (ends book l).2 := by
  obtain ⟨price,lo,hi⟩ := ok
  have path := purchased inv b (book l.slot) l.index (terminal l.clock (donor book l))
    (terminal l.clock (upper (donor book l))) l.clock (funds l.slot) price lo hi
  cases e : l.backward
  · simpa [ends,e] using path
  · simpa [ends,e] using flip path

def walk {α : Type} (book : α → Line) (b : Line) : List (Loan α) → Line → Line → Bool
  | [], x, y => decide (x=y)
  | l::rest, x, y => decide (x=(ends book l).1) &&
      (decide (Admissible book b l) && walk book b rest (ends book l).2 y)

theorem walk_sound {α : Type} {book : α → Line} {P : ℕ → Prop} (inv : Inv P)
    (funds : ∀ s, Stock (book s)) (b x y : Line) (loans : List (Loan α))
    (ok : walk book b loans x y = true) : Rel P b x y := by
  induction loans generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true ok
    subst y
    exact fun _ _ => Iff.rfl
  | cons l rest ih =>
    obtain ⟨start,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨allowed,remaining⟩ := Bool.and_eq_true_iff.mp tail
    rw [of_decide_eq_true start]
    exact chain (step inv funds b l (of_decide_eq_true allowed)) (ih _ remaining)

structure Leaf (α : Type) where
  clock : ℕ
  meeting : Line
  left : List (Loan α)
  right : List (Loan α)

def accept {α : Type} (book : α → Line) (b : Line) (w : Leaf α) : Bool :=
  decide (Trace w.clock b (terminal w.clock b)) &&
  (decide (Trace w.clock (upper b) (terminal w.clock (upper b))) &&
  (walk book b w.left (terminal w.clock b) w.meeting &&
   walk book b w.right (terminal w.clock (upper b)) w.meeting))

theorem leaf_sound {α : Type} {book : α → Line} {P : ℕ → Prop} (inv : Inv P)
    (funds : ∀ s, Stock (book s)) (b : Line) (w : Leaf α) (ok : accept book b w = true) :
    Rel P b b (upper b) := by
  obtain ⟨lo,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hi,joins⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp joins
  have a := ordinary inv b b (terminal w.clock b) w.clock (of_decide_eq_true lo)
  have c := ordinary inv b (upper b) (terminal w.clock (upper b)) w.clock (of_decide_eq_true hi)
  exact chain (chain a (walk_sound inv funds b _ _ _ left))
    (flip (chain c (walk_sound inv funds b _ _ _ right)))

inductive Tree (α : Type) where
  | leaf (w : Leaf α)
  | branch (even odd : Tree α)

def check {α : Type} (book : α → Line) (b : Line) : Tree α → ℕ → ℕ → Bool
  | .leaf w, r, d => accept book (comp b (r,d)) w
  | .branch left right, r, d =>
      check book b left r (2*d) && check book b right (r+d) (2*d)

def Required (P : ℕ → Prop) (b : Line) (u : ℕ) := Room P b u → Q P (value b u)

theorem cover {α : Type} {book : α → Line} {P : ℕ → Prop} (inv : Inv P)
    (funds : ∀ s, Stock (book s)) (b : Line) (pos : 0<b.1) (tree : Tree α) (r d : ℕ)
    (ok : check book b tree r d = true) : Covers (Required P b) r d := by
  induction tree generalizing r d with
  | leaf w =>
    intro t room
    have addr : value (comp b (r,d)) t = value b (r+d*t) := comp_value b (r,d) t
    have here : Room P (comp b (r,d)) t := by
      unfold Room
      rw [addr]
      exact room
    have positive : 0<(comp b (r,d)).1 := Nat.add_pos_left pos _
    have joined := leaf_sound inv funds (comp b (r,d)) w ok t here
    rw [upper_value _ positive,addr] at joined
    exact joined
  | branch left right le ri =>
    obtain ⟨e,o⟩ := Bool.and_eq_true_iff.mp ok
    exact halves r d (le _ _ e) (ri _ _ o)

#print axioms walk_sound
#print axioms leaf_sound
#print axioms cover
end CollatzConjecture.Row314RegisteredPathCover
