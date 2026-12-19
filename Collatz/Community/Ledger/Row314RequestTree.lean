import Collatz.Community.Ledger.Row314Ray29Transfer

namespace CollatzConjecture.Row314RequestTree
open ThreeHeightSixGateCertificates
open Row314OppositeAnchorSixDonor (miss)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

/-- Each receipt keeps its actual caller and the substitution into its
book, so that the incoming request can be recovered from the target. -/
structure Receipt where
  caller : Form
  gate : Form
  shift : Form

def plug (f w : Form) : Form :=
  ⟨f.constant+f.slope*w.constant,f.slope*w.slope⟩
def Receipt.target (x : Receipt) := plug x.gate x.shift
def Receipt.source (x : Receipt) := plug x.caller x.shift

theorem compose (f w : Form) (t : ℕ) : value (plug f w) t=value f (value w t) := by
  simp only [plug,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

inductive Tree where
  | leaf (xs : List Receipt)
  | fork (modulus : ℕ) (left right : Tree)

def Tree.items : Tree → List Receipt
  | .leaf xs => xs
  | .fork _ l r => l.items ++ r.items

def Tree.Has (tree : Tree) (b : ℕ) : Prop := ∃ x ∈ tree.items, ∃ t, b=value x.target t

def Tree.ordered : Tree → Bool
  | .leaf _ => true
  | .fork d l r => (l.ordered && r.ordered) &&
    (l.items.all (fun x => decide (x.target.slope%d=0 ∧ x.target.constant%d<d/2)) &&
     r.items.all (fun x => decide (x.target.slope%d=0 ∧ d/2≤x.target.constant%d)))

/-- If the queried progression has no fixed digit here, use both
children. No claim rests on guessing a residue of its parameter. -/
def Tree.run (g : Form) (test : Receipt → Bool) : Tree → Bool
  | .leaf xs => xs.all test
  | .fork d l r =>
    if g.slope%d=0 then
      if g.constant%d<d/2 then l.run g test else r.run g test
    else l.run g test && r.run g test

theorem inspect {tree : Tree} {g : Form} {test : Receipt → Bool} {x : Receipt} {u t : ℕ}
    (ordered : tree.ordered=true) (ok : tree.run g test=true)
    (entry : x∈tree.items) (eqn : value x.target t=value g u) : test x=true := by
  induction tree with
  | leaf xs => exact List.all_eq_true.mp ok _ entry
  | fork d l r li ri =>
    simp only [Tree.ordered,Bool.and_eq_true_iff] at ordered
    simp only [Tree.items,List.mem_append] at entry
    rw [Tree.run] at ok
    have pull (xf : x.target.slope%d=0) (gf : g.slope%d=0) :
        x.target.constant%d=g.constant%d := by
      rw [← mod_val x.target t d (x.target.constant%d) rfl xf,eqn]
      exact mod_val g u d _ rfl gf
    rcases entry with lo|hi
    · apply li ordered.1.1 _ lo
      obtain ⟨flat,low⟩ := of_decide_eq_true (List.all_eq_true.mp ordered.2.1 _ lo)
      split at ok
      · rename_i gf
        rw [pull flat gf] at low
        rw [if_pos low] at ok
        exact ok
      exact (Bool.and_eq_true_iff.mp ok).1
    apply ri ordered.1.2 _ hi
    obtain ⟨flat,high⟩ := of_decide_eq_true (List.all_eq_true.mp ordered.2.2 _ hi)
    split at ok
    · rename_i gf
      rw [pull flat gf] at high
      rw [if_neg (not_lt_of_ge high)] at ok
      exact ok
    exact (Bool.and_eq_true_iff.mp ok).2

def separate (g : Form) (x : Receipt) : Bool :=
  decide (x.target.constant%Nat.gcd g.slope x.target.slope ≠ g.constant%Nat.gcd g.slope x.target.slope)

theorem apart {g : Form} {x : Receipt} {u t}
    (hit : separate g x=true) : value x.target t≠value g u :=
  miss (w:=t) (t:=u) (of_decide_eq_true hit)

theorem avoid {tree : Tree} {g : Form} (ordered : tree.ordered=true)
    (ok : tree.run g (separate g)=true) {b} (hit : tree.Has b) (u : ℕ) : b≠value g u := by
  obtain ⟨x,mem,t,rfl⟩ := hit
  intro eqn
  exact apart (inspect ordered ok mem eqn) eqn

def incoming (f g : Form) (x : Receipt) : Bool :=
  separate g x || decide (x.caller=f ∧ x.gate=g)

/-- Any overlapping gate is the same physical gate at the original
caller and the same substituted parameter. -/
theorem back {tree : Tree} {f g : Form} (ordered : tree.ordered=true)
    (ok : tree.run g (incoming f g)=true) {x : Receipt} (mem : x∈tree.items)
    (pos : 0<x.gate.slope) {t u} (eqn : value x.target t=value g u) :
    value f u=value x.source t := by
  have test := inspect ordered ok mem eqn
  rcases Bool.or_eq_true_iff.mp test with disj|agree
  · exact (apart disj eqn).elim
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true agree
  rw [Receipt.target,compose] at eqn
  have same : value x.shift t=u := by
    apply Nat.eq_of_mul_eq_mul_left pos
    change x.gate.constant+x.gate.slope*value x.shift t=x.gate.constant+x.gate.slope*u at eqn
    exact Nat.add_left_cancel eqn
  rw [Receipt.source,compose,same]

#print axioms inspect
#print axioms avoid
#print axioms back
end CollatzConjecture.Row314RequestTree
