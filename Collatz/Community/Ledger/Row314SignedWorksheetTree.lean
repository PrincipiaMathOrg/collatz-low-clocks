import Collatz.Community.Ledger.Row314SignedCompletePartition

namespace CollatzConjecture.Row314SignedWorksheetTree
open Row314SignedCompletePartition (Cell)

/-- A reference to one of the three prior lists consumed at the original buyer. -/
inductive Prior | funded | ordinary | tail deriving DecidableEq, Repr

/-- The two remaining inputs to the finite reduction: earlier whole-row proofs and
    payments on the residual cofactor progressions. -/
inductive Need | earlier | cofactor deriving DecidableEq, Repr

inductive Tree
  | prior (p : Prior) (index : ℕ)
  | need (kind : Need)
  | split (even odd : Tree)

/-- Check the actual residue and stride of each reference at its derived address. -/
def Tree.valid (source : Prior → ℕ → Option Cell) : Tree → ℕ → ℕ → Bool
  | .prior k i, a, m => source k i == some (a, m)
  | .need _, _, _ => true
  | .split l r, a, m => l.valid source a (2*m) && r.valid source (a+m) (2*m)

/-- Read the remaining natural-number progressions directly from the tree. -/
def Tree.cells (kind : Need) : Tree → ℕ → ℕ → List Cell
  | .prior _ _, _, _ => []
  | .need k, a, m => if k = kind then [(a,m)] else []
  | .split l r, a, m => l.cells kind a (2*m) ++ r.cells kind (a+m) (2*m)

def On (F : ℕ → Prop) (c : Cell) := ∀ j, F (c.1 + c.2*j)

theorem Tree.sound {F : ℕ → Prop} {source : Prior → ℕ → Option Cell}
    (prior : ∀ k i c, source k i = some c → On F c)
    (t : Tree) (a m : ℕ) (checked : t.valid source a m = true)
    (paid : ∀ k c, c ∈ t.cells k a m → On F c) : On F (a,m) := by
  induction t generalizing a m with
  | prior k i =>
    have bound : source k i = some (a,m) := by simpa [Tree.valid] using checked
    exact prior k i (a,m) bound
  | need k =>
    exact paid k (a,m) (by simp [Tree.cells])
  | split l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp checked
    have left := ihl a (2*m) hl (fun k c h => paid k c (List.mem_append_left _ h))
    have right := ihr (a+m) (2*m) hr (fun k c h => paid k c (List.mem_append_right _ h))
    intro n
    change F (a+m*n)
    have division := Nat.mod_add_div n 2
    by_cases even : n%2 = 0
    · have h : n = 2*(n/2) := by omega
      have eqn : a+m*n = a+(2*m)*(n/2) := by
        calc a+m*n = a+m*(2*(n/2)) := congrArg (fun q => a+m*q) h
             _ = _ := by ring
      rw [eqn]
      exact left (n/2)
    · have h : n = 1+2*(n/2) := by omega
      have eqn : a+m*n = (a+m)+(2*m)*(n/2) := by
        calc a+m*n = a+m*(1+2*(n/2)) := congrArg (fun q => a+m*q) h
             _ = _ := by ring
      rw [eqn]
      exact right (n/2)

#print axioms Tree.sound
end CollatzConjecture.Row314SignedWorksheetTree
