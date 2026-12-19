import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.List.Basic

/-! Pure numerical checker for residue-class charged interval certificates.
The definitions below copy the actual arithmetic of TriplingChargedClassRank,
TriplingTowerForkRoute and TriplingIntervalChargedExcept. The separate bridge
proves equality with the canonical checker; no Collatz conclusion is assumed. -/
namespace CollatzConjecture.TriplingGatesKernel

abbrev Form := Nat × Nat

inductive NCover where
  | word (w : List Nat)
  | fork (p l r : List Nat)
  | two (l r : NCover)
  | three (l m r : NCover)

def avoids (x : Form) (m r : Nat) : Bool :=
  let g := x.2.gcd m
  decide (x.1 % g ≠ r % g)

def permit (bl : List (Nat × Nat)) (x : Form) : Bool :=
  bl.all (fun c => avoids x c.1 c.2)

def small (Ab Sb fee : Nat) (x : Form) : Bool :=
  decide (fee*x.1 < Ab ∧ fee*x.2 ≤ Sb)

def pay (bl : List (Nat × Nat)) (A S : Nat) (x : Form) : Bool :=
  permit bl x && small A S 1 x

def stepForm (afford : Form → Bool) (x : Form) : Nat → Option Form
  | 0 => some (2*x.1, 2*x.2)
  | 1 => if x.1%2=0 ∧ x.2%2=0 then some (x.1/2, x.2/2) else none
  | 2 => if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2, 3*x.2/2) else none
  | 3 => if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3, 2*x.2/3) else none
  | 4 => if x.1%9=1 ∧ x.2%9=0 ∧ afford x=true then some (9*x.1-1, 9*x.2) else none
  | 5 => let y : Form := ((x.1+1)/9,x.2/9)
         if x.1%81=8 ∧ x.2%81=0 ∧ afford y=true then some y else none
  | _+6 => none

def follow (afford : Form → Bool) (x : Form) : List Nat → Option Form
  | [] => some x
  | op :: rest => (stepForm afford x op).bind (fun y => follow afford y rest)

def finish (Ab Sb den : Nat) : Option Form → Bool
  | none => false
  | some x => decide (0<x.1) && small Ab Sb den x

def gPlain (bl : List (Nat × Nat)) (a s F den : Nat) (word : List Nat) : Bool :=
  finish (F*a) (F*s) den (follow (pay bl (F*a) (F*s)) (a,s) word)

def gFork (bl : List (Nat × Nat)) (a s F den : Nat) (pre left right : List Nat) : Bool :=
  let fee := pay bl (F*a) (F*s)
  let doneWord := fun x w => finish (F*a) (F*s) den (follow fee x w)
  match follow fee (a,s) pre with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) left && doneWord (2*x.1+1,2*x.2) right

def gSafe (bl : List (Nat × Nat)) (F den : Nat) : NCover → Nat → Nat → Bool
  | .word w, a, s => gPlain bl a s F den w
  | .fork p l r, a, s => gFork bl a s F den p l r
  | .two l r, a, s => gSafe bl F den l a (2*s) && gSafe bl F den r (a+s) (2*s)
  | .three l m r, a, s =>
      gSafe bl F den l a (3*s) && gSafe bl F den m (a+s) (3*s) && gSafe bl F den r (a+2*s) (3*s)

end CollatzConjecture.TriplingGatesKernel
