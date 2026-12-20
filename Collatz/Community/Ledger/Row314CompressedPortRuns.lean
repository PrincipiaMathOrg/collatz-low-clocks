import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.Row314OriginalPeriodicAnchors

namespace CollatzConjecture.Row314CompressedPortRuns
open Row314OriginalPeriodicAnchors (At)
abbrev Line := ℕ × ℕ
abbrev Block := Bool × ℕ

def val (y : Line) (t : ℕ) := y.1+y.2*t

/-- Reverse a whole run. An odd block checks both exact ternary divisions. -/
def back (w : Block) (y : Line) : Option Line :=
  if w.1 then
    let g := 3^w.2
    let q := (y.1+1)/g
    let s := y.2/g
    if 0<q ∧ g*q=y.1+1 ∧ g*s=y.2 then some (2^w.2*q-1,2^w.2*s) else none
  else some (2^w.2*y.1,2^w.2*y.2)

private theorem flats (e y : ℕ) : shortcutStep^[e] (2^e*y)=y := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply]
    have eqn : 2^(e+1)*y=2*(2^e*y) := by rw [pow_succ]; ring
    rw [eqn]
    have par : Even (2*(2^e*y)) := ⟨2^e*y,by ring⟩
    simpa [shortcutStep,par] using ih

private theorem odds (e n : ℕ) (pos : 0<n) :
    shortcutStep^[e] (2^e*n-1)=3^e*n-1 := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply]
    have top : 2^(e+1)*n=2*(2^e*n) := by rw [pow_succ]; ring
    have big : 0<2^e*n := by positivity
    have hop : ¬Even (2^(e+1)*n-1) := by rw [Nat.even_iff,top]; omega
    have one : shortcutStep (2^(e+1)*n-1)=2^e*(3*n)-1 := by
      rw [shortcutStep]
      split
      · contradiction
      rw [top]
      rw [show 2^e*(3*n)=3*(2^e*n) by ring]; omega
    rw [one,ih _ (by omega),pow_succ]; ring_nf

theorem back_sound {w : Block} {x y : Line} (good : back w y=some x) (t : ℕ) :
    shortcutStep^[w.2] (val x t)=val y t := by
  rcases w with ⟨bit,k⟩
  rcases y with ⟨a,d⟩
  cases bit with
  | false =>
    simp [back] at good
    subst x
    change shortcutStep^[k] (2^k*a+2^k*d*t)=a+d*t
    rw [show 2^k*a+2^k*d*t=2^k*(a+d*t) by ring,flats]
  | true =>
    simp only [back,if_true] at good
    split at good
    next ok =>
      obtain ⟨pos,base,stride⟩ := ok
      simp only [Option.some.injEq] at good
      subst x
      let q := (a+1)/3^k
      let s := d/3^k
      change 0<q at pos
      change 3^k*q=a+1 at base
      change 3^k*s=d at stride
      change shortcutStep^[k] (2^k*q-1+2^k*s*t)=a+d*t
      have pq : 0<2^k*q := Nat.mul_pos (pow_pos (by decide) k) pos
      have eqn : 2^k*q-1+2^k*s*t=2^k*(q+s*t)-1 := by
        rw [Nat.mul_add,←Nat.mul_assoc]; omega
      rw [eqn,odds _ _ (by omega),Nat.mul_add,←Nat.mul_assoc,base,stride]; omega
    next => contradiction

def rewind : List Block → Line → Option Line
  | [], y => some y
  | w::ws, y => (back w y).bind (rewind ws)

def ticks : List Block → ℕ
  | [] => 0
  | w::ws => w.2+ticks ws

theorem rewind_sound (ws : List Block) {x y : Line} (ok : rewind ws y=some x) (t : ℕ) :
    shortcutStep^[ticks ws] (val x t)=val y t := by
  induction ws generalizing y with
  | nil => simpa [rewind,ticks] using congrArg (fun z : Line => val z t) (Option.some.inj ok).symm
  | cons w ws ih =>
    cases h : back w y with
    | none => simp [rewind,h] at ok
    | some z =>
      have ht : rewind ws z=some x := by simpa [rewind,h] using ok
      rw [ticks,Function.iterate_add_apply,ih ht,back_sound h]

def paid (C : ℕ) (b y : Line) (ws : List Block) : Bool :=
  match rewind ws y with
  | none => false
  | some x => decide (0<x.1 ∧ C*x.1≤b.1 ∧ C*x.2≤b.2)

theorem paid_sound {C : ℕ} {b y : Line} {ws : List Block} (ok : paid C b y ws=true)
    (t j X : ℕ) (arrives : shortcutStep^[j] X=val y t) : At C (val b t) X := by
  cases h : rewind ws y with
  | none => simp [paid,h] at ok
  | some x =>
    obtain ⟨pos,base,stride⟩ : 0<x.1 ∧ C*x.1≤b.1 ∧ C*x.2≤b.2 := by simpa [paid,h] using ok
    refine ⟨val x t,j,ticks ws,?_,?_,arrives.trans (rewind_sound ws h t).symm⟩
    · dsimp [val]; omega
    · dsimp [val]; rw [Nat.mul_add,←Nat.mul_assoc]
      exact Nat.add_le_add base (Nat.mul_le_mul_right _ stride)

#print axioms paid_sound
end CollatzConjecture.Row314CompressedPortRuns
