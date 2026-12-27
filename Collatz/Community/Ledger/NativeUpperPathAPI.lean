import Collatz.Community.Ledger.Row314BinaryJoin

namespace CollatzConjecture.NativeUpperPathAPI
open Row314BinaryJoin (Result)
open Original54HeightOneBook (pair)
abbrev Q (P : ℕ→Prop) (b : ℕ) := P b↔P (9*b-1)
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

structure Form where
  a : ℕ
  s : ℕ
  e : ℕ
  deriving Inhabited

def value (f : Form) (x : ℕ) := f.a+f.s*x
def upper (f : Form) : Form := ⟨9*f.a-1,9*f.s,f.e⟩
def side (b : Bool) (f : Form) := if b then upper f else f

theorem upper_value {f : Form} (pos : 0<f.a) (z : ℕ) : value (upper f) z=9*value f z-1 :=by
  change (9*f.a-1)+(9*f.s)*z=9*(f.a+f.s*z)-1
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

def Match (r h : ℕ) (f g : Form) : Prop :=
  pair (f.e+h) (g.e+h) (value f r) (value g r) (f.s*2^h) (g.s*2^h)
instance (r h : ℕ) (f g : Form) : Decidable (Match r h f g) :=by unfold Match;infer_instance

theorem agree {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {r h : ℕ} {f g : Form} (m : Match r h f g) (z : ℕ) :
    P (value f (r+2^h*z)) ↔ P (value g (r+2^h*z)) :=by
  have eq:=Row314BinaryJoin.matchLabels inv m z
  simpa only [value,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] using eq

def check (pool : Array Form) (r h : ℕ) (last : Form) (cur : Form) : List ℕ → Bool
  | [] => decide (Match r h cur last)
  | code::rest =>
    if found : code/2<pool.size then
      let f:=pool[code/2]
      let b:=code%2==1
      decide (Match r h cur (side b f)) && check pool r h last (side (!b) f) rest
    else false

def Wallet (pool : Array Form) (P : ℕ→Prop) (x : ℕ) : Prop :=
  ∀ i : Fin pool.size, 0<pool[i].a ∧ Q P (value pool[i] x)

private theorem cross {P : ℕ→Prop} {f : Form} {x : ℕ} (b : Bool) (pos : 0<f.a) (ok : Q P (value f x)) :
    P (value (side b f) x) ↔ P (value (side (!b) f) x) :=by
  cases b
  · simpa only [side,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,upper_value pos] using ok
  · simpa only [side,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,upper_value pos] using ok.symm

theorem chain {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {pool : Array Form}
    {r h : ℕ} {f g : Form} {path : List ℕ} (ok : check pool r h g f path=true) (z : ℕ)
    (budget : Wallet pool P (r+2^h*z)) : P (value f (r+2^h*z))↔P (value g (r+2^h*z)) :=by
  induction path generalizing f with
  | nil => exact agree inv (of_decide_eq_true ok) z
  | cons code more ih =>
    by_cases bound : code/2<pool.size
    · simp only [check,dif_pos bound,Bool.and_eq_true,decide_eq_true_eq] at ok
      have funds:=budget ⟨code/2,bound⟩
      exact (agree inv ok.1 z).trans ((cross (code%2==1) funds.1 funds.2).trans (ih ok.2))
    · simp [check,bound] at ok

inductive Tree where
  | done (path : List ℕ)
  | fork (left right : Tree)

def verify (pool : Array Form) (f g : Form) (r h : ℕ) : Tree → Bool
  | .done path => check pool r h g f path
  | .fork l u => verify pool f g r (h+1) l && verify pool f g (r+2^h) (h+1) u

theorem sound {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {pool : Array Form}
    (fund : ∀ x,H x → Wallet pool P x) {f g : Form} {r h : ℕ} {tree : Tree}
    (ok : verify pool f g r h tree=true) :
    Result H (fun z=>P (value f z)) (fun z=>P (value g z)) r (2^h) :=by
  induction tree generalizing r h with
  | done path =>
    intro z hx
    exact chain inv ok z (fund _ hx)
  | fork l u il iu =>
    obtain ⟨ol,ou⟩:=Bool.and_eq_true_iff.mp ok
    apply Row314BinaryJoin.fork
    · simpa only [pow_succ,Nat.mul_comm _ 2] using il ol
    · simpa only [pow_succ,Nat.mul_comm _ 2] using iu ou
#print axioms agree
#print axioms chain
#print axioms sound
end CollatzConjecture.NativeUpperPathAPI
