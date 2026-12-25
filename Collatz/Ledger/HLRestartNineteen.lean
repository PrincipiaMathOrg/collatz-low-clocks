import Collatz.Ledger.HLRestartBlend

/-!
# An explicit variable-word grammar with unrestricted short pauses

At scale 19/9 read any concatenation of the gap words
(21)^p 2 (52)^q followed by 5·7^j or by 31, then by an
arbitrary unit pause. No separation is needed. Unbounded
pauses force arbitrarily long output unit runs followed
by 211, which the input cannot have.
-/

namespace CollatzConjecture.HLRestartNineteen

open HLScopeFilter HLScopeRange HLPriority HLPrimePacket HLGridBound
open HLRestartPads HLRestartMachine HLForcedReset
open HLFlatLevels (Long)

abbrev Q := Fin 8

def lag : Q → ℕ := ![2,1,1,2,1,0,4,2]

def machine : Machine Q where
  denom := 9
  slope := fun _ => 19
  shift := ![1,5,7,5,1,4,1,1]
  rows := ![
    [⟨2,1,1⟩],
    [⟨1,1,2⟩],
    [⟨2,2,1⟩,⟨2,3,3⟩],
    [⟨5,4,4⟩,⟨5,5,0⟩,⟨5,7,6⟩,⟨5,5,7⟩,⟨3,1,5⟩],
    [⟨1,1,4⟩,⟨1,2,0⟩],
    [⟨1,2,4⟩,⟨1,3,0⟩],
    [⟨7,7,6⟩,⟨7,4,4⟩,⟨7,5,0⟩],
    [⟨2,2,3⟩]]

theorem legal : ∀ t : Q, lag t ≤ 7 ∧ |machine.shift t| ≤ 7 ∧
    ∀ a ∈ machine.rows t, a.output ≤ 7 ∧ 0<a.output ∧
      lag a.next + a.input = lag t + a.output ∧
      (2:ℤ)^a.input * machine.shift a.next = 3*machine.shift t+9*2^lag t-19 := by
  decide

theorem clean : ∀ t : Q, ∀ a ∈ machine.rows t, ∀ b ∈ machine.rows a.next,
    ∀ c ∈ machine.rows b.next, a.input=2 → b.input=1 → c.input≠1 := by
  decide

theorem flat : ∀ t : Q, ∀ a ∈ machine.rows t, ∀ b ∈ machine.rows a.next,
    ∀ c ∈ machine.rows b.next, a.input=1 → b.input=1 → c.input=1 → b.output=1 := by
  decide

theorem emit : ∀ t : Q, ∀ a ∈ machine.rows t, ∀ b ∈ machine.rows a.next,
    ∀ c ∈ machine.rows b.next, ∀ d ∈ machine.rows c.next,
      a.input=1 → b.input=1 → 1<c.input → b.output=2 ∧ c.output=1 ∧ d.output=1 := by
  decide

variable {x e f m g : Seq} {q : ℕ → Q} {L : List Test} {K N : ℕ}

theorem run (h : Run machine q e f) :
    Bounded f ∧ Path e f (fun i => lag (q i)) (fun i => machine.shift (q i)) 19 9 0 7 := by
  have t (i : ℕ) := (legal (q i)).2.2 _ (h i)
  refine ⟨⟨7,fun i => (t i).1⟩,by decide,by decide,fun i => (t i).2.1,
    fun i => (legal (q i)).1,fun i => (legal (q i)).2.1,fun i => (t i).2.2.1,?_⟩
  intro i
  simpa only [Nat.cast_ofNat,pow_zero,mul_one] using (t i).2.2.2

theorem bad (h : Run machine q e f) (v : Pad 2 e) : False := by
  obtain ⟨i,_,_,u,t⟩ := v 0
  exact clean _ _ (h (i+0)) _ (h (i+0+1)) _ (h (i+0+2)) u
    (t _ (by omega) (by omega)) (t _ (by omega) (by omega))

theorem pad (h : Run machine q e f) (v : Long e) : Pad 2 f := by
  intro n
  obtain ⟨l,R,a,b,t,u⟩ := v (n+2)
  have p := emit _ _ (h (R-2)) _ (h (R-2+1)) _ (h (R-2+2)) _ (h (R-2+3))
    (t _ (by omega) (by omega)) (t _ (by omega) (by omega))
    (by change 1<e (R-2+2); rwa [Nat.sub_add_cancel (by omega : 2 ≤ R)])
  change f (R-2+1)=2 ∧ f (R-2+2)=1 ∧ f (R-2+3)=1 at p
  refine ⟨R-1-n,by omega,fun j x y => ?_,?_,fun j x y => ?_⟩
  · have z := flat _ _ (h (j-1)) _ (h (j-1+1)) _ (h (j-1+2))
      (t _ (by omega) (by omega)) (t _ (by omega) (by omega)) (t _ (by omega) (by omega))
    change f (j-1+1)=1 at z
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at z
  · rw [show R-1-n+n=R-2+1 by omega]
    exact p.1
  rcases (show j=R-2+2 ∨ j=R-2+3 by omega) with rfl|rfl
  · exact p.2.1
  exact p.2.2

def Block (w : List ℕ) : Prop := Reads machine 0 w 0

theorem no_kept (z : Preferred (test K N 2) L m g) (mem : test K N 2 ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (w : Long e) (c : Concatenation Block e) : False := by
  obtain ⟨q,f,h⟩ := c.run (D:=machine) (t:=0) (fun _ u => u)
  obtain ⟨⟨B,b⟩,p⟩ := run h
  obtain ⟨i,y,s⟩ := HLRestartSmooth.opening p hx esc (q:=1) (t:=2) (by decide) (by simp)
  have path := HLRestartSmooth.tail p i
  obtain ⟨r,u,_,_⟩ := path.visitor (HLScopeCommon.shift hx i)
    (HLScopeCommon.unb_shift hx esc i) (z:=y) s
  exact bad h (required z mem j u ⟨B,fun k => b (i+k)⟩ ((pad h w).tail i))

#print axioms legal
#print axioms clean
#print axioms flat
#print axioms emit
#print axioms run
#print axioms bad
#print axioms pad
#print axioms no_kept

def pairs (a b : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => a :: b :: pairs a b n

def head (p q : ℕ) : List ℕ := 2 :: 1 :: (pairs 2 1 p ++ (2 :: pairs 5 2 q))

theorem heads (p q : ℕ) : Reads machine 0 (head p q) 3 := by
  have t : Reads machine 2 (pairs 2 1 p) 2 := by
    induction p with
    | zero => exact .nil _
    | succ p ih => exact .cons (b:=2) (v:=1) (by decide) (.cons (b:=1) (by decide) ih)
  have u : Reads machine 3 (pairs 5 2 q) 3 := by
    induction q with
    | zero => exact .nil _
    | succ q ih => exact .cons (b:=5) (v:=7) (by decide) (.cons (b:=2) (by decide) ih)
  exact .cons (b:=1) (v:=1) (by decide) (.cons (b:=1) (v:=2) (by decide)
    (t.append (.cons (b:=3) (by decide) u)))

theorem pause (k : ℕ) : Reads machine 4 (List.replicate (k+1) 1) 0 := by
  rw [List.replicate_add]
  exact (Reads.loop (b:=1) (by decide) k).append (.cons (b:=2) (by decide) (.nil _))

theorem sevens (j k : ℕ) : Reads machine 6 (List.replicate (j+1) 7 ++ List.replicate k 1) 0 := by
  rw [List.replicate_add,List.append_assoc]
  apply (Reads.loop (b:=7) (by decide) j).append
  cases k with
  | zero => exact .cons (b:=5) (by decide) (.nil _)
  | succ k => exact .cons (b:=4) (by decide) (pause k)

theorem five (p q j k : ℕ) :
    Block (head p q ++ (5 :: (List.replicate j 7 ++ List.replicate k 1))) := by
  apply (heads p q).append
  cases j with
  | zero =>
    cases k with
    | zero => exact .cons (b:=5) (by decide) (.nil _)
    | succ k => exact .cons (b:=4) (by decide) (pause k)
  | succ j => exact .cons (b:=7) (by decide) (sevens j k)

theorem three (p q k : ℕ) :
    Block (head p q ++ (3 :: 1 :: List.replicate k 1)) := by
  apply (heads p q).append
  apply Reads.cons (b:=1) (v:=5) (by decide)
  cases k with
  | zero => exact .cons (b:=3) (by decide) (.nil _)
  | succ k => exact .cons (b:=2) (by decide) (pause k)

#print axioms five
#print axioms three

end CollatzConjecture.HLRestartNineteen
