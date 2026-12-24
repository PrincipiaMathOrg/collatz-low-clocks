import Collatz.Ledger.HLRestartCharge

/-!
# A scale-seven chart language with equal last pulses

The input and output can both end a nonunit cluster with gap 2.
The gain comes from centered divisibility rather than last height.
-/

namespace CollatzConjecture.HLRestartCluster

open HLScopeFilter HLScopeRange HLPriority HLGridBound HLPrimePacket
open HLRestartMachine HLRestartCharge HLForcedReset

abbrev Q := Fin 15

def lag : Q → ℕ := ![2,5,5,5,6,5,2,3,4,5,4,4,5,4,7]

def machine : Machine Q where
  denom := 1
  slope := fun _ => 7
  shift := ![3,3,17,19,41,45,5,3,5,5,3,9,9,13,13]
  rows := ![
    [⟨1,1,0⟩,⟨1,4,1⟩,⟨1,2,7⟩,⟨1,3,10⟩],
    [⟨1,1,2⟩],
    [⟨2,2,3⟩],
    [⟨1,2,4⟩],
    [⟨2,1,5⟩],
    [⟨5,2,6⟩],
    [⟨2,2,0⟩,⟨2,5,1⟩],
    [⟨1,2,8⟩,⟨1,3,9⟩],
    [⟨3,1,0⟩],
    [⟨3,3,9⟩,⟨3,2,8⟩],
    [⟨1,1,11⟩,⟨1,2,12⟩],
    [⟨2,2,11⟩,⟨2,3,12⟩],
    [⟨2,1,13⟩,⟨2,4,14⟩],
    [⟨4,2,0⟩],
    [⟨5,2,8⟩]]

theorem legal : ∀ t : Q, lag t ≤ 45 ∧ |machine.shift t| ≤ 45 ∧
    ∀ a ∈ machine.rows t, a.input ≤ 5 ∧ 0<a.output ∧
      lag a.next + a.input = lag t + a.output ∧
      (2:ℤ)^a.input * machine.shift a.next = 3*machine.shift t+2^lag t-7 := by
  decide

theorem sensor : ∀ t : Q, ∀ a ∈ machine.rows t, ∀ b ∈ machine.rows a.next,
    ∀ c ∈ machine.rows b.next, a.output ≠ 2 → b.output ≠ 2 →
      c.input=1 → b.input=1 := by
  decide

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {e f x g y : Seq} {q : ℕ → Q} {K M : ℕ} {L : List Test}

theorem run (h : Run machine q e f) :
    Bounded e ∧ Path e f (fun i => lag (q i)) (fun i => machine.shift (q i)) 7 1 0 45 := by
  have t (i : ℕ) := (legal (q i)).2.2 _ (h i)
  refine ⟨⟨5,fun i => (t i).1⟩,by decide,by decide,fun i => (t i).2.1,
    fun i => (legal (q i)).1,fun i => (legal (q i)).2.1,fun i => (t i).2.2.1,?_⟩
  intro i
  simpa only [Nat.cast_one, Nat.cast_ofNat,pow_zero,one_mul,mul_one] using (t i).2.2.2

theorem often (h : Run machine q e f) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (w : Rich e) : Often f := by
  intro n
  by_contra! bad
  have back (i : ℕ) (le : n ≤ i) (b : e (i+2)=1) : e (i+1)=1 :=
    sensor _ _ (h i) _ (h (i+1)) _ (h (i+2)) (bad _ le) (bad _ (by omega)) b
  have one (j : ℕ) (t : n+1 ≤ j) : e j=1 := by
    obtain ⟨r,a,b⟩ := w (j+1)
    have ind (k : ℕ) (s : ℕ) (g : n+1 ≤ s) (z : s+k=r) : e s=1 := by
      induction k generalizing s with
      | zero => exact b _ (by omega) (by omega)
      | succ k ih =>
        have l := ih (s+1) (by omega) (by omega)
        have p := back (s-1) (by omega) (by rwa [show s-1+2=s+1 by omega])
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at p
    exact ind (r-j) j t (by omega)
  have := HLScopeLift.distinct hx u (i:=n+1) (j:=n+2)
    (fun k => (one _ (by omega)).trans (one _ (by omega)).symm)
  omega

def Block (w : List ℕ) : Prop := Reads machine 0 w 0

theorem no_kept (h : Preferred (HLRestartDepth.test (l:=7) (by decide) (by decide) K M) L x g)
    (m : HLRestartDepth.test (l:=7) (by decide) (by decide) K M ∈ L)
    (v : keep (tests L) g e) (hx : Marks y e) (u : HasUnboundedOrbit (y 0))
    (w : Charge (7^M) e) (b : Concatenation Block e) : False := by
  obtain ⟨q,f,t⟩ := b.run (D:=machine) (t:=0) (fun _ h => h)
  obtain ⟨bd,p⟩ := run t
  exact no_path (l:=7) (by decide) (by decide) (HLRestartDepth.retained _ _ h m v)
    hx u bd w (often t hx u w.rich) (by decide) (by decide) p
    (q:=1) (t:=0) (by decide) (by simp)

#print axioms legal
#print axioms sensor
#print axioms run
#print axioms often
#print axioms no_kept

theorem unit : Block [1] := .cons (b:=1) (by decide) (.nil _)

theorem threes (n : ℕ) : Block (1 :: 1 :: List.replicate (n+1) 3) := by
  unfold Block
  apply Reads.cons (b:=2) (v:=7) (by decide)
  cases n with
  | zero => exact .cons (b:=2) (v:=8) (by decide) (.cons (b:=1) (by decide) (.nil _))
  | succ n =>
    apply Reads.cons (b:=3) (v:=9) (by decide)
    rw [show n.succ+1=n+2 by omega,List.replicate_add]
    exact (Reads.loop (b:=3) (by decide) n).append
      (.cons (b:=2) (v:=8) (by decide) (.cons (b:=1) (by decide) (.nil _)))

theorem doubles (n : ℕ) :
    Reads machine 0 (1 :: 1 :: List.replicate n 2) 12 := by
  apply Reads.cons (b:=3) (v:=10) (by decide)
  cases n with
  | zero => exact .cons (b:=2) (by decide) (.nil _)
  | succ n =>
    apply Reads.cons (b:=1) (v:=11) (by decide)
    rw [List.replicate_add]
    exact (Reads.loop (b:=2) (by decide) n).append
      (.cons (b:=3) (by decide) (.nil _))

theorem four (n : ℕ) : Block ((1 :: 1 :: List.replicate n 2) ++ [2,4]) :=
  (doubles n).append (.cons (b:=1) (v:=13) (by decide) (.cons (b:=2) (by decide) (.nil _)))

theorem five (n : ℕ) : Block ((1 :: 1 :: List.replicate n 2) ++ [2,5,3]) :=
  (doubles n).append (.cons (b:=4) (v:=14) (by decide)
    (.cons (b:=2) (v:=8) (by decide) (.cons (b:=1) (by decide) (.nil _))))

def cluster : ℕ → List ℕ
  | 0 => [1,2,1,2,5,2]
  | n+1 => [1,2,1,2,5,2] ++ cluster n

theorem clusters (n : ℕ) : Block (1::cluster n) := by
  have last (n : ℕ) : Reads machine 1 (cluster n) 0 := by
    have u : Reads machine 1 [1,2,1,2,5] 6 :=
      .cons (b:=1) (v:=2) (by decide) (.cons (b:=2) (v:=3) (by decide)
        (.cons (b:=2) (v:=4) (by decide) (.cons (b:=1) (v:=5) (by decide)
        (.cons (b:=2) (by decide) (.nil _)))))
    induction n with
    | zero => exact u.append (.cons (b:=2) (by decide) (.nil _))
    | succ n ih => exact u.append (.cons (b:=5) (by decide) ih)
  exact .cons (b:=4) (by decide) (last n)

#print axioms unit
#print axioms threes
#print axioms four
#print axioms five
#print axioms clusters

end CollatzConjecture.HLRestartCluster
