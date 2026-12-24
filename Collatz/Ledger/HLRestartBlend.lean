import Collatz.Ledger.HLRestartTouch

/-!
# Arbitrary mixtures with no minimum separation

At each word W of length n the output replacement V uses n−1
or fewer leading units, has total date one less and satisfies
a·P(W)=b·(3^n+2P(V)). Equal trailing pauses are appended and
the final output digit is incremented, including when the pause
is empty. This supplies a common chart for the whole sequence.
-/

namespace CollatzConjecture.HLRestartBlend

open HLScopeFilter HLScopeRange HLPriority HLGridBound HLPrimePacket
open HLRestartAffine HLRestartPads HLRestartTouch
open HLRestartSpike (Ones)
open HLRestartPalette (Boundaries congruent)

variable {a b H B N K i n p r t : ℕ} {e f w c q x g m s : Seq}
variable {V : ℕ → Seq} {L : List Test}

structure Row (a b H B : ℕ) (e w : Seq) (n p : ℕ) : Prop where
  size : H<n
  pair : Pair a b e w n
  first : Ones w 0 H
  left : Ones e n p
  right : Ones w n p
  bounds : ∀ j<n, 0<w j ∧ w j ≤ B

def Code (a b H B : ℕ) (e : Seq) : Prop :=
  ∃ c q, Boundaries c q ∧ ∀ i, ∃ n w,
    Row a b H B (drop e (c i)) w n (q i) ∧ c (i+1)=c i+(n+q i)

structure Run (a b H B : ℕ) (e f c q s : Seq) (V : ℕ → Seq) : Prop extends Boundaries c q where
  row : ∀ i, Row a b H B (drop e (c i)) (V i) (s i) (q i)
  len : ∀ i, c (i+1)=c i+(s i+q i)
  read : ∀ i j, j<s i+q i → f (c i+j)=bump (V i) (s i+q i) j

theorem assemble (z : Code a b H B e) : ∃ f c q s V, Run a b H B e f c q s V := by
  classical
  obtain ⟨c,q,v,h⟩ := z
  choose s V row len using h
  choose loc l u using v.locate
  let f (j : ℕ) :=
    bump (V (loc j)) (s (loc j)+q (loc j)) (j-c (loc j))
  refine ⟨f,c,q,s,V,v,row,len,fun i j t => ?_⟩
  have lo := l (c i+j)
  have hi := u (c i+j)
  have d := len i
  have eq : loc (c i+j)=i := by
    apply le_antisymm
    · by_contra! b
      have : c (i+1) ≤ c (loc (c i+j)) := v.inc.monotone b
      omega
    by_contra! b
    have : c (loc (c i+j)+1) ≤ c i := v.inc.monotone b
    omega
  simp [f,eq]

theorem Row.bound (v : Row a b H B e w n p) (h : i<n+p) :
    0<bump w (n+p) i ∧ bump w (n+p) i ≤ B+2 := by
  have t : 0<w i ∧ w i ≤ B+1 := by
    by_cases u : i<n
    · have := v.bounds i u
      omega
    rw [v.right i (by omega) h]
    omega
  unfold bump
  split <;> omega

theorem Run.bounds (v : Run a b H B e f c q s V) : (∀ j, 0<f j) ∧ Bounded f := by
  have t (j : ℕ) : 0<f j ∧ f j ≤ B+2 := by
    obtain ⟨i,l,u⟩ := v.toBoundaries.locate j
    rw [v.len] at u
    have g := v.read i (j-c i) (by omega)
    rw [Nat.add_sub_of_le l] at g
    rw [g]
    exact (v.row i).bound (by omega)
  exact ⟨fun j => (t j).1,B+2,fun j => (t j).2⟩

theorem Run.pad (v : Run a b H B e f c q s V) : Pad H f := by
  intro n
  obtain ⟨i,p⟩ := v.long (2*n+1)
  have d := v.len i
  have z := (v.row (i+1)).size
  refine ⟨c (i+1)-1-n,by omega,fun j l t => ?_,?_,fun j l t => ?_⟩
  · have r := v.read i (j-c i) (by omega)
    rw [Nat.add_sub_of_le (by omega : c i ≤ j),bump,ite_eq_right (by omega)] at r
    exact r.trans ((v.row i).right _ (by omega) (by omega))
  · have r := v.read i (s i+q i-1) (by omega)
    rw [bump,ite_eq_left (by omega),(v.row i).right _ (by omega) (by omega)] at r
    rw [show c (i+1)-1-n+n=c i+(s i+q i-1) by omega]
    exact r
  have r := v.read (i+1) (j-c (i+1)) (by omega)
  rw [Nat.add_sub_of_le (by omega : c (i+1) ≤ j),bump,ite_eq_right (by omega)] at r
  exact r.trans ((v.row (i+1)).first _ (by omega) (by omega))

theorem Run.cut (v : Run a b H B e f c q s V) (i : ℕ) : Cut (chart a b) e f (c i) := by
  induction i with
  | zero => rw [v.start]; exact ⟨rfl,by simp [date,HLBlockRestart.offset]⟩
  | succ i ih =>
    rw [v.len]
    apply ih.join
    have u := v.row i
    have t := touch_park u.pair (by have := u.size; omega) u.left u.right
    have z := congruent (e:=drop f (c i)) (v.read i)
    exact ⟨z.1.trans t.time,by rw [z.2]; exact t.scale⟩

theorem necessary (h : Preferred (test K N H) L m g) (mem : test K N H ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (ap : 0<a) (bp : b=2^r*3^t) (code : Code a b H B e) : Pad H e := by
  obtain ⟨f,c,q,s,V,v⟩ := assemble code
  refine HLRestartTouch.cuts h mem j hx esc v.bounds.1 v.bounds.2 v.pad
    (A:=chart a b) ap (r:=r+1) (t:=t) ?_ (fun i => ⟨c i,v.inc.id_le i,v.cut i⟩)
  simp only [chart,bp,pow_succ']
  ring

theorem no_kept (h : Preferred (test K N H) L m g) (mem : test K N H ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (ap : 0<a) (bp : b=2^r*3^t) (code : Code a b H B e)
    (blocked : ¬ Pad H e) : False :=
  blocked (necessary h mem j hx esc ap bp code)

#print axioms assemble
#print axioms Row.bound
#print axioms Run.bounds
#print axioms Run.pad
#print axioms Run.cut
#print axioms necessary
#print axioms no_kept

end CollatzConjecture.HLRestartBlend
