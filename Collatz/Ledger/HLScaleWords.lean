import Collatz.Ledger.HLScaleCut

/-!
# Packet dictionaries with arbitrary changing pauses

A letter consists of a pair of rows of the same width. A nonnegative
pause may be added to the last gap on each side independently at each
occurrence. All finite row checks are separate from the infinite word.
-/

namespace CollatzConjecture.HLScaleWords

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLScaleCut

variable {ι : Type*} {A B : ι → Seq} {s : ℕ → ι} {e f x w : Seq}
variable {k a b C i j : ℕ} {R : Rule}

def word (k : ℕ) (A : ι → Seq) (s : ℕ → ι) (w : Seq) (i : ℕ) :=
  A (s (i/k)) (i%k) + if i%k+1=k then w (i/k) else 0

theorem entry (n : ℕ) (h : j<k) :
    drop (word k A s w) (k*n) j =
      A (s n) j + if j+1=k then w n else 0 := by
  have m : 0<k := by omega
  have d : (k*n+j)/k=n := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ m,Nat.div_eq_of_lt h,zero_add]
  have r : (k*n+j)%k=j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  simp only [drop, word, d, r]

theorem before (n : ℕ) (h : j<k) :
    date (drop (word k A s w) (k*n)) j = date (A (s n)) j ∧
    offset (drop (word k A s w) (k*n)) j = offset (A (s n)) j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    simp only [date,offset,u,v,entry n (show j<k by omega),
      ite_eq_right (show j+1≠k by omega),Nat.add_zero]
    trivial

theorem block (n : ℕ) (h : 0<k) :
    date (drop (word k A s w) (k*n)) k = date (A (s n)) k + w n ∧
    offset (drop (word k A s w) (k*n)) k = offset (A (s n)) k := by
  rcases k with _|k
  · omega
  obtain ⟨u,v⟩ := before (A:=A) (s:=s) (w:=w) n (Nat.lt_succ_self k)
  simp [date,offset,u,v,entry n (Nat.lt_succ_self k),Nat.add_assoc]

def Good (A B : ι → Seq) (a b k C : ℕ) : Prop :=
  ∀ t, (∀ i : Fin k, 0<B t i ∧ (i.val+1<k → B t i ≤ C)) ∧
    date (B t) k = date (A t) k ∧ b*offset (B t) k = a*offset (A t) k

theorem Good.blocks (g : Good A B a b k C) (h : 0<k) :
    Blocks (word k A s w) (word k B s w) a b k := by
  intro n
  obtain ⟨u,v⟩ := block (A:=A) (s:=s) (w:=w) n h
  obtain ⟨r,t⟩ := block (A:=B) (s:=s) (w:=w) n h
  exact ⟨by rw [u,r,(g (s n)).2.1],by rw [v,t,(g (s n)).2.2]⟩

theorem large (u : ¬Bounded w) (h : 0<k) : ¬Bounded (word k A s w) := by
  rintro ⟨b,v⟩
  apply u
  refine ⟨b,fun n => ?_⟩
  have t : drop (word k A s w) (k*n) (k-1) ≤ b := v _
  rw [entry n (show k-1<k by omega),ite_eq_left (show k-1+1=k by omega)] at t
  omega

theorem ends (h : 0<k) (bnd : ∀ t (j : Fin k), j.val+1<k → B t j ≤ C) :
    ∀ i, C < word k B s w i → k ∣ i+1 := by
  intro i m
  have t := Nat.mod_lt i h
  have q : i%k+1=k := by
    by_contra r
    have v := bnd (s (i/k)) ⟨i%k,t⟩ (show i%k+1<k by omega)
    change B (s (i/k)) (i%k) ≤ C at v
    rw [word,ite_eq_right r] at m
    omega
  refine ⟨i/k+1,?_⟩
  rw [Nat.mul_succ]
  have := Nat.mod_add_div i k
  omega

theorem no_mixed (h : Extreme R (word k A s w))
    (hx : Marks x (word k A s w)) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded w) (odd : b.Coprime 2) (lt : b<a) (enter : b ∣ a*x 0)
    (g : Good A B a b k C) (eq : R.width (word k B s w)=R.width (word k A s w))
    (pos : 0<R.width (word k A s w)) (mul : k ∣ R.width (word k A s w)) : False := by
  have p := Nat.pos_of_dvd_of_pos mul pos
  refine no_blocks h hx u (large un p) ?_ odd lt enter (g.blocks p) eq pos mul
    ⟨C, ends p (fun t j => ((g t).1 j).2)⟩
  intro i
  exact Nat.add_pos_left (((g (s (i/k))).1 ⟨i%k,Nat.mod_lt i p⟩).1) _

#print axioms Good.blocks
#print axioms no_mixed

theorem integer (g : Good A B a 1 k C) (lt : 1<a) {L : ℕ}
    (pos : 0<L) (mul : k ∣ L) (h : Extreme (fixed L) (word k A s w))
    (hx : Marks x (word k A s w)) (u : HasUnboundedOrbit (x 0)) (un : ¬Bounded w) :
    False := no_mixed h hx u un (by decide) lt (one_dvd _) g rfl pos mul

#print axioms integer

def row (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

def in5 : Fin 2 → Seq :=
  ![row [1,1,2,1,1,1,1,1,1,5,2],
    row [2,1,1,1,1,1,1,1,1,5,2]]

def out5 : Fin 2 → Seq :=
  ![row [1,4,2,1,1,1,2,1,1,2,1],
    row [3,3,1,1,1,1,2,1,1,2,1]]

set_option maxRecDepth 4096 in
theorem rows5 : Good in5 out5 5 1 11 5 := by
  unfold Good
  decide

#print axioms rows5

def in7 : Fin 1 → Seq :=
  ![row [1,1,1,1,1,1,1,2,2,1,5]]

def out7 : Fin 1 → Seq :=
  ![row [2,1,2,1,3,3,1,1,1,1,1]]

set_option maxRecDepth 4096 in
theorem rows7 : Good in7 out7 7 1 11 5 := by
  unfold Good
  decide

#print axioms rows7

def in11 : Fin 3 → Seq :=
  ![row [1,1,1,1,1,1,1,3,4,1,2],
    row [1,1,1,1,1,1,3,1,4,1,2],
    row [1,1,1,2,1,1,2,1,4,1,2]]

def out11 : Fin 3 → Seq :=
  ![row [5,1,1,2,1,2,1,1,1,1,1],
    row [5,1,2,1,1,1,2,1,1,1,1],
    row [4,3,1,1,1,2,1,1,1,1,1]]

set_option maxRecDepth 4096 in
theorem rows11 : Good in11 out11 11 1 11 5 := by
  unfold Good
  decide

#print axioms rows11

end CollatzConjecture.HLScaleWords
