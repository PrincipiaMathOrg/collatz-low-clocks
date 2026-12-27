import Collatz.Ledger.HLScopeTies

/-! # Ordered slopes require disjoint long steps -/

namespace CollatzConjecture.HLScopeTies

open HLPriority

variable {P Q : Seq} {a b A K c d i j n : ℕ}

/-- Each pair of successive slopes is strictly increasing. -/
inductive Levels (G : ℕ → Prop) : ℕ → ℕ → Prop
  | nil (A : ℕ) : Levels G A 0
  | cons {A a n : ℕ} : A < a → G a → Levels G a n → Levels G A (n+1)

def Split (P : Seq) (K b d : ℕ) :=
  ∀ n, P (n+1) ≤ P n+K*b ∨ K*P n+d ≤ K*P (n+1)

def Height (P Q : Seq) (K n : ℕ) := K*(P n+Q n)

theorem earlier (h : Peak P Q a d i) (q : Peak P Q c d j) (g : a < c) : j ≤ i := by
  by_contra! bad
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le bad.le
  have v : 0 < m := by omega
  nlinarith only [h.2.2 j q.1 q.2.1, q.2.2 i h.1 h.2.1, Nat.mul_lt_mul_of_pos_right g v,
    congrArg (fun i => a*i) e, congrArg (fun i => c*i) e]

private theorem short (h : Monotone P) (t : Split P K b d)
    (l : i ≤ j) (g : K*P j < K*P i+d) : P j+K*b*i ≤ P i+K*b*j := by
  induction j,l using Nat.le_induction with
  | base => exact le_rfl
  | succ j le ih =>
    have p := ih (lt_of_le_of_lt (Nat.mul_le_mul_left K (h (Nat.le_succ _))) g)
    have v := Nat.mul_le_mul_left K (h le)
    have := t j
    rw [Nat.mul_succ]
    omega

theorem jump (p : Peak P Q a d i) (q : Peak P Q a d j) (l : i < j)
    (a0 : K*b < a)
    (mp : Monotone P) (mq : Monotone Q) (s : Split P K b d) (t : Split Q K b d) :
    Height P Q K i+d ≤ Height P Q K j := by
  by_contra! low
  have x := Nat.mul_le_mul_left K (mp l.le)
  have y := Nat.mul_le_mul_left K (mq l.le)
  unfold Height at low
  rw [Nat.mul_add,Nat.mul_add] at low
  have g := short mp s l.le (by omega)
  have h := short mq t l.le (by omega)
  have r := q.2.2 i p.1 p.2.1
  have u : top P Q j+K*b*i ≤ top P Q i+K*b*j := by unfold top; omega
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le l.le
  have v : 0 < m := by omega
  nlinarith only [r,u, Nat.mul_lt_mul_of_pos_right a0 v,
    congrArg (fun i => a*i) e, congrArg (fun i => K*b*i) e]

theorem cost (mp : Monotone P) (mq : Monotone Q) (s : Split P K b d)
    (t : Split Q K b d) (l : K*b ≤ A)
    (g : Levels (fun a => Tie P Q a d) A n)
    (c : ℕ) (cap : ∀ {a i}, A < a → Peak P Q a d i → i ≤ c) :
    n*d ≤ Height P Q K c := by
  induction g generalizing c with
  | nil => simp
  | @cons A a n lt p y ih =>
    obtain ⟨i,j,h,q,r⟩ := p
    have v := jump q r h (l.trans_lt lt) mp mq s t
    have x := ih (l.trans lt.le) i (fun z g => earlier q g z)
    have j0 := cap lt r
    have u : Height P Q K j ≤ Height P Q K c :=
      Nat.mul_le_mul_left K (Nat.add_le_add (mp j0) (mq j0))
    rw [Nat.succ_mul]
    omega

theorem budget (v : Growth P b d) (w : Growth Q b d) (pd : 0 < d)
    (p : P 0=0) (q : Q 0=0) (s : Split P K b d) (t : Split Q K b d)
    (l : K*b ≤ A) (g : Levels (fun a => Tie P Q a d) A n) :
    n ≤ 4*K*b := by
  have sum := cost v.1 w.1 s t l g d (fun _ p => p.1)
  have a := v.2 0
  have b := w.2 0
  rw [p,Nat.zero_add,Nat.zero_add] at a
  rw [q,Nat.zero_add,Nat.zero_add] at b
  have bound := Nat.mul_le_mul_left K (Nat.add_le_add a b)
  apply Nat.le_of_mul_le_mul_right _ pd
  exact sum.trans (bound.trans (le_of_eq (by ring)))

#print axioms earlier
#print axioms jump
#print axioms cost
#print axioms budget

end CollatzConjecture.HLScopeTies
