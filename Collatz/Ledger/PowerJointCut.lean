import Collatz.Ledger.PowerSquareBoundary

/-!
# Simultaneous cuts for arbitrary finite sets of directed comparisons

A pool of predicates is stable under binary intersection and union.
Adding strict prefixes of unary implications preserves stability.
Every coordinate has its own bound on the first violation, so a
separating rectangle of largest total allowance exists. At this
one rectangle all the input and return implications hold at once.
-/
namespace CollatzConjecture.PowerJointCut
set_option maxHeartbeats 3700000
set_option maxRecDepth 65000

abbrev Pool := (ℕ → Prop) → Prop

structure Stable (H : Pool) : Prop where
  meet : ∀ P Q, H P → H Q → H (fun n => P n ∧ Q n)
  join : ∀ P Q, H P → H Q → H (fun n => P n ∨ Q n)

def Maps (H : Pool) (a y : ℕ) := ∀ P, H P → P a → P y
def Sep (H : Pool) (a y : ℕ) := ∃ P, H P ∧ P a ∧ ¬P y

structure Rule where
  ok : ℕ → Prop
  src : ℕ → ℕ
  dst : ℕ → ℕ

def Rule.prior (r : Rule) (P : ℕ → Prop) (t : ℕ) :=
  ∀ v, v<t → r.ok v → P (r.src v) → P (r.dst v)

def Rule.gap (r : Rule) (P : ℕ → Prop) (v : ℕ) :=
  r.ok v ∧ P (r.src v) ∧ ¬P (r.dst v)

def Rule.Forces (r : Rule) (H : Pool) (y c : ℕ) :=
  ∀ P, H P → ¬P y → ∃ v ≤ c, r.gap P v

structure Ends (H : Pool) (a y : ℕ) (r : Rule) (v : ℕ) : Prop where
  valid : r.ok v
  input : Maps H a (r.src v)
  home : Maps H (r.dst v) y

variable {α : Type} {R : α → Rule} {D : Finset α} {t c : α → ℕ}
  {H : Pool} {a y z v : ℕ} {r : Rule} {P : ℕ → Prop}

theorem Maps.trans (f : Maps H a y) (g : Maps H y z) : Maps H a z :=
  fun P p e => g P p (f P p e)

theorem Maps.blocked (f : Maps H a y) (h : Sep H a y) : False := by
  obtain ⟨P,p,e,w⟩:=h
  exact w (f P p e)

theorem Ends.gap (f : Ends H a y r v) (p : H P) (s : P a) (n : ¬P y) : r.gap P v :=
  ⟨f.valid,f.input P p s,fun j => n (f.home P p j)⟩

theorem ends (g : Stable H) (s : Sep H a y)
    (gap : ∀ P, H P → P a → ¬P y → r.gap P v) : Ends H a y r v := by
  classical
  obtain ⟨Q,q,u,w⟩:=s
  refine ⟨(gap Q q u w).1,?_,?_⟩
  · intro P p h
    exact (gap _ (g.meet P Q p q) ⟨h,u⟩ (fun b => w b.2)).2.1.1
  intro P p h
  by_contra n
  exact (gap _ (g.join P Q p q) (.inr u) (fun b => b.elim n w)).2.2 (.inl h)

def Room (H : Pool) (R : α → Rule) (D : Finset α) (t : α → ℕ) : Pool :=
  fun P => H P ∧ ∀ i ∈ D, (R i).prior P (t i)

theorem Stable.room (g : Stable H) : Stable (Room H R D t) := by
  constructor
  · rintro P Q ⟨p,u⟩ ⟨q,w⟩
    exact ⟨g.meet _ _ p q,fun i d v h e a =>
      ⟨u i d v h e a.1,w i d v h e a.2⟩⟩
  rintro P Q ⟨p,u⟩ ⟨q,w⟩
  exact ⟨g.join _ _ p q,fun i d v h e a =>
    a.imp (u i d v h e) (w i d v h e)⟩

theorem bound (cap : ∀ i ∈ D, (R i).Forces H y (c i))
    (g : Sep (Room H R D t) a y) : ∀ i ∈ D, t i ≤ c i := by
  obtain ⟨P,⟨p,u⟩,_,w⟩:=g
  intro i d
  obtain ⟨v,b,r,h,n⟩:=cap i d P p w
  exact le_of_not_gt fun l => n (u i d v (by omega) r h)

theorem largest (D : Finset α) (g : Sep H a y) (cap : ∀ i ∈ D, (R i).Forces H y (c i)) :
    ∃ t, Sep (Room H R D t) a y ∧
      ∀ u, Sep (Room H R D u) a y → (∑ i ∈ D, u i) ≤ ∑ i ∈ D, t i := by
  classical
  let b:=∑ i ∈ D, c i
  have loss : ∃ n, ∃ t, Sep (Room H R D t) a y ∧ b - (∑ i ∈ D, t i) = n := by
    obtain ⟨P,p,u,w⟩:=g
    exact ⟨_,fun _ => 0,⟨P,⟨p,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩,u,w⟩,rfl⟩
  obtain ⟨t,s,e⟩:=Nat.find_spec loss
  refine ⟨t,s,?_⟩
  intro u h
  have m:=Nat.find_min' loss (m:=b - (∑ i ∈ D, u i)) ⟨u,h,rfl⟩
  have l : (∑ i ∈ D, u i) ≤ b := Finset.sum_le_sum (bound cap h)
  omega

theorem joint (D : Finset α) (h : Stable H) (g : Sep H a y)
    (cap : ∀ i ∈ D, (R i).Forces H y (c i)) :
    ∃ t, Sep (Room H R D t) a y ∧
      ∀ i ∈ D, Ends (Room H R D t) a y (R i) (t i) := by
  classical
  obtain ⟨t,s,m⟩:=largest D g cap
  refine ⟨t,s,?_⟩
  intro i d
  apply ends h.room s
  rintro P ⟨p,q⟩ f n
  by_contra bad
  let u:=fun j => if j=i then t j+1 else t j
  have e : Sep (Room H R D u) a y := by
    refine ⟨P,⟨p,?_⟩,f,n⟩
    intro j j₀ v l r a
    by_cases eq : j=i
    · subst j
      simp only [u,ite_true] at l
      rcases (show v<t i ∨ v=t i by omega) with b|b
      · exact q _ d v b r a
      subst v
      exact Classical.byContradiction fun x => bad ⟨r,a,x⟩
    exact q _ j₀ v (by simpa [u,eq] using l) r a
  apply (not_lt_of_ge (m u e))
  apply Finset.sum_lt_sum
  · intro j _
    unfold u
    split <;> omega
  exact ⟨i,d,by simp [u]⟩

#print axioms Maps.trans
#print axioms Maps.blocked
#print axioms Ends.gap
#print axioms ends
#print axioms Stable.room
#print axioms bound
#print axioms largest
#print axioms joint
end CollatzConjecture.PowerJointCut
