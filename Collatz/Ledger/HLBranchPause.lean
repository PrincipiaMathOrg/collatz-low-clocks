import Collatz.Ledger.HLClippedClock

/-!
# Branching of post-pause marks

At arbitrarily high pauses, k is a branching level if two following
marks agree through k low bits and differ at the next bit. This
property can be read from the gaps alone. Multiplying all sufficiently
high post-pause marks by one odd rational preserves all levels.
-/

namespace CollatzConjecture.HLBranchPause

open HLScopeFilter HLScopeRange HLPriority HLBlockRestart
open HLGridBound HLPrimePacket HLAlign HLForcedReset HLRestartAffine
open HLClippedClock

variable {x y e f s : Seq} {D : ℕ → ℤ} {a b C n k l i j r z : ℕ}

/-- Equality through k binary digits using only the truncated dates. -/
def Shared (k : ℕ) (e f : Seq) : Prop :=
  ∀ i<k, min k (date e i)=min k (date f i)

def Fork (k : ℕ) (e f : Seq) : Prop := Shared k e f ∧ ¬Shared (k+1) e f

theorem shared (hx : Marks x e) (hy : Marks y f) (k : ℕ) :
    Shared k e f ↔ Same k (x 0) (y 0) :=
  ⟨same_of_dates hx hy,fun h i _ => h.date_eq hx hy i⟩

def Branch (e : Seq) (k : ℕ) : Prop :=
  ∀ B, ∃ i j, B<e i ∧ B<e j ∧ Fork k (drop e (i+1)) (drop e (j+1))

theorem fork (hx : Marks x e) (k i j : ℕ) :
    Fork k (drop e (i+1)) (drop e (j+1)) ↔ Split k (x (i+1)) (x (j+1)) := by
  have t (w : ℕ) : Shared w (drop e (i+1)) (drop e (j+1)) ↔
      Same w (x (i+1)) (x (j+1)) :=
    shared (HLScopeCommon.shift hx (i+1)) (HLScopeCommon.shift hx (j+1)) w
  simp only [Fork,t,Split]

theorem Branch.tail (h : Branch e k) (l : ℕ) : Branch (drop e l) k := by
  intro B
  let M := (Finset.range l).sup e
  obtain ⟨i,j,p,q,r⟩ := h (max M B)
  have le (i : ℕ) (v : max M B<e i) : l ≤ i := by
    by_contra! t
    have z : e i ≤ M := Finset.le_sup (f:=e) (Finset.mem_range.mpr t)
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le i p)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le j q)
  refine ⟨i,j,by rw [drop]; omega,by rw [drop]; omega,?_⟩
  rw [drop_add,drop_add,←Nat.add_assoc,←Nat.add_assoc]
  exact r

theorem Branch.pre (h : Branch (drop e l) k) : Branch e k := by
  intro B
  obtain ⟨i,j,p,q,r⟩ := h B
  refine ⟨l+i,l+j,p,q,?_⟩
  rwa [drop_add,drop_add,←Nat.add_assoc,←Nat.add_assoc] at r

structure Ratio (x e y f : Seq) (a b : ℕ) : Prop where
  oa : Odd a
  ob : Odd b
  src : Marks x e
  out : Marks y f
  v : Dominated e f
  w : Dominated f e
  equal : ∃ C, ∀ i, C<e i → b*y (i+1)=a*x (i+1)

theorem Ratio.symm (h : Ratio x e y f a b) : Ratio y f x e b a := by
  obtain ⟨M,u⟩ := h.equal
  obtain ⟨N,r⟩ := h.w M
  exact ⟨h.ob,h.oa,h.out,h.src,h.w,h.v,N,fun i v => (u i (r i v)).symm⟩

theorem Ratio.forward (h : Ratio x e y f a b) (k : ℕ)
    (z : Branch e k) : Branch f k := by
  intro B
  obtain ⟨M,u⟩ := h.equal
  obtain ⟨E,t⟩ := h.v B
  obtain ⟨i,j,p,q,r⟩ := z (max M E)
  refine ⟨i,j,t i (by omega),t j (by omega),(fork h.out k i j).mpr ?_⟩
  obtain ⟨g,n⟩ := (fork h.src k i j).mp r
  have s := u i (by omega)
  have w := u j (by omega)
  constructor
  · apply Same.cancel (a:=b) _ h.ob
    rw [s,w]
    exact g.mul a
  intro m
  have l := m.mul b
  rw [s,w] at l
  exact n (l.cancel h.oa)

theorem Ratio.invariant (h : Ratio x e y f a b) (k : ℕ) : Branch e k ↔ Branch f k :=
  ⟨h.forward k,h.symm.forward k⟩

#print axioms fork
#print axioms Ratio.invariant

/-- An odd ratio carries congruence at a contact exactly into
congruence of the numerator and denominator. -/
theorem same_ratio (x y : ℕ) (ox : Odd x) (ob : Odd b) (eq : b*y=a*x) (k : ℕ) :
    Same k x y ↔ Same k b a := by
  constructor
  · intro p
    have u := p.mul b
    rw [eq,mul_comm b x,mul_comm a x] at u
    exact u.cancel ox
  intro p
  apply Same.cancel (a:=b) _ ob
  rw [eq,mul_comm b x,mul_comm a x]
  exact p.mul x

def Delays (x e y f : Seq) (a b : ℕ) : Prop :=
  ∃ C, ∀ i, C<e i → b*y (i+1)=a*x (i+1) ∧
    ∀ n, date (drop e (i+1)) n ≤ date (drop f (i+1)) n

theorem delays_of_path (h : Path e f s D a b 0 C)
    (hx : Marks x e) (hy : Marks y f)
    (t : ∀ i, At (node a b 0 s D i) (x i) (y i)) :
    Ratio x e y f a b ∧ Delays x e y f a b := by
  have u : Dominated f e := by
    intro B
    refine ⟨B+C,fun i v => ?_⟩
    have := h.clock i
    have := h.lag (i+1)
    omega
  obtain ⟨M,j,k,q⟩ := h.contacts hx hy t
  refine ⟨⟨h.oa,h.ob,hx,hy,h.dom,u,M,fun i p => (q i p).2⟩,
    3*C+b*2^C+a*2^0,?_⟩
  intro i p
  have z := h.zero (p.trans (Nat.lt_two_pow_self (n:=e i)))
  obtain ⟨r,v⟩ := h.reset hx hy (t (i+1)) z
  refine ⟨v,fun n => ?_⟩
  have a₀ := h.total_time (i+1)
  have a₁ := h.total_time (i+1+n)
  rw [date_add,date_add f] at a₁
  omega

theorem shifted_score (hx : Marks x e) (hy : Marks y f)
    (p : Same k (x (i+1)) (y (j+1))) :
    score k (drop e (i+1))=score k (drop f (j+1)) :=
  Same.score_eq p (HLScopeCommon.shift hx (i+1)) (HLScopeCommon.shift hy (j+1))

theorem Delays.gain (d : Delays x e y f a b) (h : Ratio x e y f a b)
    (z : ¬Same k b a) : ∃ C, ∀ i, C<e i →
    score k (drop e (i+1)) < score k (drop f (i+1)) := by
  obtain ⟨C,q⟩ := d
  refine ⟨C,fun i p => ?_⟩
  obtain ⟨u,v⟩ := q i p
  have w := same_ratio _ _ (odd_mark h.src _) h.ob u k
  exact strict (HLScopeCommon.shift h.src (i+1)) (HLScopeCommon.shift h.out (i+1))
    v (fun l => z (w.mp l))

/-- A branching pair would exchange the two residues, while the
score increases on both. This part does not use minimality. -/
theorem no_branch (h : Ratio x e y f a b) (d : Delays x e y f a b)
    (u : Split k b a) : ¬Branch e k := by
  obtain ⟨C,p⟩ := h.equal
  obtain ⟨B,v⟩ := d.gain h u.2
  intro m
  obtain ⟨i,j,q,r,t⟩ := m (max C B)
  have xi : Split k (x (i+1)) (y (i+1)) := by
    rw [Split,same_ratio _ _ (odd_mark h.src _) h.ob (p i (by omega)),
      same_ratio _ _ (odd_mark h.src _) h.ob (p i (by omega))]
    exact u
  have xj : Split k (x (j+1)) (y (j+1)) := by
    rw [Split,same_ratio _ _ (odd_mark h.src _) h.ob (p j (by omega)),
      same_ratio _ _ (odd_mark h.src _) h.ob (p j (by omega))]
    exact u
  have g := (fork h.src k i j).mp t
  have w : Split k (x (j+1)) (x (i+1)) := ⟨g.1.symm,fun n => g.2 n.symm⟩
  have gi := shifted_score h.out h.src (xi.other g)
  have gj := shifted_score h.out h.src (xj.other w)
  have li := v i (by omega)
  have lj := v j (by omega)
  omega

#print axioms delays_of_path
#print axioms Delays.gain
#print axioms no_branch

end CollatzConjecture.HLBranchPause
