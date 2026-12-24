import Collatz.Ledger.HLAlign

/-!
# A least intercept between large gaps

A packet between two large pauses starts just after the first and ends
just after the second. Its final gap does not enter the intercept. Put
a bound on that integer for some such packet at arbitrarily high levels.
No single grid or finite list of allowed spacings is used.
-/

namespace CollatzConjecture.HLPairMinimum

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLScaleCut HLAlign

variable {x y e f : Seq} {k d i j m n a b : ℕ} {L : List Test}

def Low (e : Seq) (n : ℕ) : Prop :=
  ∀ B, ∃ i d, 0<d ∧ B<e i ∧ B<e (i+d) ∧ offset (drop e (i+1)) d ≤ n

theorem Low.mono (h : Low e n) (le : n ≤ m) : Low e m := by
  intro B
  obtain ⟨i,d,p,q,r,s⟩ := h B
  exact ⟨i,d,p,q,r,s.trans le⟩

theorem Low.tail (h : Low e n) (l : ℕ) : Low (drop e l) n := by
  intro B
  let M := (Finset.range l).sup e
  obtain ⟨i,d,p,q,r,s⟩ := h (max M B)
  have a : l ≤ i := by
    by_contra! t
    have y : e i ≤ M := Finset.le_sup (f:=e) (Finset.mem_range.mpr t)
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
  refine ⟨i,d,p,by rw [drop]; omega,by rw [drop,← Nat.add_assoc]; omega,?_⟩
  rw [drop_add,← Nat.add_assoc]
  exact s

theorem Low.pre (h : Low e n) (l : ℕ) : Low (cons l e) n := by
  intro B
  obtain ⟨i,d,p,q,r,s⟩ := h B
  have a : drop (cons l e) (i+1+1)=drop e (i+1) := by
    funext j
    rw [drop,show i+1+1+j=i+1+j+1 by omega,cons]
    rfl
  exact ⟨i+1,d,p,by rw [cons]; exact q,
    by rw [show i+1+d=i+d+1 by omega,cons]; exact r,by rw [a]; exact s⟩

theorem isolated_before (e : Seq) (d : ℕ)
    (h : ∀ j<d, ¬TallPairs e j) :
    ∃ M, ∀ i j, 0<j → j<d → M<e i → e (i+j) ≤ M := by
  induction d with
  | zero => exact ⟨0,fun _ _ _ v => by omega⟩
  | succ d ih =>
    obtain ⟨M,v⟩ := ih (fun j t => h j (by omega))
    by_cases p : 0<d
    · have t : ¬∀ B, ∃ i, B < e i ∧ B < e (i+d) :=
        fun z => h d (by omega) ⟨p,z⟩
      push Not at t
      obtain ⟨B,w⟩ := t
      refine ⟨max B M,fun i j q r s => ?_⟩
      by_cases a : j=d
      · subst j
        exact (w i (by omega)).trans (le_max_left _ _)
      exact (v i j q (by omega) (by omega)).trans (le_max_right _ _)
    exact ⟨M,fun _ _ _ r => by omega⟩

theorem before_time {M : ℕ} (h : ∀ j, 0<j → j<d → e (i+j)≤M)
    (k : ℕ) (v : k<d) : date (drop e (i+1)) k ≤ k*M := by
  induction k with
  | zero => simp [date]
  | succ k ih =>
    rw [date,Nat.succ_mul]
    refine Nat.add_le_add (ih (by omega)) ?_
    rw [drop,show i+1+k=i+(k+1) by omega]
    exact h (k+1) (by omega) v

theorem low_of_tall (h : ∃ d, TallPairs e d) : ∃ n, Low e n := by
  classical
  obtain ⟨d,eq⟩ : ∃ d, Nat.find h=d+1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.find_spec h).1.ne'
  have p := Nat.find_spec h
  have u (j : ℕ) (q : j<d+1) : ¬TallPairs e j :=
    Nat.find_min h (by omega)
  obtain ⟨M,v⟩ := isolated_before e (d+1) u
  rw [eq] at p
  refine ⟨3*(4^d*2^(d*M))+2^(d*M),fun B => ?_⟩
  obtain ⟨i,q,r⟩ := p.2 (max B M)
  have t := before_time (fun j a b => v i j a b (by omega)) d (by omega)
  have w := Nat.pow_le_pow_right (by decide : 0<2) t
  have z := (offset_bound (drop e (i+1)) d).trans (Nat.mul_le_mul_left _ w)
  refine ⟨i,d+1,by omega,by omega,by omega,?_⟩
  rw [offset]
  omega

#print axioms low_of_tall

def Best (e : Seq) : Prop :=
  ∀ {y f n}, Marks y f → HasUnboundedOrbit (y 0) → Low f n → Low e n

theorem Best.tail (h : Best e) (i : ℕ) : Best (drop e i) :=
  fun u v w => (h u v w).tail i

theorem Best.pre (h : Best e) (j : ℕ) : Best (cons j e) :=
  fun u v w => (h u v w).pre j

def test := HLUnboundedGaps.test Best (fun p i => p.tail i)

theorem stable : Prefix test :=
  HLUnboundedGaps.stable _ _ (fun p j => p.pre j)

theorem accepts : Accepts test := HLUnboundedGaps.accepts _ _

theorem available (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    Available test.holds := by
  classical
  let P (n : ℕ) := ∃ y f, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ Low f n
  by_cases v : ∃ n, P n
  · obtain ⟨y,f,hy,w,t⟩ := Nat.find_spec v
    refine ⟨y,f,hy,w,Or.inr ?_⟩
    intro z g n hz uz r
    exact t.mono (Nat.find_min' v ⟨z,g,hz,uz,r⟩)
  refine ⟨x,e,hx,u,Or.inr ?_⟩
  intro y f n hy w t
  exact absurd ⟨n,y,f,hy,w,t⟩ v

theorem selected (h : Preferred test L x e) (m : test ∈ L)
    (p : keep (tests L) e f) (q : ¬Bounded f) : Best f :=
  (p test (by simp [tests,m]) (h.priority (available h.min.marks h.min.escapes))).resolve_left q

def Improves (e f : Seq) : Prop :=
  ∃ C, ∀ i d, 0<d → C<e i → C<e (i+d) →
    offset (drop f (i+1)) d < offset (drop e (i+1)) d

theorem Low.descend (h : Low e n) (v : Dominated e f) (r : Improves e f) :
    ∃ m<n, Low f m := by
  obtain ⟨C,g⟩ := r
  obtain ⟨i,d,p,q,t,w⟩ := h C
  have a := g i d p q t
  refine ⟨n-1,by omega,fun B => ?_⟩
  obtain ⟨D,l⟩ := v B
  obtain ⟨j,k,s,u,z,o⟩ := h (max C D)
  refine ⟨j,k,s,l j (by omega),l (j+k) (by omega),?_⟩
  have := g j k s (by omega) (by omega)
  omega

theorem Best.blocks (h : Best e) (t : ∃ d, TallPairs e d)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (v : Dominated e f) (r : Improves e f) : False := by
  classical
  have p := low_of_tall t
  obtain ⟨m,w,q⟩ := (Nat.find_spec p).descend v r
  exact Nat.find_min p w (h hy u q)

#print axioms stable
#print axioms accepts
#print axioms available
#print axioms selected
#print axioms Best.blocks

/-- Only dates and mark ratios at the ends of the large gaps are used.
The time shift before any of those contacts can be nonzero. -/
def Contacts (x e y f : Seq) (a b : ℕ) : Prop :=
  ∃ C u v, ∀ i, C<e i →
    date f (i+1)+u=date e (i+1)+v ∧ b*y (i+1)=a*x (i+1)

theorem ratio (hx : Marks x e) (hy : Marks y f)
    (h : b*y 0=a*x 0) (t : date f k=date e k) (q : b*y k=a*x k) :
    Cut e f a b k := by
  refine ⟨t,?_⟩
  have z := congrArg (b*·) (offset_eq hy k)
  have w := congrArg (a*·) (offset_eq hx k)
  simp only [mul_add,mul_left_comm b (2^date e k),mul_left_comm b (3^k),q,h,t] at z
  simp only [mul_add,mul_left_comm a (2^date e k),mul_left_comm a (3^k)] at w
  exact Nat.add_left_cancel (z.symm.trans w)

theorem Contacts.improves (c : Contacts x e y f a b) (lt : a<b)
    (hx : Marks x e) (hy : Marks y f) : Improves e f := by
  obtain ⟨C,u,v,q⟩ := c
  refine ⟨C,fun i d p h w => ?_⟩
  obtain ⟨r,t⟩ := q i h
  obtain ⟨s,g⟩ := q (i+d) w
  rw [show i+d+1=i+1+d by omega,date_add,date_add e] at s
  have k := ratio (a:=a) (b:=b) (k:=d) (HLScopeCommon.shift hx (i+1))
    (HLScopeCommon.shift hy (i+1)) (by simpa using t)
    (by change date (drop f (i+1)) d=date (drop e (i+1)) d; omega)
    (by simpa [show i+d+1=i+1+d by omega] using g)
  exact Cut.strong (e:=drop f (i+1)) (f:=drop e (i+1)) ⟨k.time.symm,k.scale.symm⟩ lt p

theorem Best.no_contacts (q : Best e) (t : ∃ d, TallPairs e d)
    (hx : Marks x e) (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (v : Dominated e f) (lt : a<b) (c : Contacts x e y f a b) : False :=
  q.blocks t hy u v (c.improves lt hx hy)

#print axioms Contacts.improves
#print axioms Best.no_contacts

end CollatzConjecture.HLPairMinimum
