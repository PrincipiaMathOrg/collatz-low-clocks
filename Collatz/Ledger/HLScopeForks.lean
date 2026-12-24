import Collatz.Ledger.HLScopeJoined

/-!
# A reflected supply forces unbounded excess over complexity n

An escaping bounded row has a fork at every length. When there is
only one extra right extension, a fork one step longer joins the two
extensions of the unique special word.
-/

namespace CollatzConjecture.HLScopeClock

open HLPriority HLScopeFilter HLScopeFactors
open HLScopeRange (Bounded)
open HLScopeThin (Supply)
open HLScopeTerminal (Above)

variable {x e f : Seq} {n i j a k N : ℕ}

theorem drop (h : read e (n+1) i=read e (n+1) j) :
    read e n (i+1)=read e n (j+1) := by
  apply agree
  intro t u
  rw [Nat.add_assoc,Nat.add_assoc]
  exact get h _ (by omega)

theorem extend (h : read e n i=read e n j) (q : e (i+n)=e (j+n)) :
    read e (n+1) i=read e (n+1) j := by
  apply agree
  intro t u
  rcases (show t ≤ n by omega).eq_or_lt with p|p
  · subst t
    exact q
  exact get h t p

theorem fork (h : Marks x e) (u : HasUnboundedOrbit (x 0)) (b : Bounded e) (n N : ℕ) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ read e n i=read e n j ∧
      read e (n+1) i ≠ read e (n+1) j := by
  have := finite b n
  obtain ⟨i,j,p,w⟩ := Finite.exists_ne_map_eq_of_infinite (fun t => read e n (N+t))
  by_contra! bad
  have y (t : ℕ) : read e n (N+i+t)=read e n (N+j+t) := by
    induction t with
    | zero => exact w
    | succ t ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc (N+j)]
      exact drop (bad _ _ (by omega) (by omega) ih)
  have eq : N+i=N+j := HLScopeLift.distinct h u (fun t =>
    get (bad _ _ (by omega) (by omega) (y t)) 0 (by omega))
  omega

noncomputable def restrictWord (e : Seq) (n : ℕ) (w : Words e (n+1)) : Words e n :=
  read e n (Classical.choose w.property)

theorem restrict_read (e : Seq) (n i : ℕ) :
    restrictWord e n (read e (n+1) i)=read e n i := by
  let v := read e (n+1) i
  have q : read e (n+1) (Classical.choose v.property)=v :=
    Subtype.ext (Classical.choose_spec v.property)
  exact agree (fun t u => get q t (by omega))

theorem onto (e : Seq) (n : ℕ) : Function.Surjective (restrictWord e n) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨_,restrict_read e n i⟩

theorem clash {A B : Type} [Finite A] [Finite B] (g : A → B)
    (sur : Function.Surjective g) (q : Nat.card A ≤ Nat.card B+1)
    {x y u v : A} (d : x ≠ y) (r : g x=g y) (l : u ≠ v) (p : g u=g v) :
    x=u ∨ x=v := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  let h (a : A) := if a=x then none else some (g a)
  have onto' : Function.Surjective h := by
    rintro (_|b)
    · exact ⟨x,if_pos rfl⟩
    obtain ⟨a,rfl⟩ := sur b
    by_cases s : a=x
    · subst a
      exact ⟨y,by simp [h,d.symm,r]⟩
    exact ⟨a,if_neg s⟩
  have z : Fintype.card A ≤ Fintype.card (Option B) := by
    simpa [Nat.card_eq_fintype_card] using q
  have inj := ((Fintype.bijective_iff_surjective_and_card h).2
    ⟨onto',le_antisymm z (Fintype.card_le_of_surjective h onto')⟩).1
  by_contra! t
  exact l (inj (by simp [h,t.1.symm,t.2.symm,p]))

theorem unique (b : Bounded e) (q : count e (n+1) ≤ count e n+1)
    (r : read e n i=read e n j) (d : read e (n+1) i≠read e (n+1) j)
    (s : read e n a=read e n k) (l : read e (n+1) a≠read e (n+1) k) :
    (read e (n+1) i=read e (n+1) a ∧ read e (n+1) j=read e (n+1) k) ∨
    (read e (n+1) i=read e (n+1) k ∧ read e (n+1) j=read e (n+1) a) := by
  have := finite b n
  have := finite b (n+1)
  have r' : restrictWord e n (read e (n+1) i)=restrictWord e n (read e (n+1) j) := by
    rw [restrict_read,restrict_read,r]
  have s' : restrictWord e n (read e (n+1) a)=restrictWord e n (read e (n+1) k) := by
    rw [restrict_read,restrict_read,s]
  have x := clash _ (onto e n) q d r' l s'
  have y := clash _ (onto e n) q d.symm r'.symm l s'
  rcases x with x|x <;> rcases y with y|y
  · exact (d (x.trans y.symm)).elim
  · exact Or.inl ⟨x,y⟩
  · exact Or.inr ⟨x,y⟩
  exact (d (x.trans y.symm)).elim

theorem joined (h : Marks x e) (u : HasUnboundedOrbit (x 0)) (b : Bounded e)
    (q : count e (n+1) ≤ count e n+1) : Joined e n := by
  intro N
  refine ⟨N,fun i j l r w => ?_⟩
  by_cases d : read e (n+1) i=read e (n+1) j
  · exact Relation.ReflTransGen.single (Or.inl ⟨l,r,d⟩)
  obtain ⟨a,k,s,t,f,p⟩ := fork h u b (n+1) N
  have ne : read e (n+1) (a+1) ≠ read e (n+1) (k+1) := by
    intro g
    apply p
    apply extend f
    rw [show a+(n+1)=a+1+n by omega,show k+(n+1)=k+1+n by omega]
    exact get g _ (by omega)
  rcases unique b q w d (drop f) ne with ⟨g,y⟩|⟨g,y⟩
  · have z : Relation.ReflTransGen (Link e n N) i (a+1) :=
      .single (Or.inl ⟨l,by omega,g⟩)
    exact (z.tail (show Link e n N (a+1) (k+1) from
      Or.inr ⟨a,k,rfl,rfl,s,t,f⟩)).tail (Or.inl ⟨by omega,r,y.symm⟩)
  have z : Relation.ReflTransGen (Link e n N) i (k+1) :=
    .single (Or.inl ⟨l,by omega,g⟩)
  exact (z.tail (show Link e n N (k+1) (a+1) from
    Or.inr ⟨k,a,rfl,rfl,t,s,f.symm⟩)).tail (Or.inl ⟨by omega,r,y.symm⟩)

theorem more (s : Supply e) (v : Above e f) (b : Bounded f) (n : ℕ) :
    ∃ t, n ≤ t ∧ count f t+1 < count f (t+1) := by
  obtain ⟨t,l,d⟩ := disconnected s v b n
  obtain ⟨y,h,u⟩ := v.2
  exact ⟨t,l,lt_of_not_ge (fun q => d (joined h u b q))⟩

theorem grows (h : Marks x e) (u : HasUnboundedOrbit (x 0)) (b : Bounded e) (n : ℕ) :
    count e n < count e (n+1) := by
  classical
  have := finite b n
  have := finite b (n+1)
  letI := Fintype.ofFinite (Words e n)
  letI := Fintype.ofFinite (Words e (n+1))
  by_contra! q
  have le : Fintype.card (Words e (n+1)) ≤ Fintype.card (Words e n) := by
    simpa [count,Nat.card_eq_fintype_card] using q
  have inj := ((Fintype.bijective_iff_surjective_and_card (restrictWord e n)).2
    ⟨onto e n,le_antisymm le (Fintype.card_le_of_surjective _ (onto e n))⟩).1
  obtain ⟨i,j,_,_,w,d⟩ := fork h u b n 0
  exact d (inj (by rw [restrict_read,restrict_read,w]))

theorem grows_add (h : Marks x e) (u : HasUnboundedOrbit (x 0)) (b : Bounded e)
    {i j : ℕ} (l : i ≤ j) : count e i+j ≤ count e j+i := by
  induction j,l using Nat.le_induction with
  | base => exact le_rfl
  | succ j l ih => have := grows h u b j; omega

theorem excess (s : Supply e) (v : Above e f) (b : Bounded f) (C : ℕ) :
    ∃ N, ∀ n, N ≤ n → n+C ≤ count f n := by
  obtain ⟨y,h,u⟩ := v.2
  induction C with
  | zero =>
    refine ⟨0,fun n _ => ?_⟩
    have := grows_add h u b (Nat.zero_le n)
    omega
  | succ C ih =>
    obtain ⟨N,w⟩ := ih
    obtain ⟨t,l,d⟩ := more s v b N
    refine ⟨t+1,fun i p => ?_⟩
    have := grows_add h u b p
    have := w t l
    omega

#print axioms fork
#print axioms joined
#print axioms more
#print axioms grows
#print axioms excess

end CollatzConjecture.HLScopeClock
