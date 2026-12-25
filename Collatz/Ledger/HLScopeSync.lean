import Collatz.Ledger.HLScopeFactorSigned

/-!
# Encoding reflected models with isolated markers

A single binary mark identifies the start of an r-step pulse spacing.
The phase of the next strict jump and the distance to the next pulse
suffice to reconstruct the gap word from the marks.
-/

namespace CollatzConjecture.HLScopeFactors

open HLPriority HLScopeFilter
open HLScopeMirror (Model cover)
open HLScopeWide (extra)
open HLScopeRange (Bounded)

variable {e P X Q : Seq} {m r U C d j n i k t : ℕ}

def Long (P : Seq) (r i : ℕ) := ∃ k, P k=i ∧ P (k+1)=P k+r

noncomputable def flag (P : Seq) (r i : ℕ) : ℕ := by
  classical
  exact if Long P r i then 1 else 0

theorem flagged (P : Seq) (r i : ℕ) : flag P r i=1 ↔ Long P r i := by
  classical
  simp [flag]

theorem bounded_flag (P : Seq) (r : ℕ) : Bounded (flag P r) := by
  refine ⟨1,fun i => ?_⟩
  unfold flag
  split <;> omega

theorem apart (h : StrictMono P) (x : Long P r i) (y : Long P r j) (l : i < j) :
    i+r ≤ j := by
  obtain ⟨k,rfl,a⟩ := x
  obtain ⟨t,rfl,b⟩ := y
  rw [← a]
  exact h.monotone (h.lt_iff_lt.mp l)

theorem flag_code (h : StrictMono P) (s : n ≤ r) (i : ℕ) :
    ∃ k : Fin (n+1), ∀ t, t < n → flag P r (i+t)=(if k.val=t then 1 else 0) := by
  classical
  by_cases v : ∃ t, t < n ∧ Long P r (i+t)
  · obtain ⟨a,l,x⟩ := v
    refine ⟨⟨a,by omega⟩,fun b t => ?_⟩
    have p : Long P r (i+b) ↔ a=b := by
      refine ⟨fun y => ?_,fun e => e ▸ x⟩
      rcases lt_trichotomy a b with w|w|w
      · have := apart h x y (by omega)
        omega
      · exact w
      have := apart h y x (by omega)
      omega
    simp [flag,p]
  refine ⟨⟨n,by omega⟩,fun t l => ?_⟩
  have y : ¬Long P r (i+t) := fun a => v ⟨_,l,a⟩
  simp [flag,y,l.ne']

theorem sparse (h : StrictMono P) (s : n ≤ r) : count (flag P r) n ≤ n+1 := by
  choose q t using flag_code h s
  have e : count (flag P r) n ≤ Nat.card (Fin (n+1)) := by
    apply code q
    intro i j m
    apply agree
    intro k l
    rw [t i k l,t j k l,m]
  simpa using e

def Next (P : Seq) (i k : ℕ) := i ≤ P k ∧ ∀ a, a < k → P a < i

theorem next_exists (h : StrictMono P) (zero : P 0=0) (i : ℕ) : ∃ k, Next P i k := by
  obtain ⟨k,l,r⟩ := cover h zero i
  rcases l.eq_or_lt with t|t
  · subst i
    exact ⟨k,le_rfl,fun _ a => h a⟩
  exact ⟨k+1,r.le,fun _ a => (h.monotone (by omega)).trans_lt t⟩

theorem next_self (h : StrictMono P) (k : ℕ) : Next P (P k+1) (k+1) :=
  ⟨h (Nat.lt_succ_self k),fun _ a => Nat.lt_succ_of_le (h.monotone (by omega))⟩

theorem Next.idle (v : Next P i k) (a : i < P k) : Next P (i+1) k :=
  ⟨a,fun _ l => (v.2 _ l).trans (Nat.lt_succ_self i)⟩

theorem offset (c : Model e P X Q m r U C d j) (v : Next P i k) :
    P k-i ≤ r := by
  cases k with
  | zero => simp [c.src.zero]
  | succ k =>
    have t := c.grid (k+1)
    rw [Nat.mul_succ] at t
    have := c.grid k
    have z : X k ≤ X (k+1) := c.mono (Nat.le_succ k)
    change P (k+1)-i ≤ r
    have := v.2 k (Nat.lt_succ_self k)
    omega

theorem quiet (c : Model e P X Q m r U C d j) (v : Next P i k) (l : i < P k) :
    e i=1 := by
  cases k with
  | zero =>
    rw [c.src.zero] at l
    omega
  | succ k => exact c.src.one k i (v.2 k (Nat.lt_succ_self k)) l

theorem type_of (c : Model e P X Q m r U C d j) (p : Next Q k t) :
    flag P r (P k)=1 ↔ k < Q t := by
  rw [flagged]
  constructor
  · rintro ⟨l,h,q⟩
    have := c.src.inc.injective h
    subst l
    have ne : k≠Q t := by
      intro e
      subst k
      obtain ⟨b,f,g⟩ := c.short t
      have := c.pos t
      omega
    exact lt_of_le_of_ne p.1 ne
  intro v
  obtain ⟨a,l,g⟩ := cover c.inc c.start k
  have y := c.inc.lt_iff_lt.mp (l.trans_lt v)
  exact ⟨k,rfl,c.long (p.2 _ y) g⟩

theorem congr_extra (c : Model e P X Q m r U C d j) {i k : ℕ}
    (h : i%m=k%m) : extra X Q i=extra X Q k := by
  have p (n : ℕ) : extra X Q n=extra X Q (n%m) := by
    have t := c.repeat_extra (n/m) (n%m)
    rw [Nat.div_add_mod] at t
    exact t
  rw [p i,p k,h]

def Aligned (P Q : Seq) (m i b : ℕ) :=
  ∃ k l a t, Next P i k ∧ Next P b l ∧ Next Q k a ∧ Next Q l t ∧
    P k-i=P l-b ∧ a%m=t%m

theorem advance (c : Model e P X Q m r U C d j) {b : ℕ}
    (h : Aligned P Q m i b) (v : flag P r i=flag P r b) :
    e i=e b ∧ Aligned P Q m (i+1) (b+1) := by
  obtain ⟨k,l,a,t,x,y,u,w,f,g⟩ := h
  have xi := x.1
  have yb := y.1
  by_cases s : i=P k
  · have q : b=P l := by omega
    subst i b
    refine ⟨(c.src.two _).trans (c.src.two _).symm,?_⟩
    have p : k < Q a ↔ l < Q t := by rw [← type_of c u,← type_of c w,v]
    by_cases ht : k < Q a
    · have hs := p.mp ht
      have h0 (i : ℕ) (l : Long P r (P i)) : P (i+1)=P i+r := by
        obtain ⟨k,e,q⟩ := l
        rw [c.src.inc.injective e] at q
        exact q
      have l1 := h0 k ((flagged _ _ _).mp ((type_of c u).mpr ht))
      have l2 := h0 l ((flagged _ _ _).mp ((type_of c w).mpr hs))
      exact ⟨k+1,l+1,a,t,next_self c.src.inc _,next_self c.src.inc _,
        u.idle ht,w.idle hs,by omega,g⟩
    have ek := le_antisymm u.1 (le_of_not_gt ht)
    have el := le_antisymm w.1 (le_of_not_gt (mt p.mpr ht))
    subst k l
    obtain ⟨s,b1,b2⟩ := c.short a
    obtain ⟨d,c1,c2⟩ := c.short t
    have := congr_extra c g
    exact ⟨Q a+1,Q t+1,a+1,t+1,next_self c.src.inc _,next_self c.src.inc _,
      next_self c.inc _,next_self c.inc _,by omega,(Nat.ModEq.add_right 1 g)⟩
  have l1 : i < P k := by omega
  have l2 : b < P l := by omega
  exact ⟨(quiet c x l1).trans (quiet c y l2).symm,
    k,l,a,t,x.idle l1,y.idle l2,u,w,by omega,g⟩

theorem sync (c : Model e P X Q m r U C d j) {b : ℕ}
    (h : Aligned P Q m i b) (v : read (flag P r) n i=read (flag P r) n b) :
    read e n i=read e n b := by
  have t (k) (l : k ≤ n) : Aligned P Q m (i+k) (b+k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact (advance c (ih (by omega)) (get v k l)).2
  exact agree (fun k l => (advance c (t k l.le) (get v k l)).1)

theorem bound (c : Model e P X Q m r U C d j) (n : ℕ) :
    count e n ≤ (r+1)*m*count (flag P r) n := by
  choose K pk using next_exists c.src.inc c.src.zero
  choose H ph using next_exists c.inc c.start
  let state (i : ℕ) : Fin (r+1) × Fin m :=
    (⟨_,Nat.lt_succ_of_le (offset c (pk i))⟩,⟨_,Nat.mod_lt (H (K i)) c.pm⟩)
  have := finite (bounded_flag P r) n
  have h : count e n ≤ Nat.card ((Fin (r+1) × Fin m) × Words (flag P r) n) := by
    apply code (fun i => (state i,read (flag P r) n i))
    intro i b a
    have d : state i=state b := congrArg Prod.fst a
    refine sync c ⟨_,_,_,_,pk i,pk b,ph (K i),ph (K b),?_,?_⟩ (congrArg Prod.snd a)
    · exact congrArg (fun x => x.1.val) d
    exact congrArg (fun x => x.2.val) d
  simpa [count,Nat.card_prod] using h

theorem cap (c : Model e P X Q m r U C d j) (h : Hot k e) : r < k*(2*k+1) :=
  lt_of_not_ge (fun g => cold (bounded_flag P r) (bound c) (sparse c.src.inc g) h)

#print axioms sparse
#print axioms advance
#print axioms sync
#print axioms bound
#print axioms cap

end CollatzConjecture.HLScopeFactors
