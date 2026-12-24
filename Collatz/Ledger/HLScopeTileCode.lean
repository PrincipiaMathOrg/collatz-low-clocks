import Collatz.Ledger.HLScopeTile

/-! # An arbitrary short and long reflected event tile -/

namespace CollatzConjecture.HLScopeTile

open HLPriority HLScopeFilter
open HLScopeTwoRoot (F rate)
open HLScopeMirror (Model Cluster stage stage_eq)
open HLScopeField (Light)

variable {x e P X Q L A B R : Seq} {m t b U r C d j p q : ℕ} {z : F} {y : ℝ}

/-- A tile spanning m events is determined by its total duration. -/
def Binary (Q : Seq) (m : ℕ) :=
  ∀ i k, Q (m*i+m)+Q (m*k)=Q (m*k+m)+Q (m*i) →
    ∀ a, a ≤ m → Q (m*i+a)+Q (m*k)=Q (m*k+a)+Q (m*i)

def Short (Q : Seq) (m d i : ℕ) := Q (m*i+m)=Q (m*i)+d

theorem lengths (c : Model e P X Q m r U C d j) (i : ℕ) :
    (Short Q m d i ∧ Q (m*i+m)=Q (m*i)+d) ∨
    (¬ Short Q m d i ∧ Q (m*i+m)=Q (m*i)+(d+j)) := by
  have := c.spans (m*i)
  have := c.pj
  unfold Short
  omega

theorem forbid (c : Model e P X Q m r U C d j)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    {i k} (lt : i < k) (rep : ∀ n, Q (m*i+n)+Q (m*k)=Q (m*k+n)+Q (m*i)) : False := by
  let I := Q (m*i)
  let J := Q (m*k)
  have h (n : ℕ) : P (I+n)+P J=P (J+n)+P I := c.repeat_positions rep n
  have lt : I < J := c.inc (Nat.mul_lt_mul_of_pos_left lt c.pm)
  apply (c.src.inc lt).ne
  apply HLScopeLift.distinct hx u
  intro n
  obtain ⟨k,v,w⟩ := c.src.cover (P I+n)
  have ge : I ≤ k := by
    by_contra! z
    have := c.src.inc.monotone (show k+1 ≤ I by omega)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := h r
  have h1 := h (r+1)
  rw [← Nat.add_assoc I r 1,← Nat.add_assoc J r 1] at h1
  by_cases z : P I+n=P (I+r)
  · rw [z,show P J+n=P (J+r) by omega,c.src.two,c.src.two]
  rw [c.src.one (I+r) (P I+n) (by omega) w,c.src.one (J+r) (P J+n) (by omega) (by omega)]

theorem transition (c : Model e P X Q m r U C d j)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    ∃ i, Q (i+m)=Q i+(d+j) ∧ Q (i+1+m)=Q (i+1)+d := by
  by_contra! bad
  have stat : ∃ a k, ∀ n, a ≤ n → Q (n+m)=Q n+k := by
    by_cases h : ∃ a, Q (a+m)=Q a+(d+j)
    · obtain ⟨a,t⟩ := h
      refine ⟨a,d+j,fun n g => ?_⟩
      induction n,g using Nat.le_induction with
      | base => exact t
      | succ n le ih => exact (c.spans (n+1)).resolve_left (bad n ih)
    exact ⟨0,d,fun n _ => (c.spans n).resolve_right (fun t => h ⟨n,t⟩)⟩
  obtain ⟨a,k,f⟩ := stat
  have p := Nat.le_mul_of_pos_left a c.pm
  apply forbid c hx u (Nat.lt_succ_self a)
  intro n
  have t := f (m*a+n) (by omega)
  have w := f (m*a) p
  rw [Nat.mul_succ,show m*a+m+n=m*a+n+m by omega,t,w]
  omega

theorem caps (c : Model e P X Q m r U C d j)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) : m+j ≤ d ∧ r*j ≤ U := by
  obtain ⟨i,a,b⟩ := transition c hx u
  have w := c.down i a b
  have rise (k t : ℕ) : Q k+t ≤ Q (k+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have t0 := c.inc (Nat.lt_succ_self (k+t))
      rw [Nat.succ_eq_add_one] at t0
      rw [← Nat.add_assoc k t 1]
      omega
  have m0 := c.pm
  have g := rise (i+1) (m-1)
  rw [show i+1+(m-1)=i+m by omega] at g
  have y : m+j ≤ d := by omega
  have v (n : ℕ) : X (Q n) ≤ X (Q 0)+r*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨k,t,_⟩ := c.short n
      unfold HLScopeWide.extra at t
      rw [Nat.mul_succ]
      omega
  have z := c.cycle 0
  rw [Nat.zero_add] at z
  have l := Nat.mul_le_mul_left r y
  rw [Nat.mul_add] at l
  exact ⟨y,by have := v m; have := c.size; omega⟩

theorem fits (c : Model e P X Q m r U C d j)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) : d ≤ U := by
  obtain ⟨i,_,q⟩ := transition c hx u
  have y := c.grid (Q (i+1+m))
  rw [c.cycle,q,Nat.mul_add] at y
  have v := c.grid (Q (i+1))
  have l (t : ℕ) : P (Q (i+1))+t ≤ P (Q (i+1)+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have b := c.src.inc (Nat.lt_succ_self (Q (i+1)+t))
      rw [Nat.succ_eq_add_one] at b
      rw [← Nat.add_assoc (Q (i+1)) t 1]
      omega
  have := c.size
  have := l d
  omega

theorem same (c : Model e P X Q m r U C d j) {i k}
    (h : Short Q m d i ↔ Short Q m d k) :
    Q (m*i+m)+Q (m*k)=Q (m*k+m)+Q (m*i) := by
  rcases lengths c i with ⟨a,t⟩|⟨a,t⟩
  · have := h.mp a
    unfold Short at this
    omega
  have n : ¬Short Q m d k := fun g => a (h.mpr g)
  have := ((lengths c k).resolve_left (fun g => n g.1)).2
  omega

theorem no_repeat (c : Model e P X Q m r U C d j)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (w : Binary Q m)
    {i k} (lt : i < k) (v : ∀ n, Short Q m d (i+n) ↔ Short Q m d (k+n)) : False := by
  have eq (n a : ℕ) (l : a ≤ m) :
      Q (m*(i+n)+a)+Q (m*(k+n))=Q (m*(k+n)+a)+Q (m*(i+n)) := by
    exact w _ _ (same c (v n)) a l
  have start (n : ℕ) : Q (m*(i+n))+Q (m*k)=Q (m*(k+n))+Q (m*i) := by
    induction n with
    | zero => exact Nat.add_comm _ _
    | succ n ih =>
      have t := eq n m le_rfl
      rw [← Nat.add_assoc,← Nat.add_assoc k n 1,Nat.mul_succ,Nat.mul_succ]
      omega
  have rep (n : ℕ) : Q (m*i+n)+Q (m*k)=Q (m*k+n)+Q (m*i) := by
    obtain ⟨s,a,l,rfl⟩ : ∃ s a, a < m ∧ n=m*s+a :=
      ⟨n/m,n%m,Nat.mod_lt _ c.pm,(Nat.div_add_mod n m).symm⟩
    rw [← Nat.add_assoc,← Nat.add_assoc (m*k),← Nat.mul_add,← Nat.mul_add]
    have := eq s a l.le
    have := start s
    omega
  exact forbid c hx u lt rep

theorem pair (c : Model e P X Q m r U C d j)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (w : Binary Q m) :
    ∃ A B : Seq, A m=d ∧ B m=d+j ∧ (∀ k, k < m → B k=A k ∨ B k=A k+j) ∧
      ∀ i, (Short Q m d i ∧ Offset Q A m i) ∨ (¬ Short Q m d i ∧ Offset Q B m i) := by
  obtain ⟨i,h⟩ : ∃ i, ¬(Short Q m d i ↔ Short Q m d (i+1)) := by
    by_contra! bad
    exact no_repeat c hx u w (by decide : 0 < 1) (fun n => by
      rw [Nat.zero_add,Nat.add_comm 1]
      exact bad n)
  let a (i t : ℕ) := Q (m*i+t)-Q (m*i)
  have f (i t) : Q (m*i+t)=Q (m*i)+a i t :=
    (Nat.add_sub_of_le (c.inc.monotone (Nat.le_add_right _ _))).symm
  have z (i k) (same : Short Q m d i ↔ Short Q m d k) : Offset Q (a i) m k := by
    intro t b
    have h := w i k (HLScopeTile.same c same) t b
    have := f i t
    omega
  have h0 := lengths c i
  have h1 := lengths c (i+1)
  have v (t : ℕ) : (a i m=d → a (i+1) t=a i t ∨ a (i+1) t=a i t+j) ∧
      (a i m=d+j → a i t=a (i+1) t ∨ a i t=a (i+1) t+j) := by
    have b := c.spans (m*i+t)
    have g := f (i+1) t
    rw [Nat.mul_succ] at g
    rw [show m*i+t+m=m*i+m+t by omega] at b
    have := f i t
    have := f i m
    omega
  have a0 := f i m
  have a1 := f (i+1) m
  rcases h0 with ⟨r,s⟩|⟨r,s⟩
  · have ne : ¬ Short Q m d (i+1) := fun t => h (iff_of_true r t)
    have := (h1.resolve_left (fun g => ne g.1)).2
    refine ⟨a i,a (i+1),by omega,by omega,fun t _ => (v t).1 (by omega),fun k => ?_⟩
    by_cases g : Short Q m d k
    · exact Or.inl ⟨g,z i k (iff_of_true r g)⟩
    exact Or.inr ⟨g,z (i+1) k (iff_of_false ne g)⟩
  have gt : Short Q m d (i+1) := by by_contra t; exact h (iff_of_false r t)
  have := (h1.resolve_right (fun g => g.1 gt)).2
  refine ⟨a (i+1),a i,by omega,by omega,fun t _ => (v t).2 (by omega),fun k => ?_⟩
  by_cases g : Short Q m d k
  · exact Or.inl ⟨g,z (i+1) k (iff_of_true gt g)⟩
  exact Or.inr ⟨g,z i k (iff_of_false r g)⟩

theorem cluster_binary (c : Cluster e P R A r p q j) : Binary (stage R p) p := by
  intro i k h t l
  rcases l.eq_or_lt with q|q
  · rw [q]
    exact h
  have a (i : ℕ) : stage R p (p*i)=R i := by simpa using stage_eq R c.pp i
  rw [stage_eq R q,stage_eq R q,a,a]
  omega

theorem decode (c : Model e P X Q m r U C d j)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (w : Binary Q m)
    (le : U ≤ b*d) (gt : 2*b < t) (h : HLScopeTwoRoot.Unit t z)
    (rel : Carries z y) (py : 1 < y) (lt : 2 < y^r) : ¬ Light (2*z) e := by
  intro l
  obtain ⟨A,B,a,b',p,q⟩ := pair c hx u w
  obtain ⟨W,f,v⟩ := c.state l h.nz
  obtain ⟨Y,g,s⟩ := normalized f v
  have det := different rel h.nz py lt c.pm c.pj (L:=cumul X Q) c.jump p C d
  have pd := c.pj.trans_le c.small
  have sz : U+r*j+C=r*(d+j) := by
    rw [Nat.mul_add]; have := c.size; omega
  have low := Nat.mul_lt_mul_of_pos_right gt pd
  have aa := small h c.size (show U < t*d by nlinarith)
  have bb := small h sz (show U+r*j < t*(d+j) by
    have t0 := (caps c hx u).2
    nlinarith)
  have nz : rate r z≠0 := div_ne_zero two_ne_zero (pow_ne_zero _ h.nz)
  have ne (d) := mul_ne_zero (pow_ne_zero C h.nz) (pow_ne_zero d nz)
  have fg : (Set.range (fun i => Y (m*i))).Finite :=
    g.subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)
  have e (i) :
      Short Q m d i ∧ Y (m*i)=part z (rate r z) (cumul X Q) A m+
        z^C*rate r z^d*Y (m*(i+1)) ∨
      ¬ Short Q m d i ∧ Y (m*i)=part z (rate r z) (cumul X Q) B m+
        z^C*rate r z^(d+j)*Y (m*(i+1)) := by
    rcases q i with ⟨h,t⟩|⟨h,t⟩
    · exact Or.inl ⟨h,by simpa only [a] using affine c s t⟩
    exact Or.inr ⟨h,by simpa only [b'] using affine c s t⟩
  obtain ⟨i,k,lt,v⟩ := binary (tag:=Short Q m d) (ne d) (ne (d+j)) aa bb det fg e
  exact no_repeat c hx u w lt v

#print axioms transition
#print axioms caps
#print axioms fits
#print axioms pair
#print axioms cluster_binary
#print axioms decode

end CollatzConjecture.HLScopeTile
