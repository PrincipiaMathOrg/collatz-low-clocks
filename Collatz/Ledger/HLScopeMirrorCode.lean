import Collatz.Ledger.HLScopeMirror

/-! # Decreasing pulse offsets and the reversed crossing condition -/

namespace CollatzConjecture.HLScopeMirror

open HLScopeFilter HLPriority
open HLScopeWide (Pulse extra gap)

variable {e P X Q : Seq} {m r U C d j H : ℕ}

theorem cover {Q : Seq} (h : StrictMono Q) (zero : Q 0=0) (i : ℕ) :
    ∃ n, Q n ≤ i ∧ i < Q (n+1) := by
  induction i with
  | zero => exact ⟨0,zero.le,lt_of_le_of_lt (Nat.zero_le (Q 0)) (h (by decide : 0<0+1))⟩
  | succ i ih =>
    obtain ⟨n,p,q⟩ := ih
    by_cases a : i+1 < Q (n+1)
    · exact ⟨n,by omega,a⟩
    have t : Q (n+1) < Q (n+1+1) := h (Nat.lt_succ_self (n+1))
    exact ⟨n+1,by omega,by omega⟩

structure Cross (P : Seq) (U H d j : ℕ) : Prop where
  lower : ∀ n, P n+U ≤ P (n+d)
  upper : ∀ n, P (n+(d+j)) ≤ P n+(U+H)
  either : ∀ n, P (n+d)=P n+U ∨ P (n+(d+j))=P n+(U+H)
  side : ∀ n, P (n+d)=P n+U ∨ P (n+1+(d+j))=P (n+1)+(U+H)

private theorem inside (a : Pulse e P) {n : ℕ}
    (h : date e (P n)=P n+n) (i : ℕ) (l : P n < i) (b : i ≤ P (n+1)) :
    date e i=i+(n+1) := by
  induction i,l using Nat.le_induction with
  | base => rw [date,a.two,h]; omega
  | succ i p ih =>
    rw [date,a.one n i p b,ih (by omega)]
    omega

private theorem at_two (a : Pulse e P) (n : ℕ) : date e (P n)=P n+n := by
  induction n with
  | zero => simp [a.zero,date]
  | succ n ih => exact inside a ih _ (a.inc (Nat.lt_succ_self n)) le_rfl

private theorem count (a : Pulse e P) (i : ℕ) :
    ∃ m, date e i=i+m ∧ ∀ k, P k < i ↔ k < m := by
  obtain ⟨n,l,r⟩ := a.cover i
  rcases l.eq_or_lt with h|h
  · subst i
    exact ⟨n,at_two a n,fun _ => a.inc.lt_iff_lt⟩
  refine ⟨n+1,inside a (at_two a n) i h r.le,fun k => ?_⟩
  exact ⟨fun p => a.inc.lt_iff_lt.mp (p.trans r),
    fun p => (a.inc.monotone (show k≤n by omega)).trans_lt h⟩

private theorem dates (a : Pulse e P) (b : Cross P U H d j) (i : ℕ) :
    date e (i+U) ≤ date e i+U+d ∧
    date e i+(U+H)+(d+j) ≤ date e (i+(U+H)) ∧
    (date e (i+U)=date e i+U+d ∨ date e (i+(U+H))=date e i+(U+H)+(d+j)) := by
  obtain ⟨n,l,r⟩ := a.cover i
  obtain ⟨k,eq,t⟩ := count a (i+U)
  obtain ⟨m,eq',t'⟩ := count a (i+(U+H))
  have p := b.lower n
  have q := b.upper n
  have x := b.lower (n+1)
  have h := t (n+d)
  have w := t' (n+(d+j))
  have y := t (n+1+d)
  have z := t' (n+1+(d+j))
  rcases l.eq_or_lt with v|v
  · have e0 := at_two a n
    have k' := t k
    have m' := t' m
    have l1 : P k < P (n+d) ↔ k < n+d := a.inc.lt_iff_lt
    have l2 : P m < P (n+(d+j)) ↔ m < n+(d+j) := a.inc.lt_iff_lt
    have := b.either n
    rw [v] at e0
    omega
  have := inside a (at_two a n) i v r.le
  have := b.side n
  omega

theorem window (a : Pulse e P) (b : Cross P U H d j) : Window e U H d j := by
  refine ⟨a.bounded,fun i => (dates a b i).1,fun i => (dates a b i).2.1,
    fun i => (dates a b i).2.2,?_⟩
  intro i
  have := a.binary (i+U)
  have := a.binary (i+(U+H))
  obtain ⟨n,p,q⟩ := a.cover i
  rcases p.eq_or_lt with h|h
  · have u := a.two n
    rw [h] at u
    rcases b.either n with v|v
    · have t := a.two (n+d)
      rw [v,h] at t
      omega
    have t := a.two (n+(d+j))
    rw [v,h] at t
    omega
  have := a.one n i h q
  omega

structure Model (e P X Q : Seq) (m r U C d j : ℕ) : Prop where
  pm : 0 < m
  pr : 0 < r
  pu : 0 < U
  pj : 0 < j
  small : j ≤ d
  size : U+C=r*d
  src : Pulse e P
  grid : ∀ n, P n+X n=r*n
  mono : Monotone X
  start : Q 0=0
  inc : StrictMono Q
  flat : ∀ i n, Q i < n → n ≤ Q (i+1) → X n=X (Q (i+1))
  jump : ∀ i, X (Q i)<X (Q (i+1))
  cycle : ∀ i, X (Q (i+m))=X (Q i)+C
  spans : ∀ i, Q (i+m)=Q i+d ∨ Q (i+m)=Q i+(d+j)
  down : ∀ i, Q (i+m)=Q i+(d+j) → Q (i+1+m)=Q (i+1)+d → Q (i+m)+j < Q (i+1+m)

theorem Model.pc (c : Model e P X Q m r U C d j) : 0 < C := by
  have t := c.mono (c.inc.monotone (show 0+1≤0+m by have := c.pm; omega))
  rw [c.cycle] at t
  have := c.jump 0
  omega

theorem Model.pos (c : Model e P X Q m r U C d j) (i : ℕ) : 0 < extra X Q i :=
  Nat.sub_pos_of_lt (c.jump i)

theorem Model.event (c : Model e P X Q m r U C d j) {n : ℕ} (a : 0 < n) :
    ∃ i, Q i < n ∧ n ≤ Q (i+1) := by
  obtain ⟨i,l,p⟩ := cover c.inc c.start (n-1)
  exact ⟨i,by omega,by omega⟩

theorem Model.lap (c : Model e P X Q m r U C d j) (i t : ℕ) :
    X (Q (i+m*t))=X (Q i)+C*t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,c.cycle,ih,Nat.mul_succ,Nat.add_assoc]

theorem Model.repeat_extra (c : Model e P X Q m r U C d j) (k i : ℕ) :
    extra X Q (m*k+i)=extra X Q i := by
  unfold extra
  rw [show m*k+i+1=i+1+m*k by omega,Nat.add_comm (m*k) i,c.lap,c.lap]
  omega

theorem Model.gap_eq (c : Model e P X Q m r U C d j) (i : ℕ) :
    Q (i+1)=Q i+gap Q i :=
  (Nat.add_sub_of_le (c.inc (Nat.lt_succ_self i)).le).symm

theorem Model.dist (c : Model e P X Q m r U C d j) (i : ℕ) :
    gap Q i ≤ d+j := by
  have t := c.inc.monotone (show i+1 ≤ i+m by have := c.pm; omega)
  have := c.spans i
  have := c.gap_eq i
  omega

theorem Model.both (c : Model e P X Q m r U C d j) (n : ℕ) :
    (X (n+d)=X n+C ∨ X (n+(d+j))=X n+C) ∧
    (X (n+d)=X n+C ∨ X (n+1+(d+j))=X (n+1)+C) := by
  obtain ⟨i,l,w⟩ := cover c.inc c.start n
  have a := c.spans i
  have b := c.spans (i+1)
  have v := c.cycle (i+1)
  have side := c.down i
  rw [show i+1+m=i+m+1 by omega] at b v side
  rcases l.eq_or_lt with h|h
  · subst n
    rcases a with t|t
    · have q := c.cycle i
      rw [t] at q
      exact ⟨Or.inl q,Or.inl q⟩
    refine ⟨Or.inr (by rw [← t,c.cycle]),Or.inr ?_⟩
    rw [show Q i+1+(d+j)=Q (i+m)+1 by omega,c.flat (i+m) _ (by omega)
      (c.inc (Nat.lt_succ_self _)),c.flat i _ (by omega) w,v]
  rw [c.flat i n h w.le,c.flat i (n+1) (by omega) w,← v]
  rcases lt_or_ge (Q (i+m)) (n+d) with t|t
  · have p := c.flat (i+m) (n+d) t (by omega)
    exact ⟨Or.inl p,Or.inl p⟩
  have y : n+1+(d+j) ≤ Q (i+m+1) := by
    rcases b with s|s
    · have := side (by omega) s
      omega
    omega
  exact ⟨Or.inr (c.flat _ _ (by omega) (by omega)),Or.inr (c.flat _ _ (by omega) y)⟩

theorem Model.cross (c : Model e P X Q m r U C d j) : Cross P U (r*j) d j := by
  have a (n : ℕ) : X (n+d) ≤ X n+C ∧ X n+C ≤ X (n+(d+j)) := by
    have := c.mono (show n+d≤n+(d+j) by omega)
    have := (c.both n).1
    omega
  have b (n : ℕ) (h : X (n+d)=X n+C) : P (n+d)=P n+U := by
    nlinarith only [c.grid (n+d),c.grid n,h,c.size]
  have t (n : ℕ) (h : X (n+(d+j))=X n+C) : P (n+(d+j))=P n+(U+r*j) := by
    nlinarith only [c.grid (n+(d+j)),c.grid n,h,c.size]
  refine ⟨?_,?_,fun n => (c.both n).1.imp (b n) (t n),
    fun n => (c.both n).2.imp (b n) (t (n+1))⟩
  · intro n
    nlinarith only [c.grid (n+d),c.grid n,(a n).1,c.size]
  intro n
  nlinarith only [c.grid (n+(d+j)),c.grid n,(a n).2,c.size]

theorem Model.win (c : Model e P X Q m r U C d j) : Window e U (r*j) d j :=
  window c.src c.cross

theorem Model.repeat_positions (c : Model e P X Q m r U C d j)
    {i j : ℕ} (h : ∀ n, Q (m*i+n)+Q (m*j)=Q (m*j+n)+Q (m*i)) (n : ℕ) :
    P (Q (m*i)+n)+P (Q (m*j))=P (Q (m*j)+n)+P (Q (m*i)) := by
  have rep (k : ℕ) :
      X (Q (m*i)+k)+C*j=X (Q (m*j)+k)+C*i := by
    cases k with
    | zero =>
      have a := c.lap 0 i
      have b := c.lap 0 j
      simp only [Nat.zero_add] at a b
      simp only [Nat.add_zero,a,b]
      omega
    | succ k =>
      obtain ⟨v,a,b⟩ := c.event (show 0 < Q (m*i)+(k+1) by omega)
      have ge : m*i ≤ v := by
        by_contra! bad
        have := c.inc.monotone (show v+1 ≤ m*i by omega)
        omega
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
      have h0 := h r
      have h1 := h (r+1)
      rw [← Nat.add_assoc (m*i) r 1,← Nat.add_assoc (m*j) r 1] at h1
      rw [c.flat (m*i+r) _ a b,c.flat (m*j+r) (Q (m*j)+(k+1)) (by omega) (by omega),
        show m*i+r+1=r+1+m*i by omega,show m*j+r+1=r+1+m*j by omega,
        c.lap,c.lap]
      omega
  have t := rep 0
  simp only [Nat.add_zero] at t
  nlinarith only [rep n,t,c.grid (Q (m*i)+n),c.grid (Q (m*j)+n),c.grid (Q (m*i)),c.grid (Q (m*j))]



#print axioms Model.both
#print axioms Model.win
#print axioms Model.repeat_positions

end CollatzConjecture.HLScopeMirror
