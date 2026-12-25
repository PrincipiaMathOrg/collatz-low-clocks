import Collatz.Ledger.HLScopeSmallRoot

/-!
# Crossed rows for arbitrary periodic spacing extras

No residue-class separation is required. The hypothesis on the event
distances prevents a jump across both of the allowed pulse counts.
-/

namespace CollatzConjecture.HLScopeWide

open HLScopeFilter HLPriority HLScopeRange
open HLScopeDichotomy (Window)
open HLScopeHoles (Cross)

variable {x e P X Q : Seq} {m s C d j U H : ℕ}

private theorem cover {Q : Seq} (h : StrictMono Q) (zero : Q 0=0) (i : ℕ) :
    ∃ n, Q n ≤ i ∧ i < Q (n+1) := by
  induction i with
  | zero => exact ⟨0,zero.le,lt_of_le_of_lt (Nat.zero_le (Q 0)) (h (by decide : 0<0+1))⟩
  | succ i ih =>
    obtain ⟨n,p,q⟩ := ih
    by_cases a : i+1 < Q (n+1)
    · exact ⟨n,by omega,a⟩
    have t : Q (n+1) < Q (n+1+1) := h (Nat.lt_succ_self (n+1))
    exact ⟨n+1,by omega,by omega⟩

structure Pulse (e P : Seq) : Prop where
  inc : StrictMono P
  zero : P 0=0
  two : ∀ n, e (P n)=2
  one : ∀ n i, P n < i → i < P (n+1) → e i=1

theorem Pulse.cover (a : Pulse e P) (i : ℕ) : ∃ n, P n ≤ i ∧ i < P (n+1) :=
  HLScopeWide.cover a.inc a.zero i

theorem Pulse.binary (a : Pulse e P) (i : ℕ) : e i=1 ∨ e i=2 := by
  obtain ⟨n,p,q⟩ := a.cover i
  rcases p.eq_or_lt with t|t
  · exact Or.inr (t ▸ a.two n)
  exact Or.inl (a.one n i t q)

theorem Pulse.bounded (a : Pulse e P) : Bounded e :=
  ⟨2,fun i => by have := a.binary i; omega⟩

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

private theorem Pulse.dates (a : Pulse e P) (b : Cross P U H d j) (i : ℕ) :
    date e i+U+d ≤ date e (i+U) ∧
    date e (i+(U+H)) ≤ date e i+(U+H)+(d+j) ∧
    (date e (i+U)=date e i+U+d ∨ date e (i+(U+H))=date e i+(U+H)+(d+j)) := by
  obtain ⟨n,l,r⟩ := a.cover i
  obtain ⟨k,eq,t⟩ := count a (i+U)
  obtain ⟨m,eq',t'⟩ := count a (i+(U+H))
  have p := b.lower n
  have q := b.upper n
  have x := b.upper (n+1)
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

theorem Pulse.window (a : Pulse e P) (b : Cross P U H d j) : Window e U H d j := by
  refine ⟨a.bounded,fun i => (a.dates b i).1,fun i => (a.dates b i).2.1,
    fun i => (a.dates b i).2.2,?_⟩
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

structure Model (e P X Q : Seq) (m s C d j : ℕ) : Prop where
  pm : 0 < m
  ps : 0 < s
  pd : 0 < d
  pj : 0 < j
  odd : ¬ 2*(s*j) ∣ s*d+C
  zero : P 0=0
  grid : ∀ n, P n=s*n+X n
  mono : Monotone X
  two : ∀ n, e (P n)=2
  one : ∀ n i, P n < i → i < P (n+1) → e i=1
  start : Q 0=0
  dist : ∀ i, Q i + j ≤ Q (i+1)
  flat : ∀ i n, Q i < n → n ≤ Q (i+1) → X n=X (Q (i+1))
  jump : ∀ i, X (Q i)+2*s ≤ X (Q (i+1))
  cycle : ∀ i, X (Q (i+m))=X (Q i)+C
  spans : ∀ i, Q (i+m)=Q i+d ∨ Q (i+m)=Q i+(d+j)

theorem Model.strict (c : Model e P X Q m s C d j) : StrictMono P := by
  intro i k h
  rw [c.grid,c.grid]
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h c.ps) (c.mono h.le)

theorem Model.inc (c : Model e P X Q m s C d j) : StrictMono Q := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.dist i
  have := c.pj
  omega

theorem Model.code (c : Model e P X Q m s C d j) : Pulse e P :=
  ⟨c.strict,c.zero,c.two,c.one⟩

theorem Model.width (c : Model e P X Q m s C d j) : 2*s ≤ C := by
  have q := c.cycle 0
  have t := c.jump 0
  have w := c.mono (c.inc.monotone (show 0+1≤0+m by have := c.pm; omega))
  omega

theorem Model.pulse (c : Model e P X Q m s C d j) (i : ℕ) :
    ∃ n, P n ≤ i ∧ i < P (n+1) := cover c.strict c.zero i

theorem Model.event (c : Model e P X Q m s C d j) {n : ℕ} (a : 0 < n) :
    ∃ j, Q j < n ∧ n ≤ Q (j+1) := by
  obtain ⟨j,l,r⟩ := cover c.inc c.start (n-1)
  exact ⟨j,by omega,by omega⟩

theorem Model.binary (c : Model e P X Q m s C d j) (i : ℕ) : e i=1 ∨ e i=2 := by
  obtain ⟨n,p,q⟩ := c.pulse i
  rcases p.eq_or_lt with a|a
  · exact Or.inr (a ▸ c.two n)
  exact Or.inl (c.one n i a q)

theorem Model.bounded (c : Model e P X Q m s C d j) : Bounded e :=
  ⟨2,fun i => by have := c.binary i; omega⟩

theorem Model.lap (c : Model e P X Q m s C d j) (j t : ℕ) :
    X (Q (j+m*t))=X (Q j)+C*t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,c.cycle,ih,Nat.mul_succ,Nat.add_assoc]

theorem Model.either_X (c : Model e P X Q m s C d j) (n : ℕ) :
    X (n+d)=X n+C ∨ X (n+(d+j))=X n+C := by
  rcases eq_or_ne n 0 with h|h
  · subst n
    have t := c.cycle 0
    have v := c.spans 0
    rw [c.start,zero_add] at t
    rw [c.start,zero_add,zero_add,zero_add] at v
    rw [zero_add,zero_add]
    rcases v with b|b
    · left; rwa [b] at t
    right; rwa [b] at t
  obtain ⟨i,l,r⟩ := c.event (Nat.pos_of_ne_zero h)
  have a := c.spans i
  have b := c.spans (i+1)
  have v := c.cycle (i+1)
  rw [show i+1+m=i+m+1 by omega] at b v
  rw [c.flat i n l r,← v]
  rcases lt_or_ge (Q (i+m)) (n+d) with t|t
  · exact Or.inl (c.flat (i+m) _ t (by omega))
  have z := c.dist (i+m)
  exact Or.inr (c.flat (i+m) _ (by omega) (by omega))

theorem Model.bound_X (c : Model e P X Q m s C d j) (n : ℕ) :
    X (n+d) ≤ X n+C ∧ X n+C ≤ X (n+(d+j)) := by
  have := c.mono (show n+d ≤ n+(d+j) by omega)
  have := c.either_X n
  omega

theorem Model.side (c : Model e P X Q m s C d j) (n : ℕ) :
    X (n+1+d)=X (n+1)+C ∨ X (n+(d+j))=X n+C := by
  obtain ⟨i,l,r⟩ := cover c.inc c.start n
  rcases l.eq_or_lt with h|h
  · subst n
    rcases c.spans i with a|a
    · left
      rw [show Q i+1+d=Q (i+m)+1 by omega,
        c.flat (i+m) _ (by omega) (c.inc (Nat.lt_succ_self _)),
        c.flat i _ (by omega) (c.inc (Nat.lt_succ_self _)),
        show i+m+1=i+1+m by omega,c.cycle]
    right
    rw [← a,c.cycle]
  have t : X n = X (n+1) := by rw [c.flat i n h r.le,c.flat i (n+1) (by omega) r]
  have := c.mono (show n+d ≤ n+1+d by omega)
  have := c.bound_X (n+1)
  have := c.either_X n
  omega

theorem Model.cross (c : Model e P X Q m s C d j) : Cross P (s*d+C) (s*j) d j := by
  constructor
  · intro n
    rw [c.grid,c.grid]
    nlinarith only [(c.bound_X n).1]
  · intro n
    rw [c.grid,c.grid]
    nlinarith only [(c.bound_X n).2]
  · intro n
    rw [c.grid,c.grid,c.grid]
    rcases c.either_X n with h|h
    · left; rw [h]; ring
    right; rw [h]; ring
  intro n
  rw [c.grid,c.grid,c.grid,c.grid]
  rcases c.side n with h|h
  · left; rw [h]; ring
  right; rw [h]; ring

theorem Model.window (c : Model e P X Q m s C d j) :
    Window e (s*d+C) (s*j) d j := c.code.window c.cross

theorem Model.repeat_positions (c : Model e P X Q m s C d j)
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
  rw [c.grid,c.grid,c.grid,c.grid]
  nlinarith only [rep n,t]


#print axioms Pulse.window
#print axioms Model.window
#print axioms Model.repeat_positions

end CollatzConjecture.HLScopeWide
