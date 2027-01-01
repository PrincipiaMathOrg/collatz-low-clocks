import Collatz.Ledger.HLScopeFinite

/-!
# The two relevant window counts on a two-level pulse code

The second pulse code marks long spacings of the first one. For a point
strictly between pulses the needed condition is a *crossed* equality on
the two adjacent pulse rows. Strictness of the flag output supplies it.
-/

namespace CollatzConjecture.HLScopeHoles

open HLScopeFilter HLPriority HLScopeDichotomy HLTwoDistances
open HLScopeBands (flag)

variable {x e P Q : Seq} {s c d j U H : ℕ}

structure Hole (e P Q : Seq) (s c d j : ℕ) : Prop where
  src : Code e P s (s+c)
  sub : Code (flag P (s+c)) Q d (d+j)
  small : j ≤ d

theorem Hole.pc (a : Hole e P Q s c d j) : 0 < c := by have := a.src.lt; omega
theorem Hole.pj (a : Hole e P Q s c d j) : 0 < j := by have := a.sub.lt; omega

structure Cross (P : Seq) (U H d j : ℕ) : Prop where
  lower : ∀ n, P (n+d) ≤ P n+U
  upper : ∀ n, P n+(U+H) ≤ P (n+(d+j))
  either : ∀ n, P (n+d)=P n+U ∨ P (n+(d+j))=P n+(U+H)
  side : ∀ n, P (n+1+d)=P (n+1)+U ∨ P (n+(d+j))=P n+(U+H)

theorem Hole.clock (a : Hole e P Q s c d j) (n : ℕ) :
    P n+c*n=s*n+c*date (flag P (s+c)) n := by
  induction n with
  | zero => simp [date,a.src.zero]
  | succ n ih =>
    rw [date]
    unfold flag at *
    split
    · rename_i t
      nlinarith only [t,ih]
    rename_i t
    have p := (a.src.step n).resolve_right t
    nlinarith only [p,ih]

theorem Hole.either (a : Hole e P Q s c d j) (n : ℕ) :
    P (n+d)=P n+(s*d+c) ∨ P (n+(d+j))=P n+(s*d+c+s*j) := by
  have h := a.sub.either (by have := a.small; omega) n
  have t := a.clock n
  rcases h with p|p
  · right
    have v := a.clock (n+(d+j))
    rw [p] at v
    nlinarith only [t,v]
  left
  have v := a.clock (n+d)
  rw [p] at v
  nlinarith only [t,v]

theorem Hole.lower_upper (a : Hole e P Q s c d j) (n : ℕ) :
    P (n+d) ≤ P n+(s*d+c) ∧ P n+(s*d+c+s*j) ≤ P (n+(d+j)) := by
  have grow (i : ℕ) : P (n+d)+s*i ≤ P (n+(d+i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc d i 1,← Nat.add_assoc n (d+i) 1]
      have := a.src.step (n+(d+i))
      omega
  have := grow j
  have := a.either n
  omega

theorem Hole.cross (a : Hole e P Q s c d j) : Cross P (s*d+c) (s*j) d j := by
  refine ⟨fun n => (a.lower_upper n).1,fun n => (a.lower_upper n).2,a.either,?_⟩
  intro n
  have := a.lower_upper n
  have := a.lower_upper (n+1)
  have := a.either n
  have := a.either (n+1)
  have t := a.sub.out n
  have p := a.src.step n
  have q := a.src.step (n+d)
  have r := a.src.step (n+(d+j))
  rw [show n+d+1=n+1+d by omega] at q
  rw [show n+(d+j)+1=n+1+(d+j) by omega] at r
  unfold flag at t
  rw [show n+d+1=n+1+d by omega,show n+(d+j)+1=n+1+(d+j) by omega] at t
  split_ifs at t <;> omega

private theorem inside (a : Code e P s c) {n : ℕ}
    (h : date e (P n)=P n+n) (i : ℕ) (l : P n < i) (b : i ≤ P (n+1)) :
    date e i=i+(n+1) := by
  induction i,l using Nat.le_induction with
  | base => rw [date,a.two,h]; omega
  | succ i p ih =>
    rw [date,a.one n i p b,ih (by omega)]
    omega

private theorem at_two (a : Code e P s c) (n : ℕ) : date e (P n)=P n+n := by
  induction n with
  | zero => simp [a.zero,date]
  | succ n ih => exact inside a ih _ (a.inc (Nat.lt_succ_self n)) le_rfl

private theorem count (a : Code e P s c) (i : ℕ) :
    ∃ m, date e i=i+m ∧ ∀ k, P k < i ↔ k < m := by
  obtain ⟨n,l,r⟩ := a.cover i
  rcases l.eq_or_lt with h|h
  · subst i
    exact ⟨n,at_two a n,fun _ => a.inc.lt_iff_lt⟩
  refine ⟨n+1,inside a (at_two a n) i h r.le,fun k => ?_⟩
  exact ⟨fun p => a.inc.lt_iff_lt.mp (p.trans r),
    fun p => (a.inc.monotone (show k≤n by omega)).trans_lt h⟩

private theorem Cross.dates (a : Code e P s c) (b : Cross P U H d j) (i : ℕ) :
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

theorem Cross.window (a : Code e P s c) (b : Cross P U H d j) : Window e U H d j := by
  refine ⟨a.bounded,fun i => (b.dates a i).1,fun i => (b.dates a i).2.1,
    fun i => (b.dates a i).2.2,?_⟩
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

theorem Hole.window (a : Hole e P Q s c d j) :
    Window e (s*d+c) (s*j) d j := a.cross.window a.src

#print axioms Hole.either
#print axioms Hole.cross
#print axioms Cross.window
#print axioms Hole.window

end CollatzConjecture.HLScopeHoles
