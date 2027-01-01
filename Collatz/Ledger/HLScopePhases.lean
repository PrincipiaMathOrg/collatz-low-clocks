import Collatz.Ledger.HLScopeWindows

/-!
# Periodic variation in the sizes of spacing jumps

P marks the 2s and P n = H n + X n. Q marks the positive jumps of X.
The accumulated jump length over m events is C. The positions advance
by D or D+1, with a fresh choice at each event. A periodic forcing can
distinguish the phases by their residues modulo m.
-/

namespace CollatzConjecture.HLScopePhases

open HLScopeFilter HLPriority HLScopeRange HLScopePeriodic

structure Model (e P X Q : Seq) (m D H C : ℕ) : Prop where
  pm : 0 < m
  pd : 0 < D
  ph : 0 < H
  pc : 0 < C
  small : m ≤ D
  mh : m ∣ H
  mc : m ∣ C
  zero : P 0=0
  grid : ∀ n, P n=H*n+X n
  mono : Monotone X
  two : ∀ n, e (P n)=2
  one : ∀ n i, P n < i → i < P (n+1) → e i=1
  start : Q 0=0
  inc : StrictMono Q
  flat : ∀ j n, Q j < n → n ≤ Q (j+1) → X n=X (Q (j+1))
  jump : ∀ j, X (Q j)<X (Q (j+1))
  cycle : ∀ j, X (Q (j+m))=X (Q j)+C
  spans : ∀ j, Q (j+m)=Q j+D ∨ Q (j+m)=Q j+(D+1)
  sep : ∀ i j, i < j → j < i+m → (P (Q i)+1)%m ≠ (P (Q j)+1)%m

variable {e P X Q : Seq} {m D H C : ℕ} {z : ℝ}

theorem Model.strict (c : Model e P X Q m D H C) : StrictMono P := by
  intro i j h
  rw [c.grid,c.grid]
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h c.ph) (c.mono h.le)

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

theorem Model.pulse (c : Model e P X Q m D H C) (i : ℕ) :
    ∃ n, P n ≤ i ∧ i < P (n+1) := cover c.strict c.zero i

theorem Model.event (c : Model e P X Q m D H C) {n : ℕ} (a : 0 < n) :
    ∃ j, Q j < n ∧ n ≤ Q (j+1) := by
  obtain ⟨j,l,r⟩ := cover c.inc c.start (n-1)
  exact ⟨j,by omega,by omega⟩

theorem Model.binary (c : Model e P X Q m D H C) (i : ℕ) : e i=1 ∨ e i=2 := by
  obtain ⟨n,p,q⟩ := c.pulse i
  rcases p.eq_or_lt with a|a
  · exact Or.inr (a ▸ c.two n)
  exact Or.inl (c.one n i a q)

theorem Model.bounded (c : Model e P X Q m D H C) : Bounded e :=
  ⟨2,fun i => by have := c.binary i; omega⟩

theorem Model.lap (c : Model e P X Q m D H C) (j t : ℕ) :
    X (Q (j+m*t))=X (Q j)+C*t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,c.cycle,ih,Nat.mul_succ,Nat.add_assoc]

theorem Model.residue (c : Model e P X Q m D H C) (n : ℕ) :
    (P n+1)%m=(X n+1)%m := by
  rw [c.grid,Nat.add_assoc,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left c.mh _)]
  simp

theorem Model.interpolate (c : Model e P X Q m D H C) (z : ℝ) (j : ℕ) :
    ∃ g : Data, Period m g ∧ ∀ i, j < i → i ≤ j+m → g (P (Q i)+1)=z^X (Q i) := by
  classical
  let T (v : ℕ) := ∃ i, j < i ∧ i ≤ j+m ∧ (P (Q i)+1)%m=v
  let F (v : ℕ) := if h : T v then z^X (Q h.choose) else 0
  refine ⟨fun n => F (n%m),fun n => by simp,fun i l r => ?_⟩
  have h : T ((P (Q i)+1)%m) := ⟨i,l,r,rfl⟩
  change F ((P (Q i)+1)%m)=_
  unfold F
  rw [dite_eq_left h]
  have t : h.choose=i := by
    obtain ⟨a,b,q⟩ := h.choose_spec
    rcases lt_trichotomy h.choose i with u|u|u
    · exact (c.sep _ _ u (by omega) q).elim
    · exact u
    exact (c.sep _ _ u (by omega) q.symm).elim
  rw [t]

theorem period_eq {g : Data} (p : Period m g)
    {i j : ℕ} (h : i%m=j%m) : g i=g j := by
  have w (k : ℕ) : g k=g (k%m) := by
    have t := p.add (k%m) (m*(k/m)) (dvd_mul_right _ _)
    rwa [Nat.mod_add_div] at t
  rw [w i,w j,h]

theorem Model.arc (c : Model e P X Q m D H C) (j : ℕ) {g : Data}
    (p : Period m g) (values : ∀ i, j < i → i ≤ j+m → g (P (Q i)+1)=z^X (Q i))
    (t n : ℕ) (a : Q (j+m*t)<n) (b : n ≤ Q (j+m*(t+1))) :
    g (P n+1)*z^(C*t)=z^X n := by
  obtain ⟨k,l,r⟩ := c.event (show 0 < n by omega)
  have e := c.flat k n l r
  have lo := c.inc.lt_iff_lt.mp (a.trans_le r)
  have hi := c.inc.lt_iff_lt.mp (l.trans_le b)
  rw [Nat.mul_succ] at hi
  let i := k+1-m*t
  have eq : k+1=i+m*t := by unfold i; omega
  rw [eq,c.lap] at e
  have u : (P n+1)%m=(P (Q i)+1)%m := by
    rw [c.residue,c.residue,e,show X (Q i)+C*t+1=X (Q i)+1+C*t by omega,
      Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left c.mc _)]
    simp
  rw [period_eq p u,values i (by unfold i; omega) (by unfold i; omega),e,pow_add]

theorem Model.either_X (c : Model e P X Q m D H C) (n : ℕ) :
    X (n+D)=X n+C ∨ X (n+D+1)=X n+C := by
  rcases eq_or_ne n 0 with h|h
  · subst n
    have t := c.cycle 0
    have v := c.spans 0
    rw [c.start,zero_add] at t
    rw [c.start,zero_add,zero_add,zero_add] at v
    rw [zero_add]
    rcases v with b|b
    · left; rwa [b] at t
    right; rwa [b] at t
  obtain ⟨j,l,r⟩ := c.event (Nat.pos_of_ne_zero h)
  have a := c.spans j
  have b := c.spans (j+1)
  have v := c.cycle (j+1)
  rw [show j+1+m=j+m+1 by omega] at b v
  rw [c.flat j n l r,← v]
  rcases lt_or_ge (Q (j+m)) (n+D) with t|t
  · exact Or.inl (c.flat (j+m) _ t (by omega))
  have := c.inc (Nat.lt_succ_self (j+m))
  have z : Q (j+m)<Q (j+m+1) := this
  exact Or.inr (c.flat (j+m) _ (by omega) (by omega))

def width (D H C : ℕ) := D*H+C

theorem Model.either (c : Model e P X Q m D H C) (n : ℕ) :
    P (n+D)=P n+width D H C ∨ P (n+D+1)=P n+width D H C+H := by
  rw [c.grid,c.grid,c.grid]
  unfold width
  rcases c.either_X n with h|h
  · left; rw [h]; ring
  right; rw [h]; ring

theorem Model.bound (c : Model e P X Q m D H C) (n : ℕ) :
    P (n+D) ≤ P n+width D H C ∧ P n+width D H C+H ≤ P (n+D+1) := by
  have h : P (n+D)+H ≤ P (n+D+1) := by
    rw [c.grid,c.grid,Nat.mul_succ]
    have : X (n+D) ≤ X (n+D+1) := c.mono (by omega)
    omega
  have := c.either n
  omega

private theorem Model.inside (c : Model e P X Q m D H C) {n : ℕ}
    (h : date e (P n)=P n+n) (i : ℕ) (a : P n < i) (b : i ≤ P (n+1)) :
    date e i=i+(n+1) := by
  induction i,a using Nat.le_induction with
  | base => rw [date,c.two,h]; omega
  | succ i a ih =>
    rw [date,c.one n i a b,ih (by omega)]
    omega

theorem Model.at_two (c : Model e P X Q m D H C) (n : ℕ) :
    date e (P n)=P n+n := by
  induction n with
  | zero => rw [c.zero,date,zero_add]
  | succ n ih => exact c.inside ih _ (c.strict (Nat.lt_succ_self n)) le_rfl

private theorem Model.window (c : Model e P X Q m D H C) (i : ℕ) :
    ∃ n, date e i=i+n ∧ P (n+D-1) < i+width D H C ∧
      i+width D H C+H ≤ P (n+D+1) := by
  obtain ⟨n,p,q⟩ := c.pulse i
  obtain ⟨a,b⟩ := c.bound n
  have := c.pd
  rcases p.eq_or_lt with h|h
  · subst i
    have t : P (n+D-1) < P (n+D) := c.strict (by omega)
    exact ⟨n,c.at_two n,t.trans_le a,b⟩
  have d := (c.bound (n+1)).2
  rw [show n+D=n+1+D-1 by omega] at a
  exact ⟨n+1,c.inside (c.at_two n) i h q.le,by omega,by omega⟩

theorem Model.windows (c : Model e P X Q m D H C) (i : ℕ) :
    date e i+width D H C+D ≤ date e (i+width D H C) ∧
    date e (i+(width D H C+H)) ≤ date e i+(width D H C+H)+(D+1) ∧
    (date e (i+width D H C)=date e i+width D H C+D ∨
     date e (i+(width D H C+H))=date e i+(width D H C+H)+(D+1)) := by
  obtain ⟨n,t,p,q⟩ := c.window i
  have := c.pd
  have before (j : ℕ) (u : i+width D H C ≤ j) (v : j ≤ P (n+D)) :
      date e j=j+(n+D) := by
    have g := c.inside (c.at_two (n+D-1)) j (by omega)
      (by rw [show n+D-1+1=n+D by omega]; exact v)
    omega
  have w (j : ℕ) (u : i+width D H C ≤ j) (v : j ≤ i+width D H C+H) :
      date e j=j+(n+D) ∨ date e j=j+(n+D+1) := by
    rcases le_or_gt j (P (n+D)) with a|a
    · exact Or.inl (before j u a)
    exact Or.inr (c.inside (c.at_two (n+D)) j a (by omega))
  have a := w (i+width D H C) le_rfl (by omega)
  have b := w (i+(width D H C+H)) (by omega) (by omega)
  rcases le_or_gt (i+width D H C) (P (n+D)) with h|h
  · have v := before _ le_rfl h
    omega
  have v := c.inside (c.at_two (n+D)) (i+(width D H C+H)) (by omega) (by omega)
  omega

theorem Model.out (c : Model e P X Q m D H C) (i : ℕ) :
    e i < e (i+width D H C)+e (i+(width D H C+H)) := by
  have := c.binary (i+width D H C)
  have := c.binary (i+(width D H C+H))
  have := c.binary i
  obtain ⟨n,p,q⟩ := c.pulse i
  rcases p.eq_or_lt with h|h
  · rcases c.either n with a|a
    · have v := c.two (n+D)
      rw [a,h] at v
      omega
    have v := c.two (n+D+1)
    rw [a,h,Nat.add_assoc] at v
    omega
  have := c.one n i h q
  omega

#print axioms Model.windows
#print axioms Model.out
#print axioms Model.interpolate
#print axioms Model.arc

end CollatzConjecture.HLScopePhases
