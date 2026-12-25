import Collatz.Ledger.HLScopeLocal

/-!
# Every reflected supply requires arbitrarily large locally readable clocks

The coefficient ratio of the two dates remains bounded. Only the
modulus divided by the maximal upward jump has to become arbitrarily
large. Consequently the finite lookahead for these clocks diverges.
-/

namespace CollatzConjecture.HLScopeClock

open HLPriority HLScopeFilter HLScopeLagScore HLScopeFactors
open HLScopeMirror (Model)
open HLScopeRange (Bounded)
open HLScopeThin (Supply)
open HLScopeTerminal (Above)

variable {x e f P X Q : Seq} {m r U C d j k b D n : ℕ}

def Large (f : Seq) : Prop :=
  ∃ b, ∀ D : ℕ, ∃ m k C, 0 < m ∧ m ≤ k ∧ k ≤ b*m ∧ D*m < C ∧ Clock f m k C

theorem min_price (c : Model e P X Q m r U C d j) : m ≤ m*r-C := by
  have step (i : ℕ) : X (Q i)+i ≤ i*r := by
    induction i with
    | zero => simp [origin c]
    | succ i ih =>
      obtain ⟨g,t,l⟩ := c.short i
      have s : P (Q i)<P (Q i+1) := c.src.inc (Nat.lt_succ_self _)
      unfold HLScopeWide.extra at t
      rw [Nat.succ_mul]
      omega
  have z := c.cycle 0
  rw [Nat.zero_add,origin c] at z
  have := step m
  omega

theorem price (c : Model e P X Q m r U C d j)
    (h : Marks x e) (u : HasUnboundedOrbit (x 0))
    (l : U ≤ b*d) (a : b+D < r) : m*r-C ≤ b*m ∧ D*m < C := by
  have le : m ≤ d := by have := (HLScopeTile.caps c h u).1; omega
  have z := c.size
  have t := Nat.mul_le_mul_left (r-b) le
  rw [Nat.sub_mul,Nat.sub_mul] at t
  have p := Nat.mul_lt_mul_of_pos_right a c.pm
  rw [Nat.add_mul] at p
  rw [Nat.mul_comm m r]
  omega

theorem large (s : Supply e) (v : Above e f) (b : Bounded f) : Large f := by
  obtain ⟨g,r,t,⟨P,X,Q,m,U,C,d,j,c⟩,_⟩ := s v 0
  obtain ⟨x,h,u⟩ := t.2
  have den := c.row.win.strong.lower h (Nat.add_pos_left c.pu _) c.row.win.bounded
  let B := U+r*j
  refine ⟨B,fun D => ?_⟩
  obtain ⟨g',r',t',⟨P',X',Q',m',U',C',d',j',c'⟩,l⟩ := s (v.trans t) (B+D)
  obtain ⟨x',h',u'⟩ := t'.2
  have ly := c'.row.win.weak.ratio (den.retain t'.1)
  have cap : U' ≤ B*d' :=
    (Nat.le_mul_of_pos_left _ (Nat.add_pos_right _ c.pj)).trans ly
  obtain ⟨a,q⟩ := price c' h' u' cap l
  exact ⟨m',_,C',c'.pm,min_price c',a,q,(clock c' h' u').pull (t.trans t').1 b⟩

theorem rise (h : Marks x e) (m k i : ℕ) :
    height e m k (i+1) ≤ height e m k i+m := by
  have p : (1:ℤ) ≤ e i := by exact_mod_cast h.pos i
  unfold height
  rw [date]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left p (Int.natCast_nonneg k)]

theorem rise_from_zero (h : Marks x e) (m k i : ℕ) :
    height e m k i ≤ (m:ℤ)*i := by
  induction i with
  | zero => simp [height,date]
  | succ i ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    exact (rise h m k i).trans (add_le_add_left ih _)

theorem cross (h : Marks x e) (a : High e m k) (p : 0 < m) (N t : ℕ) :
    ∃ i, N ≤ i ∧ (m:ℤ)*(N+t+1:ℕ) ≤ height e m k i ∧
      height e m k i < (m:ℤ)*(N+t+2:ℕ) := by
  let H : ℤ := (m:ℤ)*(N+t+1:ℕ)
  obtain ⟨i,b⟩ := a H
  have w : ∃ i, H ≤ height e m k i := ⟨i,b⟩
  classical
  let l := Nat.find w
  have hi : H ≤ height e m k l := Nat.find_spec w
  have lt : N+t+1 ≤ l := by
    have y := hi.trans (rise_from_zero h _ _ _)
    unfold H at y
    have z : m*(N+t+1) ≤ m*l := by exact_mod_cast y
    exact Nat.le_of_mul_le_mul_left z p
  refine ⟨l,by omega,hi,?_⟩
  have a0 : height e m k (l-1) < H :=
    lt_of_not_ge (Nat.find_min w (show l-1 < l by omega))
  rw [show N+t+2=N+t+1+1 by omega,Nat.cast_add (N+t+1) 1,Nat.cast_one,mul_add,mul_one]
  have y := rise h m k (l-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at y
  exact y.trans_lt (add_lt_add_left a0 _)

theorem cap (h : Marks x e) (b : Bounded e)
    (a : High e m k) (v : Local e m k C n) (p : 0 < m) :
    C < (count e n+1)*m := by
  by_contra! bad
  obtain ⟨N,S⟩ := v
  choose I H low top using cross h a p N
  have diff (u v : ℕ) (z : u < v) (q : v ≤ count e n) :
      read e n (I u) ≠ read e n (I v) := by
    intro r
    have l : height e m k (I u)<height e m k (I v) :=
      (top u).trans_le ((mul_le_mul_of_nonneg_left
        (show ((N+u+2:ℕ):ℤ) ≤ (N+v+1:ℕ) by omega) (Int.natCast_nonneg m)).trans (low v))
    have s := S _ _ (H v) (H u) r.symm
    have w := Int.le_of_dvd (sub_pos.mpr l) s
    have bound : ((v+1:ℕ):ℤ)*m ≤ (C:ℤ) := by
      exact_mod_cast (Nat.mul_le_mul_right m (Nat.succ_le_succ q)).trans bad
    have d := low u
    have t := top v
    push_cast at d t bound
    nlinarith only [d,t,w,bound,mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg u)]
  have := finite b n
  have inj : Function.Injective (fun i : Fin (count e n+1) => read e n (I i.val)) := by
    intro i j c
    rcases lt_trichotomy i.val j.val with t|t|t
    · exact (diff _ _ t (Nat.le_of_lt_succ j.isLt) c).elim
    · exact Fin.ext t
    exact (diff _ _ t (Nat.le_of_lt_succ i.isLt) c.symm).elim
  have y : count e n+1 ≤ count e n := by simpa [count] using Nat.card_le_card_of_injective _ inj
  omega

#print axioms price
#print axioms large
#print axioms cross
#print axioms cap

end CollatzConjecture.HLScopeClock
