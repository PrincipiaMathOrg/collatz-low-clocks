import Collatz.Ledger.HLRestartTies

/-!
# Ties still separated immediately before a large gap

Two consecutive exponents suffice to transfer an upper bound on
the second despite the two affine siblings D(y) and Q(y).
This allows arbitrary ties whose traces have the same local
test at the horizon. No bound on their number is needed.
-/

namespace CollatzConjecture.HLRestartBridge

open Function Erdos1135.Tao HLPhaseBudget

variable {a i j x y z k t B : ℕ} {b : ℤ} {n d : Seq}

def Gate (B x : ℕ) : Prop :=
  syracuseExponent (syracuse x) ≤ B+2 ∧
    (syracuseExponent x=2 → syracuseExponent (syracuse x) ≤ B)

def Conflict (a : ℕ) (b : ℤ) (n : Seq) (i k B : ℕ) : Prop :=
  ∃ x y, Odd x ∧ Visit a (b+i) x (K (n i)) ∧ At a b n i y 0 ∧ x%3 ≠ y%3 ∧
    Gate B (syracuse^[k] x) ∧ ¬ Gate B (syracuse^[k] y)

theorem Conflict.distinct (h : Conflict a b n i k B) :
    ∃ x y, Odd x ∧ Visit a (b+i) x (K (n i)) ∧ At a b n i y 0 ∧ x%3 ≠ y%3 ∧
      syracuse^[k] x ≠ syracuse^[k] y := by
  obtain ⟨x,y,o,v,p,u,g,t⟩ := h
  exact ⟨x,y,o,v,p,u,fun w => t (w ▸ g)⟩

theorem quad (x : ℕ) :
    syracuseExponent (4*x+1)=syracuseExponent x+2 ∧ syracuse (4*x+1)=syracuse x := by
  apply two_pow_mul_odd_cancel (syracuse_odd _) (syracuse_odd _)
  rw [two_pow_syracuseExponent_mul_syracuse,pow_add,mul_right_comm,
    two_pow_syracuseExponent_mul_syracuse]
  ring

theorem double (o : Odd x) :
    syracuseExponent (2*x+1)=1 ∧ syracuse (2*x+1)=3*x+2 := by
  apply two_pow_mul_odd_cancel (syracuse_odd _) (by rw [Nat.odd_iff] at o ⊢; omega)
  rw [two_pow_syracuseExponent_mul_syracuse]
  ring

theorem Gate.quadruple (o : Odd y) (g : Gate B (syracuse^[k] y)) :
    Gate B (syracuse^[k] (4*y+1)) := by
  cases k with
  | zero =>
    have v := syracuseExponent_pos_of_odd o
    simp only [iterate_zero_apply,Gate] at g ⊢
    rw [(quad _).1,(quad _).2]
    exact ⟨g.1,by omega⟩
  | succ k =>
    rw [iterate_succ_apply,(quad _).2,← iterate_succ_apply]
    exact g

theorem Gate.twice (o : Odd y) (w : ∃ t, syracuseExponent (syracuse^[t] y)=2 ∧
    ∀ j, j<t → syracuseExponent (syracuse^[j] y)=1) (g : Gate B (syracuse^[k] y)) :
    Gate B (syracuse^[k] (2*y+1)) := by
  induction k generalizing y with
  | zero =>
    obtain ⟨t,v,u⟩ := w
    simp only [iterate_zero_apply,Gate] at g ⊢
    rw [(double o).1,(double o).2]
    have l := two_pow_syracuseExponent_mul_syracuse y
    cases t with
    | zero =>
      change syracuseExponent y=2 at v
      rw [v] at l
      rw [show 3*y+2=4*syracuse y+1 by norm_num at l; omega,(quad _).1]
      have := g.2 v
      omega
    | succ t =>
      have a : syracuseExponent y=1 := u 0 (by omega)
      rw [a,pow_one] at l
      rw [show 3*y+2=2*syracuse y+1 by omega,(double (syracuse_odd _)).1]
      omega
  | succ k ih =>
    obtain ⟨t,v,u⟩ := w
    rw [iterate_succ_apply] at g ⊢
    rw [(double o).2]
    have l := two_pow_syracuseExponent_mul_syracuse y
    cases t with
    | zero =>
      change syracuseExponent y=2 at v
      rw [v] at l
      rw [show 3*y+2=4*syracuse y+1 by norm_num at l; omega]
      exact g.quadruple (syracuse_odd _)
    | succ t =>
      have a : syracuseExponent y=1 := u 0 (by omega)
      rw [a,pow_one] at l
      rw [show 3*y+2=2*syracuse y+1 by omega]
      exact ih (syracuse_odd _) ⟨t,by rwa [iterate_succ_apply] at v,
        fun j l => by rw [← iterate_succ_apply]; exact u _ (by omega)⟩ g

#print axioms Conflict.distinct
#print axioms quad
#print axioms double
#print axioms Gate.quadruple
#print axioms Gate.twice

theorem ordinary (r : Row a b n d) (p : At a b n (i+1) y 0)
    (o : Odd x) (eq : 3*x+1=2^(d i)*y)
    (h : ¬ Conflict a b n i (k+1) B) (g : Gate B (syracuse^[k] y)) :
    ∃ z, At a b n i z 0 ∧ Gate B (syracuse^[k+1] z) := by
  have q : Visit a ((b+i)+1) y (K (n (i+1))) := by
    rw [add_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_add]
    exact ⟨p.1.phase,by simpa using p.2⟩
  have w : (2:ℝ)^d i * K (n (i+1)) = 3*K (n i) := by
    rw [r.step]
    field_simp
  have v := (Visit.affine r.escape o (r.pos i) eq w).mp q
  have s := (two_pow_mul_odd_cancel (syracuse_odd x) p.1.odd
    ((two_pow_syracuseExponent_mul_syracuse x).trans eq)).2
  have pass : Gate B (syracuse^[k+1] x) := by rwa [iterate_succ_apply,s]
  by_cases f : 3 ∣ x
  · refine ⟨_,r.arrival i,?_⟩
    have := (r.point i).unit
    by_contra bad
    exact h ⟨x,_,o,v,r.arrival i,by omega,pass,bad⟩
  exact ⟨x,⟨⟨o,f,v.1⟩,by simpa using v.2⟩,pass⟩

theorem backward (r : Row a b n d) (p : At a b n (i+1) y 0)
    (h : ¬ Conflict a b n i (k+1) B) (u : ¬ Conflict a b n (i+1) k B)
    (g : Gate B (syracuse^[k] y)) :
    ∃ z, At a b n i z 0 ∧ Gate B (syracuse^[k+1] z) := by
  have w := p.cap r
  have lo := r.pos i
  rcases (show d i=1 ∨ d i=2 ∨ d i=3 by omega) with v|v|v
  · by_cases c : y%3=2
    · exact ordinary r p (x:=(2*y-1)/3) (by rw [Nat.odd_iff]; omega)
        (by rw [v,pow_one]; omega) h g
    obtain ⟨m,_,s⟩ := (r.arrival i).unit_step r v
    refine ⟨_,r.arrival i,?_⟩
    rw [iterate_succ_apply]
    by_contra bad
    exact u ⟨y,_,p.1.odd,⟨p.1.phase,by simpa using p.2⟩,m,by omega,g,bad⟩
  · by_cases c : y%3=1
    · exact ordinary r p (x:=(4*y-1)/3) (by rw [Nat.odd_iff]; omega)
        (by rw [v]; norm_num; omega) h g
    have q := p.cheap r
    have t := p.1.unit
    have y5 : y%9=5 := by
      unfold leastOddUnitParentExponent at q
      split_ifs at q <;> omega
    have s : syracuse ((4*y+1)/3)=2*y+1 := by
      have o : Odd (2*y+1) := by rw [Nat.odd_iff]; omega
      have eq : 3*((4*y+1)/3)+1=2^1*(2*y+1) := by norm_num; omega
      exact (two_pow_mul_odd_cancel (syracuse_odd _) o
        ((two_pow_syracuseExponent_mul_syracuse _).trans eq)).2
    refine ⟨_,(p.five r y5).2 v,?_⟩
    rw [iterate_succ_apply,s]
    exact g.twice p.1.odd (p.twice r (by omega)).1
  have y7 := w.2 v
  have s : syracuse ((8*y+1)/3)=4*y+1 := by
    have o : Odd (4*y+1) := by rw [Nat.odd_iff]; omega
    have eq : 3*((8*y+1)/3)+1=2^1*(4*y+1) := by norm_num; omega
    exact (two_pow_mul_odd_cancel (syracuse_odd _) o
      ((two_pow_syracuseExponent_mul_syracuse _).trans eq)).2
  refine ⟨_,(p.seven r y7).2 v,?_⟩
  rw [iterate_succ_apply,s]
  exact g.quadruple p.1.odd

#print axioms ordinary
#print axioms backward

def surplus (d : Seq) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => surplus d i k+(d (i+k)-1)

theorem surplus_le (r : Row a b n d) (i k : ℕ) : surplus d i k ≤ 2*k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [surplus]
    have := r.three (i+k)
    omega

theorem height (r : Row a b n d) (p : At a b n i y 0) (k : ℕ) :
    ∃ s, At a b n (i+k) (syracuse^[k] y) s ∧ s ≤ surplus d i k := by
  induction k with
  | zero => exact ⟨0,p,le_rfl⟩
  | succ k ih =>
    obtain ⟨s,v,w⟩ := ih
    have l := v.allow r
    have u := syracuseExponent_pos_of_odd v.1.odd
    rw [iterate_succ_apply',←Nat.add_assoc,surplus]
    exact ⟨s+d (i+k)-syracuseExponent (syracuse^[k] y),
      v.move r (syracuse_odd _) (two_pow_syracuseExponent_mul_syracuse _) (by omega),by omega⟩

def cap (d : Seq) (i k : ℕ) : ℕ := surplus d i (k+1)+d (i+k+1)-1

theorem terminal (r : Row a b n d) (p : At a b n i y 0) (k : ℕ) :
    Gate (cap d i k) (syracuse^[k] y) := by
  obtain ⟨s,v,w⟩ := height r p k
  have l := v.allow r
  have u := syracuseExponent_pos_of_odd v.1.odd
  have t := v.move r (syracuse_odd (syracuse^[k] y))
    (two_pow_syracuseExponent_mul_syracuse _)
    (t:=s+d (i+k)-syracuseExponent (syracuse^[k] y)) (by omega)
  have q := t.allow r
  unfold Gate cap
  rw [surplus]
  omega

#print axioms surplus_le
#print axioms height
#print axioms terminal

theorem lift (r : Row a b n d) (k t : ℕ) (u : ∀ j, i ≤ j → j ≤ i+k →
    ¬ Conflict a b n j (i+k+t-j) (cap d (i+k) t)) :
    ∃ x, At a b n i x 0 ∧ Gate (cap d (i+k) t) (syracuse^[k+t] x) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨_,r.arrival i,terminal r (r.arrival i) t⟩
  | succ k ih =>
    have eq : i+1+k=i+k.succ := by omega
    have m := ih (i:=i+1) (fun j l v => by rw [eq]; exact u j (by omega) (by omega))
    rw [eq] at m
    obtain ⟨x,p,g⟩ := m
    have s := u i le_rfl (by omega)
    have h := u (i+1) (by omega) (by omega)
    rw [show i+k.succ+t-i=k+t+1 by omega] at s
    rw [show i+k.succ+t-(i+1)=k+t by omega] at h
    rw [show k.succ+t=k+t+1 by omega]
    exact backward r p s h g

theorem bridge (r : Row a b n d) (p : Point a (b+i) y) :
    ∃ m : ℕ, ∀ k t : ℕ, m ≤ k+t →
      cap d (i+k) t + 2 < syracuseExponent (syracuse^[k+t+1] y) →
      ∃ j, i ≤ j ∧ j ≤ i+k ∧ Conflict a b n j (i+k+t-j) (cap d (i+k) t) := by
  obtain ⟨m,w⟩ := HLRestartTies.common r p
  refine ⟨m,fun k t u g => ?_⟩
  by_contra! bad
  obtain ⟨x,z,v⟩ := lift r k t bad
  rw [iterate_succ_apply',w _ z _ u] at g
  exact (not_lt_of_ge v.1) g

theorem span (r : Row a b n d) (p : Point a (b+i) y) :
    ∃ m : ℕ, ∀ k t : ℕ, m ≤ k+t →
      2*t+6 < syracuseExponent (syracuse^[k+t+1] y) →
      ∃ j, i ≤ j ∧ j ≤ i+k ∧ ∃ x z, Odd x ∧ Visit a (b+j) x (K (n j)) ∧
        At a b n j z 0 ∧ x%3 ≠ z%3 ∧ syracuse^[i+k+t-j] x ≠ syracuse^[i+k+t-j] z := by
  obtain ⟨m,w⟩ := bridge r p
  refine ⟨m,fun k t u g => ?_⟩
  have l : cap d (i+k) t+2 ≤ 2*t+6 := by
    unfold cap
    have a₁ := surplus_le r (i+k) (t+1)
    have a₂ := r.three (i+k+t+1)
    omega
  obtain ⟨j,q,v,h⟩ := w k t u (lt_of_le_of_lt l g)
  exact ⟨j,q,v,h.distinct⟩

#print axioms lift
#print axioms bridge
#print axioms span

end CollatzConjecture.HLRestartBridge
