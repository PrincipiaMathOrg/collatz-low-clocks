import Collatz.Ledger.HLScopeRatio

/-! # Inverse discount at any positive shortcut cutoff -/

namespace CollatzConjecture.HLRatio

open Function Erdos1135.Tao HLPhaseBudget

variable {a x y z c v p q r h e j : ℕ} {b : ℤ}

theorem parent_path (o : Odd v) (dv : ¬ 3 ∣ v) (j : ℕ) :
    ∃ w r : ℕ, Odd w ∧ ¬3 ∣ w ∧ shortcutStep^[r] w=v ∧
      shortcutOddCount r w=j ∧ 3^j*w ≤ 2^r*v := by
  induction j generalizing v with
  | zero => exact ⟨v,0,o,dv,rfl,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨u,g,s,t,_⟩ := exists_syracuse_odd_unit_parent_least_exponent o dv
    obtain ⟨w,r,ow,dw,m,n,k⟩ := ih g s
    have l := two_pow_syracuseExponent_mul_syracuse u
    rw [t] at l
    obtain ⟨f,b⟩ := shortcut_syracuse_return g
    refine ⟨w,r+syracuseExponent u,ow,dw,?_,?_,?_⟩
    · rw [Nat.add_comm,iterate_add_apply,m,f,t]
    · rw [shortcutOddCount_add,m,n,b]
    rw [pow_succ,pow_add]
    nlinarith only [Nat.mul_le_mul_left 3 k,
      Nat.mul_le_mul_left (2^r) (show 3*u ≤ 2^syracuseExponent u*v by omega)]

/-- Every positive-depth meeting has to beat an inverse unit parent
even when the common endpoint is still even. -/
theorem Best.discount (s : Best a b y) (u : HasUnboundedOrbit a)
    (hit : shortcutStep^[p] y=z) (depth : 0 < shortcutOddCount p y)
    (o : Odd v) (dv : ¬ 3 ∣ v) (pe : 0 < e) (back : 3*v+1=2^e*z) :
    2^e*3^shortcutOddCount p y*y+2^p ≤ 2^e*2^p*z := by
  obtain ⟨k,t⟩ := Nat.exists_eq_succ_of_ne_zero depth.ne'
  obtain ⟨w,r,ow,dw,m,n,k0⟩ := parent_path o dv k
  obtain ⟨g,l⟩ := shortcut_odd_return_of_affine o pe back
  have v0 := s.meeting (r:=r+e) (p:=p) u ow dw
    (by rw [Nat.add_comm,iterate_add_apply,m,g,hit])
    (by rw [shortcutOddCount_add,m,l,n,t])
  rw [pow_add] at v0
  rw [t,pow_succ]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^r)
  nlinarith only [Nat.mul_le_mul_left (3^k*3) v0,
    Nat.mul_le_mul_left (2^p*3) k0,congrArg (fun n => 2^r*2^p*n) back]

theorem half_cut (h z : ℕ) :
    shortcutStep^[h] (2^h*z)=z ∧ shortcutOddCount h (2^h*z)=0 := by
  have zero (k : ℕ) : shortcutStep^[k] 0=0 ∧ shortcutOddCount k 0=0 := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      rw [iterate_succ_apply,shortcutOddCount,show shortcutStep 0=0 by decide]
      simp [ih.1,ih.2]
  have m := shortcutIterate_add_pow h 0 z
  have n := shortcutOddCount_add_pow h 0 z
  simp only [Nat.zero_add,shortcutSlope_eq_three_pow,(zero h).1,(zero h).2,
    pow_zero,one_mul] at m n
  exact ⟨m,n⟩

theorem residual_cut (start : y=3*2^q*x+c) :
    shortcutStep^[q] y=3^(shortcutOddCount q c+1)*x+shortcutStep^[q] c ∧
      shortcutOddCount q y=shortcutOddCount q c := by
  rw [show y=c+2^q*(3*x) by rw [start]; ring,shortcutIterate_add_pow,
    shortcutOddCount_add_pow,shortcutSlope_eq_three_pow,pow_succ]
  exact ⟨by ring,rfl⟩

theorem Best.residual_discount (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=3*2^q*x+c) (o : Odd c) (pq : 0<q)
    (tail : 3^(shortcutOddCount q c+1)*x+shortcutStep^[q] c=2^h*z)
    (ov : Odd v) (dv : ¬ 3 ∣ v) (pe : 0<e) (back : 3*v+1=2^e*z) :
    2^h*2^q+2^e*3^shortcutOddCount q c*c ≤ 2^e*2^q*shortcutStep^[q] c := by
  obtain ⟨t,k⟩ := residual_cut start
  rw [tail] at t
  obtain ⟨r,w⟩ := half_cut h z
  have n : shortcutOddCount (q+h) y=shortcutOddCount q c := by
    rw [shortcutOddCount_add,t,k,w,add_zero]
  have d0 : 0 < shortcutOddCount (q+h) y := by
    rw [n]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pq.ne'
    rw [shortcutOddCount,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
    omega
  have v0 := s.discount u
    (show shortcutStep^[q+h] y=z by rw [Nat.add_comm,iterate_add_apply,t,r])
    d0 ov dv pe back
  rw [n,start,pow_add 2 q h] at v0
  rw [pow_succ] at tail
  nlinarith only [v0,congrArg (fun n => 2^e*2^q*n) tail]

theorem Best.residual_bound (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=3*2^q*x+c) (o : Odd c) (pq : 0<q)
    (tail : 3^(shortcutOddCount q c+1)*x+shortcutStep^[q] c=2^h*z)
    (ov : Odd v) (dv : ¬ 3 ∣ v) (pe : 0<e) (back : 3*v+1=2^e*z) :
    2^h < 2^e*shortcutStep^[q] c := by
  have t := s.residual_discount u start o pq tail ov dv pe back
  have := o.pos
  apply Nat.lt_of_mul_lt_mul_right (a:=2^q)
  nlinarith only [t,show 0 < 2^e*3^shortcutOddCount q c*c by positivity]

#print axioms parent_path
#print axioms Best.discount
#print axioms half_cut
#print axioms residual_cut
#print axioms Best.residual_discount
#print axioms Best.residual_bound

end CollatzConjecture.HLRatio
