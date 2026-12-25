import Collatz.Ledger.HLScopeRatioCut

/-! # A uniform modulus for all affine jumps with residual one -/

namespace CollatzConjecture.HLRatio

open Function HLPhaseBudget

variable {a x y z c m p q r h e j : ℕ} {b : ℤ}

private theorem earlier_unit (t : ¬3 ∣ z) (p : ℕ) : ¬3 ∣ shortcutStep^[p] z := by
  induction p with
  | zero => exact t
  | succ p ih =>
    rw [iterate_succ_apply',shortcutStep]
    split <;> rename_i ev <;> rw [Nat.even_iff] at ev <;> omega

private theorem parent_any (t : ¬ 3 ∣ z) :
    ∃ v e : ℕ, Odd v ∧ ¬ 3 ∣ v ∧ 0 < e ∧ e ≤ 4 ∧ 3*v+1=2^e*z := by
  have m : ∃ e : ℕ, 0<e ∧ e≤4 ∧ ((2^e*z)%9=4 ∨ (2^e*z)%9=7) := by
    by_cases a : z%9=2 ∨ z%9=8
    · exact ⟨1,by norm_num,by norm_num,by norm_num; omega⟩
    by_cases b : z%9=1 ∨ z%9=4
    · exact ⟨2,by norm_num,by norm_num,by norm_num; omega⟩
    by_cases g : z%9=5
    · exact ⟨3,by norm_num,by norm_num,by norm_num; omega⟩
    have h : z%9=7 := by
      have := Nat.mod_mod_of_dvd z (by decide : 3 ∣ 9)
      omega
    exact ⟨4,by norm_num,by norm_num,Or.inl (by rw [Nat.mul_mod,h]; decide)⟩
  obtain ⟨e,p,l,w⟩ := m
  have v : Even (2^e*z) := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [pow_succ',mul_assoc]
    exact even_two_mul _
  rw [Nat.even_iff] at v
  exact ⟨(2^e*z-1)/3,e,Nat.odd_iff.mpr (by omega),by omega,p,l,by omega⟩

theorem Best.cut_sixteen (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=3*2^q*x+c) (o : Odd c) (pq : 0<q)
    (tail : 2^h ∣ 3^(shortcutOddCount q c+1)*x+shortcutStep^[q] c) :
    2^h < 16*shortcutStep^[q] c := by
  obtain ⟨z,w⟩ := tail
  have t := earlier_unit s.point.unit q
  rw [(residual_cut start).1,w] at t
  have dv : ¬ 3 ∣ z := fun v => t (dvd_mul_of_dvd_right v _)
  obtain ⟨v,e,ov,v0,p,l,h⟩ := parent_any dv
  exact (s.residual_bound u start o pq w ov v0 p h).trans_le
    (Nat.mul_le_mul_right _ (show 2^e ≤ 16 by
      exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) l))

theorem unit_cycle (m : ℕ) :
    shortcutStep^[2*m] 1=1 ∧ shortcutOddCount (2*m) 1=m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,
      iterate_succ_apply,iterate_succ_apply,shortcutOddCount,shortcutOddCount]
    have w : shortcutStep 1=2 := by decide
    have v : shortcutStep 2=1 := by decide
    simp [w,v,ih.1,ih.2]

theorem Best.even_unit (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=3*2^(2*(m+1))*x+1) :
    ¬8 ∣ 3^(m+2)*x+1 := by
  rintro ⟨z,q⟩
  have d : 3^(m+2)*x=9*(3^m*x) := by rw [pow_add]; ring
  have t : 3^(shortcutOddCount (2*(m+1)) 1+1)*x+shortcutStep^[2*(m+1)] 1=2^3*z := by
    rw [(unit_cycle _).1,(unit_cycle _).2]
    exact q
  have bad := s.residual_bound (v:=(2*z-1)/3) (e:=1) u start (by decide)
    (by omega) t (Nat.odd_iff.mpr (by omega)) (by omega) (by decide) (by norm_num; omega)
  rw [(unit_cycle _).1] at bad
  norm_num at bad

/-- A 5 and the preceding 4 modulo eight meet with one odd step each. -/
theorem neighbor (m : ℕ) :
    shortcutStep^[3] (3*(8*m+1)+2)=shortcutStep^[3] (3*(8*m+1)+1) ∧
    shortcutOddCount 3 (3*(8*m+1)+2)=shortcutOddCount 3 (3*(8*m+1)+1) := by
  rw [show 3*(8*m+1)+2=5+2^3*(3*m) by ring,show 3*(8*m+1)+1=4+2^3*(3*m) by ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    shortcutOddCount_add_pow,shortcutOddCount_add_pow]
  exact ⟨by rw [show shortcutStep^[3] 5=shortcutStep^[3] 4 by decide,
    show shortcutSlope 3 5=shortcutSlope 3 4 by decide],by decide⟩

theorem Best.odd_unit (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=3*2^(2*m+1)*x+1) :
    3^(m+1)*x%8 ≠ 1 := by
  intro bad
  obtain ⟨r,d⟩ : ∃ r, 3^(m+1)*x=8*r+1 :=
    ⟨3^(m+1)*x/8,by omega⟩
  let q := 2*m+1
  let z := 3*2^(q+1)*x+1
  have zv : z=3*2^(q+1)*x+1 := rfl
  have oz : Odd z := by
    rw [zv,pow_succ,show 3*(2^q*2)*x=2*(3*2^q*x) by ring,Nat.odd_iff]
    omega
  have dv : ¬ 3 ∣ z := by
    rw [zv,mul_assoc]
    omega
  obtain ⟨w,ow⟩ := residual_cut start
  obtain ⟨v,ov⟩ := residual_cut zv
  rw [(one_path _).1,(one_path _).2,pow_succ,show 3^(m+1)*3*x=3*(3^(m+1)*x) by ring,d] at w
  rw [(one_path _).2] at ow
  have q0 : q+1=2*(m+1) := by unfold q; omega
  rw [q0,(unit_cycle _).1,(unit_cycle _).2,pow_succ,
    show 3^(m+1)*3*x=3*(3^(m+1)*x) by ring,d] at v
  rw [q0,(unit_cycle _).2] at ov
  have g := s.meeting (p:=q+3) (r:=q+1+3) u oz dv
    (by
      rw [Nat.add_comm q 3,Nat.add_comm (q+1) 3,iterate_add_apply,w,
        iterate_add_apply,q0,v]
      exact (neighbor r).1)
    (by
      rw [shortcutOddCount_add q 3,shortcutOddCount_add (q+1) 3,q0,v,ov,ow,w,(neighbor r).2])
  rw [show q+1+3=q+3+1 by omega,pow_succ 2 (q+3)] at g
  have k : 2*y ≤ z :=
    Nat.le_of_mul_le_mul_right (by nlinarith only [g]) (by positivity : 0<2^(q+3))
  have l : z+1=2*y := by
    rw [zv,start]
    unfold q
    rw [pow_succ 2 (2*m+1)]
    ring
  omega

private theorem square_three (m x : ℕ) : 3^(2*m)*x%8=x%8 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,pow_add,show (3:ℕ)^2=9 by norm_num,
      show 3^(2*m)*9*x=9*(3^(2*m)*x) by ring]
    omega

theorem Best.jump_unit (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=3*2^q*x+1) (pq : 0<q) :
    ¬ ((q%4=0 ∧ x%8=5) ∨ (q%4=1 ∧ x%8=3) ∨
       (q%4=2 ∧ x%8=7) ∨ (q%4=3 ∧ x%8=1)) := by
  obtain ⟨m,rfl|rfl⟩ : ∃ m, q=2*(m+1) ∨ q=2*m+1 := ⟨(q-1)/2,by omega⟩
  · have q := s.even_unit u start
    obtain ⟨t,rfl|rfl⟩ : ∃ t, m=2*t ∨ m=2*t+1 := ⟨m/2,by omega⟩
    · rw [show 2*t+2=2*(t+1) by omega] at q
      have := square_three (t+1) x
      omega
    rw [show 2*t+1+2=2*(t+1)+1 by omega,pow_succ,
      show 3^(2*(t+1))*3*x=3*(3^(2*(t+1))*x) by ring] at q
    have := square_three (t+1) x
    omega
  have q := s.odd_unit u start
  obtain ⟨t,rfl|rfl⟩ : ∃ t, m=2*t ∨ m=2*t+1 := ⟨m/2,by omega⟩
  · rw [pow_succ,show 3^(2*t)*3*x=3*(3^(2*t)*x) by ring] at q
    have := square_three t x
    omega
  rw [show 2*t+1+1=2*(t+1) by omega] at q
  have := square_three (t+1) x
  omega

#print axioms Best.cut_sixteen
#print axioms unit_cycle
#print axioms Best.even_unit
#print axioms neighbor
#print axioms Best.odd_unit
#print axioms Best.jump_unit

end CollatzConjecture.HLRatio
