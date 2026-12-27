import Collatz.Ledger.HLImpulseSlope

/-!
# Every sufficiently distant move of a leading two gives a response

The first two impulses fix the norm of the required root. All
remaining letters are unrestricted apart from their positivity.
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F two)
open HLPriority Polynomial
open HLRestartMove (tile)

variable {w : Seq} {z : F} {L H r n j i : ℕ}

noncomputable def poly (a : F) (w : Seq) (i : ℕ) : ℕ → F[X]
  | 0 => 0
  | n+1 => C ((2:F)^w i-2)*X^(n+1)+C (slope a (w i))*poly a w (i+1) n

theorem poly_degree (a : F) (w : Seq) (i n : ℕ) : (poly a w i n).degree ≤ ↑n := by
  induction n generalizing i with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly]
    apply (degree_add_le _ _).trans
    refine max_le (degree_C_mul_X_pow_le _ _) ?_
    apply (degree_mul_le _ _).trans
    apply (add_le_add degree_C_le (ih (i+1))).trans
    rw [zero_add]
    exact_mod_cast Nat.le_succ n

theorem poly_eval (a t : F) (ht : t ≠ 0) (w : Seq) (i n : ℕ) :
    (poly a w i n).eval t=t^n*mass (a*t) w i n := by
  induction n generalizing i with
  | zero => simp [poly,mass]
  | succ n ih =>
    rw [poly,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_X,ih,mass,pow_succ]
    have q : t*slope (a*t) (w i)=slope a (w i) := by
      unfold slope
      rw [←mul_assoc,mul_div_assoc',mul_comm t,mul_div_mul_right _ _ ht]
    rw [mul_add]
    linear_combination -(t^n*mass (a*t) w (i+1) n)*q

theorem base (l : 0<L) :
    ∃ a, HLScopeTwoRoot.Unit L a ∧ a^L=2 := by
  obtain ⟨a,r⟩ := IsAlgClosed.exists_pow_nat_eq (2:F) l
  have u : ‖a‖^L=1/2 := by rw [←norm_pow,r,two]
  have p : a ≠ 0 := by
    intro q
    rw [q,zero_pow l.ne'] at r
    exact two_ne_zero r.symm
  have s : ‖a‖<1 := by
    by_contra! lo
    have := one_le_pow₀ lo (n:=L)
    linarith
  exact ⟨a,⟨p,s,u⟩,r⟩

theorem new_root (p : ∀ j, 0 < w j) (g : ∀ i<j, w i=1)
    (q : 1 < w j) (l : j<n) (a : n ≤ r) :
    ∃ z, HLScopeTwoRoot.Unit (j+(r+1)) z ∧ 1+mass z w 0 n/z^(r+1)=0 := by
  obtain ⟨s,u,eq⟩ := base (show 0<j+(r+1) by omega)
  let P : F[X] := X^(n+(r+1)) + C (1/s^(r+1)) * poly s w 0 n
  have mp : P.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (degree_mul_le _ _)
    apply lt_of_le_of_lt (add_le_add degree_C_le (poly_degree _ _ _ _))
    rw [zero_add]
    exact_mod_cast (show n < n+(r+1) by omega)
  have sm : ‖P.eval 1‖ < 1 := by
    unfold P
    rw [eval_add,eval_mul,eval_C,eval_pow,eval_X,poly_eval _ _ one_ne_zero,
      one_pow,one_pow,one_mul,mul_one,div_mul_eq_mul_div,one_mul]
    exact moved_small p g q l a u eq
  obtain ⟨t,v,y⟩ := near_one mp sm
  have nz : t ≠ 0 := norm_pos_iff.mp (by rw [v]; norm_num)
  have sn := u.nz
  have m : ‖s*t‖=‖s‖ := by rw [norm_mul,v,mul_one]
  refine ⟨s*t,⟨mul_ne_zero sn nz,m.trans_lt u.sm,by rw [m,u.eq]⟩,?_⟩
  unfold P at y
  rw [eval_add,eval_mul,eval_C,eval_pow,eval_X,poly_eval _ _ nz,pow_add] at y
  apply (mul_left_cancel₀ (pow_ne_zero n nz))
  rw [mul_zero]
  rw [mul_pow]
  field_simp at y ⊢
  linear_combination y

#print axioms poly_degree
#print axioms poly_eval
#print axioms base
#print axioms new_root

theorem mass_tail (z : F) (w v : Seq) (t n : ℕ) (eq : ∀ i, v (t+i)=w i) :
    mass z v t n = mass z w 0 n := by
  have a (i l : ℕ) : mass z v (t+i) l=mass z w i l := by
    induction l generalizing i with
    | zero => rfl
    | succ l ih =>
      rw [mass,eq,Nat.add_assoc,ih,mass]
  exact a 0 n

theorem mass_flat (z : F) (v : Seq) (t i n : ℕ) (a : ∀ j < i, v (t+j)=1) :
    mass z v t (i+n) = (1/z)^i * mass z v (t+i) n := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have q := ih (t+1) (fun j l => by
      rw [show t+1+j=t+(j+1) by omega]
      exact a _ (by omega))
    have one : v t=1 := a 0 (by omega)
    have s : slope z 1=1/z := by
      by_cases u : z=0
      · simp [slope,u]
      unfold slope
      field_simp
    rw [show i+1+n=(i+n)+1 by omega,mass,one,s,pow_one,sub_self,zero_add,
      q,show t+1+i=t+(i+1) by omega,pow_succ',mul_assoc]

theorem mass_tile (z : F) (w : Seq) (r n j : ℕ) (l : j ≤ r) :
    mass z (tile w (r+1) j) 0 (r+1+n) =
      (1/z)^j * (2 + (2/z)*((1/z)^(r-j)*mass z w 0 n)) := by
  have z₁ := mass_flat z (tile w (r+1) j) 0 j (r-j+1+n)
    (fun i b => by simp [tile,show i<r+1 by omega,b.ne])
  rw [show j+(r-j+1+n)=r+1+n by omega,Nat.zero_add] at z₁
  have z₂ := mass_flat z (tile w (r+1) j) (j+1) (r-j) n
    (fun i b => by simp [tile,show j+1+i<r+1 by omega,show j+1+i≠j by omega])
  rw [show j+1+(r-j)=r+1 by omega] at z₂
  have z₃ := mass_tail z w (tile w (r+1) j) (r+1) n (by intro i; rw [tile,ite_eq_right (by omega),Nat.add_sub_cancel_left])
  have step : tile w (r+1) j j=2 := by simp [tile,show j<r+1 by omega]
  have s : slope z 2=2/z := by
    by_cases u : z=0
    · simp [slope,u]
    unfold slope
    field_simp
  rw [z₁,show r-j+1+n=(r-j+n)+1 by omega,mass,step,s,z₂,z₃]
  norm_num

theorem output_root (p : ∀ j, 0 < w j) (g : ∀ i<j, w i=1)
    (q : 1 < w j) (l : j<n) (a : n ≤ r) :
    ∃ z, HLScopeTwoRoot.Unit (j+(r+1)) z ∧ mass z (tile w (r+1) 0) 0 (r+1+n)=0 := by
  obtain ⟨z,u,eq⟩ := new_root p g q l a
  refine ⟨z,u,?_⟩
  rw [mass_tile z w r n 0 (by omega),pow_zero,one_mul,Nat.sub_zero]
  have nz := u.nz
  rw [pow_succ] at eq
  rw [div_pow,one_pow]
  field_simp at eq ⊢
  linear_combination 2*eq

theorem input_ne (p : ∀ j, 0 < w j) (h : Dense w n H)
    (u : HLScopeTwoRoot.Unit L z) (le : H ≤ L) (r : ℕ) :
    mass z (tile w (r+1) r) 0 (r+1+n) ≠ 0 := by
  have nz := u.nz
  rw [mass_tile z w r n r le_rfl,Nat.sub_self,pow_zero,one_mul]
  apply mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero nz))
  intro eq
  have b : mass z w 0 n/z = -1 := by
    rw [div_mul_eq_mul_div] at eq
    field_simp at eq ⊢
    linear_combination eq/2
  have c := h.small p u le
  rw [b,norm_neg,norm_one] at c
  exact c.false

#print axioms mass_tile
#print axioms output_root
#print axioms input_ne

theorem large_scale (p : ∀ j, 0 < w j)
    (u : HLScopeTwoRoot.Unit L z) (q : L*excess w n < n+i) :
    1 < ‖scale z w 0 n * (1/z)^i‖ := by
  have pos := norm_pos_iff.mpr u.nz
  have a := u.inverse q
  rw [pow_add,pow_mul,u.eq] at a
  rw [scale_eq p,div_pow,one_pow,div_mul_div_comm,mul_one,norm_div,norm_pow,
    norm_mul,norm_pow,norm_pow,two]
  exact (one_lt_div (by positivity)).mpr a

#print axioms large_scale

end CollatzConjecture.HLImpulse
