import Collatz.Ledger.HLScopeTwoRoot

/-!
# Recovering reflected spacings from finite states

Applying h iterations of V ↦ 1 + pV with unit p is an isometry.
A shift by j iterations has the same positive displacement on every
point in the open unit ball, including the case p=1.
-/

namespace CollatzConjecture.HLScopeTwoAct

open HLScopeTwoRoot IsUltrametricDist Function

noncomputable def act (p : F) (n : ℕ) := (fun x => 1+p*x)^[n]
noncomputable def scale (p : F) (j : ℕ) := ‖act p j 0‖

variable {p : F} {j : ℕ}

theorem step (p : F) (n : ℕ) (x : F) : act p (n+1) x=1+p*act p n x := by
  unfold act
  rw [iterate_succ_apply']

theorem add (p : F) (n k : ℕ) (x : F) : act p (n+k) x=act p n (act p k x) := by
  unfold act
  rw [iterate_add_apply]

theorem diff (p : F) (n : ℕ) (x y : F) :
    act p n x-act p n y=p^n*(x-y) := by
  induction n with
  | zero => simp [act]
  | succ n ih =>
    rw [step,step,pow_succ']
    linear_combination p*ih

theorem isometry (h : ‖p‖=1) (n : ℕ) (x y : F) :
    ‖act p n x-act p n y‖=‖x-y‖ := by
  rw [diff,norm_mul,norm_pow,h,one_pow,one_mul]

theorem affine (p : F) (n : ℕ) : (p-1)*act p n 0=p^n-1 := by
  induction n with
  | zero => simp [act]
  | succ n ih =>
    rw [step,pow_succ']
    linear_combination p*ih

theorem positive (pj : 0 < j) (good : p=1 ∨ p^j≠1) : 0 < scale p j := by
  apply norm_pos_iff.mpr
  rcases good with rfl|ne
  · have h (n : ℕ) : act 1 n 0=(n:F) := by
      induction n with
      | zero => simp [act]
      | succ n ih => rw [step,ih,one_mul,Nat.cast_succ,add_comm]
    rw [h]
    exact_mod_cast pj.ne'
  intro bad
  have a := affine p j
  rw [bad,mul_zero] at a
  exact ne (sub_eq_zero.mp a.symm)

theorem displacement (h : ‖p‖=1) (j : ℕ) {x : F} (sm : ‖x‖<1) :
    ‖act p j x-x‖=scale p j := by
  have t : act p j x-x=act p j 0*(1+(p-1)*x) := by
    linear_combination diff p j x 0 - x*affine p j
  have q : ‖(1:F)-(1+(p-1)*x)‖ < ‖(1:F)‖ := by
    rw [show (1:F)-(1+(p-1)*x)=-((p-1)*x) by ring,norm_neg,norm_mul,norm_one]
    apply lt_of_le_of_lt _ sm
    exact mul_le_of_le_one_left (norm_nonneg _) ((minus p 1).trans (by rw [h,norm_one,max_self]))
  rw [t,norm_mul,norm_left q,norm_one,mul_one]
  rfl

theorem moved (h : ‖p‖=1) (j n : ℕ) {x : F} (sm : ‖x‖<1) :
    ‖act p (n+j) x-act p n x‖=scale p j := by
  rw [add,isometry h,displacement h j sm]

theorem multiples (h : ‖p‖=1) (j n k : ℕ) {x : F} (sm : ‖x‖<1) :
    ‖act p (n+j*k) x-act p n x‖ ≤ scale p j := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have eq := moved h j (n+j*k) sm
    have v := norm_add_le_max (act p (n+j*k+j) x-act p (n+j*k) x)
      (act p (n+j*k) x-act p n x)
    rw [sub_add_sub_cancel,eq] at v
    exact v.trans (max_le le_rfl ih)

theorem congruent (h : ‖p‖=1) {a b : ℕ} (t : Nat.ModEq j a b)
    {x : F} (sm : ‖x‖<1) : ‖act p a x-act p b x‖ ≤ scale p j := by
  have le {a b : ℕ} (t : Nat.ModEq j a b) (l : a≤b) :
      ‖act p b x-act p a x‖ ≤ scale p j := by
    obtain ⟨k,e⟩ := (Nat.modEq_iff_dvd' l).mp t
    rw [show b=a+j*k by omega]
    exact multiples h j a k sm
  rcases le_total a b with r|r
  · rw [norm_sub_rev]
    exact le t r
  exact le t.symm r

theorem norm_act (h : ‖p‖=1) (n : ℕ) (x : F) :
    ‖act p n x‖ ≤ max 1 ‖x‖ := by
  induction n with
  | zero => simp [act]
  | succ n ih =>
    rw [step]
    apply le_trans (norm_add_le_max _ _)
    rw [norm_one,norm_mul,h,one_mul]
    exact max_le (le_max_left _ _) ih

def Trajectory (p : F) (g : ℕ → ℕ) (a W : ℕ → F) :=
  ∀ i, W i=a i * act p (g i) (W (i+1))

variable {g : ℕ → ℕ} {a W : ℕ → F}

theorem Trajectory.small (t : Trajectory p g a W) (h : ‖p‖=1)
    (b : ∀ i, ‖a i‖<1) (f : (Set.range W).Finite) (i : ℕ) : ‖W i‖<1 := by
  obtain ⟨_,⟨k,rfl⟩,m⟩ := Set.exists_max_image _ (fun z => ‖z‖) f
    (show (Set.range W).Nonempty from ⟨W 0,0,rfl⟩)
  refine (m (W i) ⟨i,rfl⟩).trans_lt ?_
  by_contra! bad
  have v := m (W (k+1)) ⟨k+1,rfl⟩
  have q := (norm_act h (g k) (W (k+1))).trans (max_le bad v)
  have y := (mul_le_mul_of_nonneg_left q (norm_nonneg (a k))).trans_lt
    (mul_lt_of_lt_one_left (zero_lt_one.trans_le bad) (b k))
  rw [← norm_mul,← t] at y
  exact lt_irrefl _ y

theorem Trajectory.close (t : Trajectory p g a W) (h : ‖p‖=1)
    (b : ∀ i, ‖a i‖<1) (f : (Set.range W).Finite) (pos : 0<scale p j)
    {i k : ℕ} (same : ∀ n, a (i+n)=a (k+n)) (eq : ∀ n, Nat.ModEq j (g (i+n)) (g (k+n))) :
    ‖W i-W k‖<scale p j := by
  let v (n : ℕ) := W (i+n)-W (k+n)
  have fin : (Set.range v).Finite := by
    apply ((f.prod f).image (fun t => t.1-t.2)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨(W (i+n),W (k+n)),⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,rfl⟩
  obtain ⟨_,⟨n,rfl⟩,m⟩ := Set.exists_max_image _ (fun z => ‖z‖) fin
    (show (Set.range v).Nonempty from ⟨v 0,0,rfl⟩)
  refine (m (v 0) ⟨0,rfl⟩).trans_lt ?_
  by_contra! bad
  have prev := m (v (n+1)) ⟨_,rfl⟩
  unfold v at prev
  rw [← Nat.add_assoc i n 1,← Nat.add_assoc k n 1] at prev
  have sm := t.small h b f (k+n+1)
  have r := norm_add_le_max
    (act p (g (i+n)) (W (i+n+1))-act p (g (i+n)) (W (k+n+1)))
    (act p (g (i+n)) (W (k+n+1))-act p (g (k+n)) (W (k+n+1)))
  rw [sub_add_sub_cancel,isometry h] at r
  have q := r.trans (max_le prev ((congruent h (eq n) sm).trans bad))
  have y := (mul_le_mul_of_nonneg_left q (norm_nonneg (a (k+n)))).trans_lt
    (mul_lt_of_lt_one_left (pos.trans_le bad) (b (k+n)))
  rw [← norm_mul,mul_sub,← t,← same n,← t] at y
  exact lt_irrefl _ y

theorem Trajectory.next (t : Trajectory p g a W) (h : ‖p‖=1)
    (b : ∀ i, ‖a i‖<1) (nz : ∀ i, a i≠0) (f : (Set.range W).Finite) (pos : 0<scale p j)
    {i k : ℕ} (same : ∀ n, a (i+n)=a (k+n)) (eq : ∀ n, Nat.ModEq j (g (i+n)) (g (k+n)))
    (pair : g i=g k ∨ g i=g k+j ∨ g k=g i+j) (w : W i=W k) :
    g i=g k ∧ W (i+1)=W (k+1) := by
  have less := t.close h b f pos (i:=i+1) (k:=k+1)
    (fun n => by rw [Nat.add_assoc,Nat.add_assoc]; exact same (1+n))
    (fun n => by rw [Nat.add_assoc,Nat.add_assoc]; exact eq (1+n))
  have e : a i=a k := same 0
  rw [t i,t k,e] at w
  replace w := mul_left_cancel₀ (nz k) w
  rcases pair with r|r|r
  · rw [r] at w
    refine ⟨r,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    rw [← isometry h (g k),w,sub_self,norm_zero]
  · have m := moved h j (g k) (t.small h b f (i+1))
    rw [← r,w,isometry h,norm_sub_rev] at m
    exact (less.ne m).elim
  have m := moved h j (g i) (t.small h b f (k+1))
  rw [← r,← w,isometry h] at m
  exact (less.ne m).elim

#print axioms Trajectory.next
#print axioms displacement
#print axioms Trajectory.close

end CollatzConjecture.HLScopeTwoAct
