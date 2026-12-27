import Collatz.Ledger.HLRestartBridge

/-!
# An affine lift at every dyadic price

The parity-corrected two-exponent test is invariant on the
quadruple visitor and on the ordinary double visitor. They
suffice to raise every odd visitor by a factor of two, with
the same future test at every horizon.
-/

namespace CollatzConjecture.HLRestartRaise

open Function Erdos1135.Tao HLPhaseBudget
open HLRestartBridge (quad double)

variable {a x y k t B : ℕ} {b : ℤ} {v : ℝ}

inductive Good : ℕ → Prop
  | two {x : ℕ} (e : syracuseExponent x=2) : Good x
  | one {x : ℕ} (e : syracuseExponent x=1) (w : Good (syracuse x)) : Good x

theorem Good.bound (p : Good x) : syracuseExponent x=1 ∨ syracuseExponent x=2 := by
  cases p <;> omega

theorem Good.of_one (e : syracuseExponent x=1) : Good x ↔ Good (syracuse x) := by
  refine ⟨fun p => ?_,.one e⟩
  cases p with
  | two _ => omega
  | one _ h => exact h

theorem Good.run (h : ∃ t, syracuseExponent (syracuse^[t] x)=2 ∧
    ∀ j, j<t → syracuseExponent (syracuse^[j] x)=1) : Good x := by
  obtain ⟨t,u,v⟩ := h
  induction t generalizing x with
  | zero => exact .two u
  | succ t ih =>
    exact .one (v 0 (by omega)) (ih (x:=syracuse x) (by rwa [iterate_succ_apply] at u)
      (fun j l => by rw [← iterate_succ_apply]; exact v _ (by omega)))

theorem large (_o : Odd x) (g : 2 < syracuseExponent x) :
    ∃ y, Odd y ∧ x=4*y+1 := by
  have dv : 8 ∣ 3*x+1 := by
    rw [←two_pow_syracuseExponent_mul_syracuse x]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ syracuseExponent x from g)) _
  exact ⟨(x-1)/4,by rw [Nat.odd_iff]; omega,by omega⟩

theorem one (e : syracuseExponent x=1) : 3*x+2=2*syracuse x+1 := by
  have h := two_pow_syracuseExponent_mul_syracuse x
  rw [e,pow_one] at h
  omega

theorem two (e : syracuseExponent x=2) : 3*x+2=4*syracuse x+1 := by
  have h := two_pow_syracuseExponent_mul_syracuse x
  rw [e] at h
  norm_num at h
  omega

theorem not_good (o : Odd x) (g : ¬ Good x) : Good (2*x+1) := by
  suffices ∀ k : ℕ, ¬ 2^k ∣ x+1 → Good (2*x+1) by
    exact this (x+1) fun z => (Nat.lt_two_pow_self (n:=x+1)).not_ge
      (Nat.le_of_dvd (by omega) z)
  intro k
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    intro z
    apply Good.one (double o).1
    rw [(double o).2]
    by_cases h : syracuseExponent x=1
    · rw [one h]
      refine ih (syracuse_odd _) (fun p => g (.one h p)) ?_
      intro m
      apply z
      apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
      have e := one h
      rw [show 3*(x+1)=2*(syracuse x+1) by omega,pow_succ']
      exact Nat.mul_dvd_mul_left _ m
    have e : syracuseExponent x ≠ 2 := fun w => g (.two w)
    obtain ⟨y,p,rfl⟩ := large o (by have := syracuseExponent_pos_of_odd o; omega)
    have w : Odd (9*y+4) := by rw [Nat.odd_iff] at p ⊢; omega
    have eq : 3*(3*(4*y+1)+2)+1=2^2*(9*y+4) := by ring
    exact .two (two_pow_mul_odd_cancel (syracuse_odd _) w
      ((two_pow_syracuseExponent_mul_syracuse _).trans eq)).1

theorem split (o : Odd x) (g : ¬ Good x) :
    (∃ y, Odd y ∧ x=4*y+1) ∨ (∃ y, Odd y ∧ Good y ∧ x=2*y+1) := by
  by_cases e : syracuseExponent x=1
  · have h := one e
    have u := Nat.odd_iff.mp (syracuse_odd x)
    obtain ⟨y,p,rfl⟩ : ∃ y, Odd y ∧ x=2*y+1 :=
      ⟨(x-1)/2,by rw [Nat.odd_iff]; omega,by omega⟩
    exact .inr ⟨y,p,by by_contra bad; exact g (not_good p bad),rfl⟩
  have h : syracuseExponent x ≠ 2 := fun w => g (.two w)
  exact .inl (large o (by have := syracuseExponent_pos_of_odd o; omega))

theorem Good.visit (g : Good x) (o : Odd x) (h : HasUnboundedOrbit a) :
    Visit a b (2*x+1) (2*v) ↔ Visit a b x v := by
  induction g generalizing b v with
  | @two x e =>
    have q := HLRestartRaise.two e
    have p := Visit.affine (b:=b) (v:=v) h o (e:=2) (y:=syracuse x) (w:=3*v/4)
      (by decide) (by norm_num; omega) (by norm_num; ring)
    have m := Visit.affine (b:=b) h (x:=2*x+1) (by rw [Nat.odd_iff]; omega) (e:=1)
      (y:=4*syracuse x+1) (v:=2*v) (w:=4*(3*v/4))
      (by decide) (by norm_num; omega) (by norm_num; ring)
    exact m.symm.trans ((Visit.quad h (syracuse_odd _)).trans p)
  | @one x e _ ih =>
    have q := HLRestartRaise.one e
    have p := Visit.affine (b:=b) (v:=v) h o (e:=1) (y:=syracuse x) (w:=3*v/2)
      (by decide) (by norm_num; omega) (by norm_num; ring)
    have m := Visit.affine (b:=b) h (x:=2*x+1) (by rw [Nat.odd_iff]; omega) (e:=1)
      (y:=2*syracuse x+1) (v:=2*v) (w:=2*(3*v/2))
      (by decide) (by norm_num; omega) (by norm_num; ring)
    exact m.symm.trans ((ih (syracuse_odd _)).trans p)

#print axioms Good.run
#print axioms not_good
#print axioms split
#print axioms Good.visit

def View (B x : ℕ) : Prop :=
  syracuseExponent (syracuse x) ≤ B ∨
    (Odd (syracuseExponent x) ∧ syracuseExponent (syracuse x) ≤ B+2)

def Same (x y : ℕ) : Prop :=
  ∀ B, 2 ≤ B → ∀ k : ℕ, View B (syracuse^[k] x) ↔ View B (syracuse^[k] y)

theorem sameQuad (x : ℕ) : Same x (4*x+1) := by
  intro B _ k
  cases k with
  | zero =>
    simp only [iterate_zero_apply,View,(quad x).1,(quad x).2,Nat.odd_iff]
    omega
  | succ k =>
    rw [iterate_succ_apply,iterate_succ_apply,(quad x).2]

theorem Good.same (g : Good x) (o : Odd x) : Same x (2*x+1) := by
  intro B l k
  induction k generalizing x with
  | zero =>
    simp only [iterate_zero_apply,View,(double o).1,(double o).2,Nat.odd_iff]
    cases g with
    | one h u =>
      rw [HLRestartRaise.one h,(double (syracuse_odd _)).1]
      have := u.bound
      omega
    | two h =>
      rw [HLRestartRaise.two h,(quad _).1,h]
      norm_num
      omega
  | succ k ih =>
    rw [iterate_succ_apply,iterate_succ_apply,(double o).2]
    cases g with
    | one h u => rw [HLRestartRaise.one h]; exact ih u (syracuse_odd _)
    | two h => rw [HLRestartRaise.two h]; exact sameQuad _ B l k

theorem Same.trans {z : ℕ} (h : Same x y) (g : Same y z) : Same x z :=
  fun B a k => (h B a k).trans (g B a k)

theorem Same.symm (h : Same x y) : Same y x := fun B a k => (h B a k).symm

theorem twice (h : HasUnboundedOrbit a) (o : Odd x) (p : Visit a b x v) :
    ∃ y, Odd y ∧ Visit a b y (2*v) ∧ Same x y := by
  induction x using Nat.strong_induction_on generalizing v with
  | ind x ih =>
    by_cases g : Good x
    · exact ⟨2*x+1,by rw [Nat.odd_iff]; omega,(g.visit o h).mpr p,g.same o⟩
    rcases split o g with ⟨y,w,rfl⟩|⟨y,w,m,rfl⟩
    · have v₀ : Visit a b y (v/4) := (Visit.quad h w).mp (by
        rw [show 4*(v/4)=v by ring]; exact p)
      obtain ⟨u,f,q,s⟩ := ih y (by omega) w v₀
      have t := (Visit.quad h f).mpr q
      rw [show 4*(2*(v/4))=2*v by ring] at t
      exact ⟨4*u+1,by rw [Nat.odd_iff]; omega,t,
        ((sameQuad y).symm.trans s).trans (sameQuad u)⟩
    have v₀ : Visit a b y (v/2) := (m.visit w h).mp (by
      rw [show 2*(v/2)=v by ring]; exact p)
    have t := (Visit.quad h w).mpr v₀
    rw [show 4*(v/2)=2*v by ring] at t
    exact ⟨4*y+1,by rw [Nat.odd_iff]; omega,t,(m.same w).symm.trans (sameQuad y)⟩

theorem raise (h : HasUnboundedOrbit a) (o : Odd x) (p : Visit a b x v) (t : ℕ) :
    ∃ y, Odd y ∧ Visit a b y (2^t*v) ∧ Same x y := by
  induction t with
  | zero => exact ⟨x,o,by simpa using p,fun _ _ _ => Iff.rfl⟩
  | succ t ih =>
    obtain ⟨y,w,q,m⟩ := ih
    obtain ⟨z,u,v,r⟩ := twice h w q
    rw [pow_succ',mul_assoc]
    exact ⟨z,u,v,m.trans r⟩

#print axioms sameQuad
#print axioms Good.same
#print axioms twice
#print axioms raise

end CollatzConjecture.HLRestartRaise
