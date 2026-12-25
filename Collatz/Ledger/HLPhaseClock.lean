import Collatz.Ledger.HLRestartRaise

/-!
# The exact date after removing price doublings

The correction at a terminal point is the dyadic exponent removed
by reducing the quadruple and double visitors. No bound on any
earlier or later gap is assumed.
-/

namespace CollatzConjecture.HLPhaseFlux

open Function Erdos1135.Tao HLPhaseBudget
open HLRestartBridge (quad double)
open HLRestartRaise (Good split one two)

variable {a x y k t e : ℕ} {b : ℤ} {v : ℝ}

open Classical in
noncomputable def H (x : ℕ) : ℕ :=
  if syracuseExponent x % 2 = 0 then syracuseExponent x-2
  else if Good (syracuse x) then syracuseExponent x-1 else syracuseExponent x

theorem bound (x : ℕ) :
    H x ≤ syracuseExponent x ∧ syracuseExponent x ≤ H x+2 := by
  unfold H
  split_ifs <;> omega

theorem low (g : Good x) : H x=0 := by
  cases g with
  | one e w => simp [H,e,w]
  | two e => simp [H,e]

theorem Hquad (o : Odd x) : H (4*x+1)=H x+2 := by
  have := syracuseExponent_pos_of_odd o
  unfold H
  rw [(quad x).1,(quad x).2]
  split_ifs <;> omega

theorem not_double (g : Good x) (o : Odd x) : ¬ Good (2*x+1) := by
  induction g with
  | @two x e =>
    rw [Good.of_one (double o).1,(double o).2,two e]
    intro t
    have := t.bound
    have := (quad (syracuse x)).1
    have := syracuseExponent_pos_of_odd (syracuse_odd x)
    omega
  | @one x e _ ih =>
    rw [Good.of_one (double o).1,(double o).2,one e]
    exact ih (syracuse_odd _)

theorem Hdouble (g : Good x) (o : Odd x) : H (2*x+1)=1 := by
  have u := not_double g o
  rw [Good.of_one (double o).1] at u
  simp [H,(double o).1,u]

noncomputable def C (x : ℕ) : ℕ → ℕ
  | 0 => H x
  | k+1 => syracuseExponent x + C (syracuse x) k

theorem Cquad (o : Odd x) (k : ℕ) : C (4*x+1) k=C x k+2 := by
  cases k with
  | zero => exact Hquad o
  | succ k => rw [C,C,(quad x).1,(quad x).2]; omega

theorem Cdouble (g : Good x) (o : Odd x) (k : ℕ) : C (2*x+1) k=C x k+1 := by
  induction k generalizing x with
  | zero => rw [C,C,Hdouble g o,low g]
  | succ k ih =>
    rw [C,C,(double o).1,(double o).2]
    cases g with
    | one e u => rw [one e,e,ih u (syracuse_odd _)]; omega
    | two e => rw [two e,e,Cquad (syracuse_odd _)]; omega

#print axioms bound
#print axioms low
#print axioms Hquad
#print axioms Hdouble
#print axioms Cquad
#print axioms Cdouble

theorem twice (h : HasUnboundedOrbit a) (o : Odd x) (p : Visit a b x v) :
    ∃ y, Odd y ∧ Visit a b y (2*v) ∧ (∀ k, C y k=C x k+1) := by
  induction x using Nat.strong_induction_on generalizing v with
  | ind x ih =>
    by_cases g : Good x
    · exact ⟨2*x+1,by rw [Nat.odd_iff]; omega,(g.visit o h).mpr p,Cdouble g o⟩
    rcases split o g with ⟨y,w,rfl⟩|⟨y,w,m,rfl⟩
    · have v₀ : Visit a b y (v/4) := (Visit.quad h w).mp (by
        rw [show 4*(v/4)=v by ring]; exact p)
      obtain ⟨u,f,q,s⟩ := ih y (by omega) w v₀
      have t := (Visit.quad h f).mpr q
      rw [show 4*(2*(v/4))=2*v by ring] at t
      exact ⟨4*u+1,by rw [Nat.odd_iff]; omega,t,
        fun k => by rw [Cquad w,Cquad f,s]⟩
    have v₀ : Visit a b y (v/2) := (m.visit w h).mp (by
      rw [show 2*(v/2)=v by ring]; exact p)
    have t := (Visit.quad h w).mpr v₀
    rw [show 4*(v/2)=2*v by ring] at t
    exact ⟨4*y+1,by rw [Nat.odd_iff]; omega,t,fun k => by rw [Cquad w,Cdouble m w]⟩

theorem raise (h : HasUnboundedOrbit a) (o : Odd x) (p : Visit a b x v) (t : ℕ) :
    ∃ y, Odd y ∧ Visit a b y (2^t*v) ∧ (∀ k, C y k=C x k+t) := by
  induction t with
  | zero => exact ⟨x,o,by simpa using p,fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨y,w,q,m⟩ := ih
    obtain ⟨z,u,v,r⟩ := twice h w q
    rw [pow_succ',mul_assoc]
    exact ⟨z,u,v,fun k => by rw [r,m]; omega⟩

#print axioms twice
#print axioms raise

end CollatzConjecture.HLPhaseFlux
