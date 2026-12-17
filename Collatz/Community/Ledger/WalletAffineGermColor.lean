import Collatz.Community.Ledger.WalletAffineRibbon
namespace CollatzConjecture.WalletAffineGermColor
open AffineMergeChecker WalletAffineRibbon
open private step_data from Collatz.Community.Ledger.WalletAffineRibbon
local notation "T" => shortcutStep
/-- Observable at the actual parameter, using a signed normalized grade. -/
def shade (E : ℤ→Prop) (d : ℕ) (f : Aff) (t : ℕ) : Prop :=
  ∃ j,T^[j] (f.eval t)=1 ∧ E (grade f.s+score j (f.eval t)-d)

theorem read {E : ℤ→Prop} {d : ℕ} {f : Aff} {t j : ℕ} (hit : T^[j] (f.eval t)=1) :
    shade E d f t ↔ E (grade f.s+score j (f.eval t)-d) :=by
  constructor
  · rintro ⟨i,other,ok⟩;rwa [fixed hit other] at ok
  · exact fun h=>⟨j,hit,h⟩

private theorem first (f : Aff) (ev : f.s%2=0) (t : ℕ) : score 1 (f.eval t)=score 1 f.a :=by
  have same : f.eval t%2=f.a%2 :=by rw [Aff.eval,Nat.add_mod,Nat.mul_mod,ev];simp
  by_cases h : f.a%2=0
  · simp [score,shortcutOddCount,Nat.even_iff,same,h]
  · simp [score,shortcutOddCount,Nat.even_iff,same,h]

theorem step (E : ℤ→Prop) (d : ℕ) (f : Aff) (p : 0<f.s) (ev : f.s%2=0) (t : ℕ) :
    shade E d f.step t ↔ shade E d f t :=by
  have grade_step:=step_data f p ev
  have gs:=grade_step.2
  rw [←first f ev t] at gs
  have vt:=f.eval_step ev t
  constructor
  · rintro ⟨j,hit,yes⟩
    refine ⟨j+1,by rwa [Function.iterate_succ_apply,vt],?_⟩
    rw [add];change E (grade f.s+(score j (T (f.eval t))+score 1 (f.eval t))-d)
    rw [vt,gs] at *
    convert yes using 1 <;> ring
  · rintro ⟨j,hit,yes⟩
    have more : T^[j+2] (f.eval t)=1 :=by rw [Nat.add_comm,Function.iterate_add_apply,hit];decide
    have top : T^[j+1] (f.step.eval t)=1 :=by rw [←vt,←Function.iterate_succ_apply];exact more
    have score_eq:=WalletAffineRibbon.fixed hit more
    have sc:=add (j+1) 1 (f.eval t)
    change score (j+2) (f.eval t)=score (j+1) (T (f.eval t))+score 1 (f.eval t) at sc
    rw [vt] at sc
    exact ⟨j+1,top,(show grade f.step.s+score (j+1) (f.step.eval t)-d=grade f.s+score j (f.eval t)-d by omega).symm ▸ yes⟩

theorem sub (E : ℤ→Prop) (d : ℕ) (f : Aff) (pos : 0<f.s) (b t : ℕ) :
    shade E (d+1) (f.sub b) t ↔ shade E d f (b+2*t) :=by
  unfold shade;rw [Aff.eval_sub]
  change (∃ j, _ ∧ E (grade (2*f.s)+score j _-↑(d+1))) ↔ _
  rw [grade_two pos,Nat.cast_add,Nat.cast_one]
  simp only [show ∀ x y:ℤ,(x+1+y)-(d+1)=x+y-d by intros;omega]

theorem at_param (E : ℤ→Prop) (d : ℕ) (f : Aff) (pos : 0<f.s) (c t : ℕ) :
    shade E d (f.at_ c (2^d)) t ↔ shade E 0 f (c+2^d*t) :=by
  unfold shade;rw [Aff.eval_at]
  change (∃ j, _ ∧ E (grade (f.s*2^d)+score j _-d)) ↔ _
  rw [grade_mul pos (Nat.two_pow_pos _),grade_pow]
  simp only [Nat.cast_zero,sub_zero,show ∀ x y:ℤ,x+d+y-d=x+y by intros;omega]

theorem nine_at (f : Aff) (p : 0<f.a) (c m : ℕ) : (f.at_ c m).nine=f.nine.at_ c m :=by
  rcases f with ⟨a,s⟩
  change 0<a at p
  unfold Aff.at_ Aff.nine
  congr 1
  · simp only
    rw [Nat.mul_add,Nat.mul_assoc]
    omega
  · simp only;ring

#print axioms step
#print axioms at_param
end CollatzConjecture.WalletAffineGermColor
