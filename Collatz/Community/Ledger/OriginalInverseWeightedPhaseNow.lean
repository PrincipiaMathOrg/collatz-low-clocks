import Collatz.Community.Ledger.PureTernaryPhaseUniqueness

namespace CollatzConjecture.OriginalInverseWeightedPhaseNow
open Function PureTernaryPhaseLift
open private affine_mod from Collatz.Community.Ledger.PureTernaryPhaseLift
set_option maxHeartbeats 5000000

private theorem select_unit (A B K : ℕ) (hk : K%3≠0) :
    ∃ j : ℕ, j<3 ∧ (A+j*K)%3=B%3 := by
  have hcases : K%3=1 ∨ K%3=2 := by omega
  rcases hcases with hk|hk
  · have cs : (A%3+0*1)%3=B%3 ∨ (A%3+1*1)%3=B%3 ∨
        (A%3+2*1)%3=B%3 := by omega
    have aux (j : ℕ) (hj : j<3) : (A+j*K)%3=(A%3+j*1)%3 := by
      rw [Nat.add_mod,Nat.mul_mod,hk,Nat.mod_eq_of_lt hj]
      omega
    rcases cs with h|h|h
    · exact ⟨0,by decide,(aux 0 (by decide)).trans h⟩
    · exact ⟨1,by decide,(aux 1 (by decide)).trans h⟩
    · exact ⟨2,by decide,(aux 2 (by decide)).trans h⟩
  · have cs : (A%3+0*2)%3=B%3 ∨ (A%3+1*2)%3=B%3 ∨
        (A%3+2*2)%3=B%3 := by omega
    have aux (j : ℕ) (hj : j<3) : (A+j*K)%3=(A%3+j*2)%3 := by
      rw [Nat.add_mod,Nat.mul_mod,hk,Nat.mod_eq_of_lt hj]
      omega
    rcases cs with h|h|h
    · exact ⟨0,by decide,(aux 0 (by decide)).trans h⟩
    · exact ⟨1,by decide,(aux 1 (by decide)).trans h⟩
    · exact ⟨2,by decide,(aux 2 (by decide)).trans h⟩

/-- Weighted digit lifting inside an already fixed ternary congruence.
The starting unit need not be a pure grade power or even a power of two.
This is the core arithmetic for both stages of the new original-clock-zero
inverse-cofactor construction. -/
theorem weighted_lift (q H w X : ℕ) (hu : w%3≠0)
    (coarse : w ≡ X [MOD 3^(q+2)]) :
    ∃ j : ℕ, j<3^H ∧
      w*(2:ℕ)^(66*3^q*j) ≡ X [MOD 3^(q+H+2)] := by
  induction H with
  | zero => exact ⟨0,by decide,by simpa using coarse⟩
  | succ H ih =>
    obtain ⟨j,hj,hphase⟩ := ih
    obtain ⟨k,hk,hk3⟩ := unit_step (q+H)
    let M := (3:ℕ)^(q+H+2)
    let Y := w*(2:ℕ)^(66*3^q*j)
    have hM : 0<M := by dsimp [M];positivity
    have hm : M=3*3^(q+H+1) := by
      dsimp [M];rw [show q+H+2=q+H+1+1 by omega,pow_succ];ring
    have hm' : (3:ℕ)^(q+(H+1)+2)=3*M := by
      dsimp [M];rw [show q+(H+1)+2=q+H+2+1 by omega,pow_succ];ring
    have hr : Y%M=X%M := hphase
    have hp : (2:ℕ)^(66*3^q*j)%3=1 := by
      have e : 66*3^q*j=2*(33*3^q*j) := by ring
      rw [e,pow_mul]
      change ((2:ℕ)^2)^(33*3^q*j) ≡ 1 [MOD 3]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] from by decide).pow (33*3^q*j)
    have hY : Y%3=w%3 := by dsimp [Y];rw [Nat.mul_mod,hp,mul_one,Nat.mod_mod]
    have hK : (Y*k)%3≠0 := by
      rw [Nat.mul_mod,hY,hk3]
      have u : w%3=1 ∨ w%3=2 := by omega
      rcases u with p|p <;> rw [p] <;> decide
    obtain ⟨d,hd,hstep⟩ := select_unit (Y/M) (X/M) (Y*k) hK
    refine ⟨j+3^H*d,?_,?_⟩
    · rw [pow_succ]
      have u := Nat.mul_le_mul_left (3^H) (show d≤2 by omega)
      nlinarith only [hj,u]
    · rw [hm']
      have hexp : w*(2:ℕ)^(66*3^q*(j+3^H*d))=Y*(1+M*k)^d := by
        have e : 66*3^q*(j+3^H*d)=66*3^q*j+(66*3^(q+H))*d := by rw [pow_add];ring
        rw [e,pow_add,pow_mul (2:ℕ) (66*3^(q+H)) d,hk]
        dsimp [Y,M];ring
      rw [hexp]
      have hlin : Y*(1+M*k)^d ≡ Y+M*(d*(Y*k)) [MOD 3*M] := by
        interval_cases d
        · simp [Nat.ModEq]
        · rw [show Y*(1+M*k)^1=Y+M*(1*(Y*k)) by ring]
        · have he : Y*(1+M*k)^2=Y+M*(2*(Y*k))+(3*M)*(Y*3^(q+H+1)*k^2) := by
            rw [hm];ring
          rw [he]
          change (Y+M*(2*(Y*k))+(3*M)*(Y*3^(q+H+1)*k^2))%(3*M)=
            (Y+M*(2*(Y*k)))%(3*M)
          rw [Nat.add_mod]
          have hzero : ((3*M)*(Y*3^(q+H+1)*k^2))%(3*M)=0 :=
            Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩
          rw [hzero,Nat.add_zero,Nat.mod_mod]
      apply hlin.trans
      have e : Y+M*(d*(Y*k))=Y%M+M*(Y/M+d*(Y*k)) := calc
        _ = (Y%M+M*(Y/M))+M*(d*(Y*k)) := by rw [Nat.mod_add_div]
        _ = _ := by ring
      change (Y+M*(d*(Y*k)))%(3*M)=X%(3*M)
      rw [e,affine_mod _ _ _ (Nat.mod_lt _ hM),hr,hstep]
      have h := affine_mod M (X%M) (X/M) (Nat.mod_lt _ hM)
      rw [Nat.mod_add_div] at h
      exact h.symm

/-- All subsequent ternary lifts preserve the selected target. -/
theorem weighted_progression (q w X j v : ℕ)
    (hit : w*(2:ℕ)^(66*j) ≡ X [MOD 3^(q+2)]) :
    w*(2:ℕ)^(66*(j+3^q*v)) ≡ X [MOD 3^(q+2)] := by
  obtain ⟨k,hk,_⟩ := unit_step q
  have period : (2:ℕ)^(66*3^q) ≡ 1 [MOD 3^(q+2)] := by
    rw [hk]
    change (1+3^(q+2)*k)%3^(q+2)=1%3^(q+2)
    rw [Nat.add_mod]
    have hz : (3^(q+2)*k)%3^(q+2)=0 := Nat.mod_eq_zero_of_dvd ⟨k,rfl⟩
    rw [hz,Nat.add_zero,Nat.mod_mod]
  rw [show 66*(j+3^q*v)=66*j+(66*3^q)*v by ring,pow_add (2:ℕ) (66*j) ((66*3^q)*v),pow_mul (2:ℕ) (66*3^q) v,←mul_assoc]
  simpa only [one_pow,mul_one] using hit.mul (period.pow v)

#print axioms weighted_lift
#print axioms weighted_progression
end CollatzConjecture.OriginalInverseWeightedPhaseNow
