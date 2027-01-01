import Collatz.Community.Ledger.PureDirectSimultaneous58

namespace CollatzConjecture.PureTernaryPhaseLift

/-- Exact unit digit of the grade step at every ternary precision. -/
theorem unit_step (h : ℕ) :
    ∃ k : ℕ, (2:ℕ)^(66*3^h)=1+3^(h+2)*k ∧ k%3=2 := by
  induction h with
  | zero => exact ⟨8198552921648689607,by decide +kernel,by decide⟩
  | succ h ih =>
    obtain ⟨k,hk,hk3⟩ := ih
    let m := (3:ℕ)^(h+1)
    have hm : (3:ℕ)^(h+2)=3*m := by
      dsimp [m]
      rw [show h+2=h+1+1 by omega,pow_succ]
      ring
    have hm' : (3:ℕ)^((h+1)+2)=9*m := by
      dsimp [m]
      rw [pow_add]
      ring
    refine ⟨k+3*m*k^2+3*m^2*k^3,?_,?_⟩
    · calc
        _ = ((2:ℕ)^(66*3^h))^3 := by rw [←pow_mul,pow_succ];ring
        _ = _ := by rw [hk,hm,hm'];ring
    · have hd : 3 ∣ 3*m*k^2+3*m^2*k^3 := ⟨m*k^2+m^2*k^3,by ring⟩
      rw [Nat.add_assoc,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod,hk3]

private theorem affine_mod (M r q : ℕ) (hr : r < M) :
    (r+M*q)%(3*M)=r+M*(q%3) := by
  have he : r+M*q=(r+M*(q%3))+(3*M)*(q/3) := calc
    _ = r+M*(q%3+3*(q/3)) := by rw [Nat.mod_add_div]
    _ = _ := by ring
  have hq : q%3<3 := Nat.mod_lt _ (by decide)
  have hbound : r+M*(q%3)<3*M := by
    have h := Nat.mul_le_mul_left M (show q%3≤2 by omega)
    nlinarith only [h,hr]
  rw [he,Nat.add_mod]
  have hzero : ((3*M)*(q/3))%(3*M)=0 := Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩
  rw [hzero,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hbound]

private theorem digit_select (A B K : ℕ) (hK : K%3=2) :
    ∃ j : ℕ, j<3 ∧ (A+j*K)%3=B%3 := by
  have cases : (A%3+0*2)%3=B%3 ∨ (A%3+1*2)%3=B%3 ∨
      (A%3+2*2)%3=B%3 := by omega
  have aux (j : ℕ) (hj : j<3) :
      (A+j*K)%3=(A%3+j*2)%3 := by
    rw [Nat.add_mod,Nat.mul_mod,hK,Nat.mod_eq_of_lt hj]
    omega
  rcases cases with h|h|h
  · exact ⟨0,by decide,(aux 0 (by decide)).trans h⟩
  · exact ⟨1,by decide,(aux 1 (by decide)).trans h⟩
  · exact ⟨2,by decide,(aux 2 (by decide)).trans h⟩

/-- All residues 4 modulo 9 are attained by the pure grade exponent,
at any finite ternary precision. The proof lifts one digit at a time. -/
theorem phase_exists (h X : ℕ) (hx : X%9=4) :
    ∃ t : ℕ, t<3^h ∧ (2:ℕ)^(812+66*t) ≡ X [MOD 3^(h+2)] := by
  induction h with
  | zero =>
    refine ⟨0,by decide,?_⟩
    change (2:ℕ)^812 ≡ X [MOD 9]
    have hA : (2:ℕ)^812 ≡ 4 [MOD 9] := by
      rw [show (812:ℕ)=6*135+2 by decide,pow_add,pow_mul]
      have h6 : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
      simpa only [one_pow,one_mul] using (h6.pow 135).mul
        (show (2:ℕ)^2 ≡ 4 [MOD 9] from by decide)
    exact hA.trans (by change 4%9=X%9;rw [hx])
  | succ h ih =>
    obtain ⟨t,ht,hphase⟩ := ih
    obtain ⟨k,hk,hk3⟩ := unit_step h
    let M := (3:ℕ)^(h+2)
    let Y := (2:ℕ)^(812+66*t)
    have hM : 0<M := by dsimp [M];positivity
    have hm : M=3*3^(h+1) := by
      dsimp [M]
      rw [show h+2=h+1+1 by omega,pow_succ]
      ring
    have hm' : (3:ℕ)^((h+1)+2)=3*M := by
      dsimp [M]
      rw [show h+1+2=h+2+1 by omega,pow_succ]
      ring
    have hr : Y%M=X%M := hphase
    have hY3 : Y%3=1 := by
      have H : (2:ℕ)^(812+66*t) ≡ 1 [MOD 3] := by
        rw [show 812+66*t=2*(406+33*t) by omega,pow_mul]
        simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] from by decide).pow (406+33*t)
      exact H
    have hK : (Y*k)%3=2 := by rw [Nat.mul_mod,hY3,hk3]
    obtain ⟨j,hj,hq⟩ := digit_select (Y/M) (X/M) (Y*k) hK
    refine ⟨t+3^h*j,?_,?_⟩
    · rw [pow_succ]
      have hJ := Nat.mul_le_mul_left (3^h) (show j≤2 by omega)
      nlinarith only [ht,hJ]
    · rw [hm']
      have hexp : (2:ℕ)^(812+66*(t+3^h*j))=Y*(1+M*k)^j := by
        rw [show 812+66*(t+3^h*j)=(812+66*t)+(66*3^h)*j by ring,
          pow_add,pow_mul,hk]
      rw [hexp]
      have hlin : Y*(1+M*k)^j ≡ Y+M*(j*(Y*k)) [MOD 3*M] := by
        interval_cases j
        · simp [Nat.ModEq]
        · have he : Y*(1+M*k)^1=Y+M*(1*(Y*k)) := by ring
          rw [he]
        · have he : Y*(1+M*k)^2=Y+M*(2*(Y*k))+(3*M)*(Y*3^(h+1)*k^2) := by
            rw [hm]
            ring
          rw [he]
          change (Y+M*(2*(Y*k))+(3*M)*(Y*3^(h+1)*k^2))%(3*M) =
            (Y+M*(2*(Y*k)))%(3*M)
          rw [Nat.add_mod]
          have hd : ((3*M)*(Y*3^(h+1)*k^2))%(3*M)=0 :=
            Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩
          rw [hd,Nat.add_zero,Nat.mod_mod]
      apply hlin.trans
      have he : Y+M*(j*(Y*k))=Y%M+M*(Y/M+j*(Y*k)) := calc
        _ = (Y%M+M*(Y/M))+M*(j*(Y*k)) := by rw [Nat.mod_add_div]
        _ = _ := by ring
      change (Y+M*(j*(Y*k)))%(3*M)=X%(3*M)
      rw [he,affine_mod _ _ _ (Nat.mod_lt _ hM),hr,hq]
      have hh := affine_mod M (X%M) (X/M) (Nat.mod_lt _ hM)
      rw [Nat.mod_add_div] at hh
      exact hh.symm

/-- Every positive lift of the selected grade residue has the same
ternary phase; no enormous exponent is evaluated. -/
theorem phase_progression (h X t : ℕ)
    (ht : (2:ℕ)^(812+66*t) ≡ X [MOD 3^(h+2)]) (v : ℕ) :
    (2:ℕ)^(812+66*(t+3^h*v)) ≡ X [MOD 3^(h+2)] := by
  obtain ⟨k,hk,_⟩ := unit_step h
  have hh : (2:ℕ)^(66*3^h) ≡ 1 [MOD 3^(h+2)] := by
    rw [hk]
    change (1+3^(h+2)*k)%3^(h+2)=1%3^(h+2)
    rw [Nat.add_mod]
    have hz : (3^(h+2)*k)%3^(h+2)=0 := Nat.mod_eq_zero_of_dvd ⟨k,rfl⟩
    rw [hz,Nat.add_zero,Nat.mod_mod]
  have hexp : (2:ℕ)^(812+66*(t+3^h*v))=
      2^(812+66*t)*(2^(66*3^h))^v := by
    rw [←pow_mul,←pow_add]
    congr 1
    ring
  rw [hexp]
  simpa only [one_pow,mul_one] using ht.mul (hh.pow v)

#print axioms unit_step
#print axioms phase_exists
#print axioms phase_progression
end CollatzConjecture.PureTernaryPhaseLift
