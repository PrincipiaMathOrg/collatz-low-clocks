import Collatz.Community.Ledger.WeightedCentreTwoOddTerminalCoreNow
import Collatz.Community.Ledger.WeightedCentreGradeDigitLiftNow

namespace CollatzConjecture.WeightedCentreTwoOddCongruenceNow
open Function
open WeightedCentreTwoOddTerminalCoreNow (two_odd)
open WeightedCentreGradeDigitLiftNow (cancel_phase)
set_option maxHeartbeats 5000000

/-- The cleared one-residue test actually realizes the two positive
inverse blocks and exact row residue. No divisibility condition on the
unknown original grade or its quotient is needed beyond the test. -/
theorem realize (M A x a j k : ℕ) (hA : A<M) (hx : 1<x) (ho : x%2=1)
    (hj : 0<j) (hjo : j%2=1) (hk : 0<k) (hK : 3≤a+j+k)
    (hm : 2^(a+j+k-1)*(3*x+1) ≡ 9*A+2^a*(2^k+3) [MOD 9*M]) :
    ∃ y : ℕ, x≤y ∧ y<2^(a+j+k-2)*x ∧
      y%M=A ∧ shortcutStep^[a+j+k] y=shortcutStep x := by
  let Z := shortcutStep x
  have hZ : 2*Z=3*x+1 := two_mul_shortcutStep_of_mod_two_eq_one ho
  let T := (2:ℕ)^j*Z
  let Q := (2:ℕ)^k*T
  let d := (2:ℕ)^k+3
  have j2 : (2:ℕ)≤2^j := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hj
  have k2 : (2:ℕ)≤2^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hk
  have bigT : 3≤T := by
    have e := Nat.mul_le_mul_right Z j2
    rw [hZ] at e
    change 3*x+1≤T at e
    omega
  have bigQ : d≤Q := by
    have e := Nat.mul_le_mul_left (2^k) bigT
    change 2^k*3≤Q at e
    dsimp [d]
    omega
  have eQ : 2^a*Q=2^(a+j+k-1)*(3*x+1) := calc
    _ = 2^(a+j+k)*Z := by dsimp [Q,T];rw [pow_add,pow_add];ring
    _ = _ := by
      conv_lhs => rw [show a+j+k=(a+j+k-1)+1 by omega,pow_succ]
      rw [←hZ]
      ring
  rw [←eQ] at hm
  change 2^a*Q ≡ 9*A+2^a*d [MOD 9*M] at hm
  have hm9 : (2^a*Q)%9=(9*A+2^a*d)%9 := by
    have eq : (2^a*Q)%(9*M)=(9*A+2^a*d)%(9*M) := hm
    have hh := congrArg (fun n : ℕ=>n%9) eq
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (9:ℕ) M),
      Nat.mod_mod_of_dvd _ (dvd_mul_right (9:ℕ) M)] at hh
    exact hh
  have hsub : 2^a*(Q-d)+2^a*d=2^a*Q := by rw [←Nat.mul_add,Nat.sub_add_cancel bigQ]
  rw [←hsub] at hm9
  have hd : 9∣2^a*(Q-d) := Nat.dvd_of_mod_eq_zero (by omega)
  have hu : 9∣Q-d := ((by decide : Nat.Coprime 9 2).pow_right a).dvd_of_dvd_mul_left hd
  obtain ⟨u,hu⟩ := hu
  have eU : 9*u+d=Q := by omega
  have eT : 2^k*(T-1)=9*u+3 := by
    have hh : 2^k*(T-1)+2^k=Q := calc
      _ = 2^k*(T-1)+2^k*1 := by rw [mul_one]
      _ = 2^k*((T-1)+1) := by rw [Nat.mul_add]
      _ = Q := by rw [Nat.sub_add_cancel (by omega : 1≤T)]
    dsimp [d] at eU
    omega
  have hv : 3∣2^k*(T-1) := ⟨3*u+1,by rw [eT];ring⟩
  have hv' : 3∣T-1 := ((by decide : Nat.Coprime 3 2).pow_right k).dvd_of_dvd_mul_left hv
  obtain ⟨v,hv⟩ := hv'
  have b1 : 3*v+1=2^j*Z := by change 3*v+1=T;omega
  have b2 : 3*u+1=2^k*v := by
    rw [hv,show (2:ℕ)^k*(3*v)=3*(2^k*v) by ring] at eT
    omega
  obtain ⟨hge,hcash,hhit⟩ := two_odd x v u a j k hx ho hj hjo hk hK b1 b2
  have ey : 9*(2^a*u)+2^a*d=2^a*Q := calc
    _ = 2^a*(9*u+d) := by ring
    _ = _ := by rw [eU]
  rw [←ey] at hm
  have hres := cancel_phase 9 M (2^a*u) A (2^a*d) (by decide) hm
  change (2^a*u)%M=A%M at hres
  rw [Nat.mod_eq_of_lt hA] at hres
  exact ⟨2^a*u,hge,hcash,hres,hhit⟩

#print axioms realize
end CollatzConjecture.WeightedCentreTwoOddCongruenceNow
