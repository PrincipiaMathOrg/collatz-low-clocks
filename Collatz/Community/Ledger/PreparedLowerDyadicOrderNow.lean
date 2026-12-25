import Collatz.Community.Ledger.PreparedQuotientPhase
import Collatz.Community.Ledger.SymbolicFiniteFailureNow

namespace CollatzConjecture.PreparedLowerDyadicOrderNow
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def F (n : ℕ) : ℤ := ((9:ℤ)^n-1)/8

theorem nine_scale (n : ℕ) : 8*F n=(9:ℤ)^n-1 := by
  have h : ∃ w : ℤ, (9:ℤ)^n=1+8*w := by
    induction n with
    | zero => exact ⟨0,by norm_num⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨1+9*w,?_⟩
      rw [pow_succ,hw]
      ring
  obtain ⟨w,hw⟩ := h
  unfold F
  rw [hw]
  omega

theorem nine_delta : SymbolicFiniteFailureNow.Delta F := by
  intro i v
  apply PreparedQuotientPhase.quotient_delta 9 1 1 0 (-1) F (by decide) (by decide) (by decide)
  intro n
  norm_num
  linarith [nine_scale n]

theorem nine_order (n m : ℕ) :
    (∃ z : ℤ, (9:ℤ)^n=1+2^(m+3)*z) ↔ n%2^m=0 := by
  have hz : F 0=0 := by norm_num [F]
  have hs := SymbolicFiniteFailureNow.delta_residue_iff F nine_delta m n 0
  simp only [hz,Nat.zero_mod,zero_add] at hs
  rw [←hs]
  have hp : (2:ℤ)^(m+3)=8*2^m := by rw [pow_add];norm_num;ring
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hp] at hz
    linarith [nine_scale n]
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hp]
    linarith [nine_scale n]

/-- Divisibility of the entire prepared lower arm, without evaluating
its huge ternary value. -/
theorem lower_order (t m : ℕ) :
    (∃ z : ℤ, (3:ℤ)^(808+66*t)=1+2^(m+3)*z) ↔ (404+33*t)%2^m=0 := by
  rw [show 808+66*t=2*(404+33*t) by omega,pow_mul]
  norm_num
  exact nine_order _ _

private theorem residue24 (t : ℕ) :
    (404+33*t)%16777216=0 ↔ t%16777216=8642796 := by
  constructor
  · intro h
    have hk : (404:ℤ)+33*(t:ℤ)=16777216*(((404+33*t)/16777216:ℕ):ℤ) := by exact_mod_cast (by omega : 404+33*t=16777216*((404+33*t)/16777216))
    let z : ℤ := 1016801*(((404+33*t)/16777216:ℕ):ℤ)-2*(t:ℤ)-17*1016801+2*8642796
    have hlin : (t:ℤ)=8642796+16777216*z := by dsimp only [z];linear_combination 1016801*hk
    have hm := congrArg (fun x : ℤ => x%16777216) hlin
    rw [Int.add_emod,Int.mul_emod] at hm
    norm_num at hm
    exact_mod_cast hm
  · intro h
    have hk : (t:ℤ)=8642796+16777216*((t/16777216:ℕ):ℤ) := by exact_mod_cast (by omega : t=8642796+16777216*(t/16777216))
    have hlin : (404:ℤ)+33*(t:ℤ)=16777216*(17+33*((t/16777216:ℕ):ℤ)) := by linarith
    have hm := congrArg (fun x : ℤ => x%16777216) hlin
    rw [Int.mul_emod] at hm
    norm_num at hm
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast hm)

private theorem residue26 (t : ℕ) :
    (404+33*t)%67108864=0 ↔ t%67108864=58974444 := by
  constructor
  · intro h
    have hk : (404:ℤ)+33*(t:ℤ)=67108864*(((404+33*t)/67108864:ℕ):ℤ) := by exact_mod_cast (by omega : 404+33*t=67108864*((404+33*t)/67108864))
    let z : ℤ := 34571233*(((404+33*t)/67108864:ℕ):ℤ)-17*(t:ℤ)-29*34571233+17*58974444
    have hlin : (t:ℤ)=58974444+67108864*z := by dsimp only [z];linear_combination 34571233*hk
    have hm := congrArg (fun x : ℤ => x%67108864) hlin
    rw [Int.add_emod,Int.mul_emod] at hm
    norm_num at hm
    exact_mod_cast hm
  · intro h
    have hk : (t:ℤ)=58974444+67108864*((t/67108864:ℕ):ℤ) := by exact_mod_cast (by omega : t=58974444+67108864*(t/67108864))
    have hlin : (404:ℤ)+33*(t:ℤ)=67108864*(29+33*((t/67108864:ℕ):ℤ)) := by linarith
    have hm := congrArg (fun x : ℤ => x%67108864) hlin
    rw [Int.mul_emod] at hm
    norm_num at hm
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast hm)

theorem lower27 (t : ℕ) :
    (∃ z : ℤ, (3:ℤ)^(808+66*t)=1+2^27*z) ↔ t%16777216=8642796 := by
  exact (lower_order t 24).trans (residue24 t)

theorem lower29 (t : ℕ) :
    (∃ z : ℤ, (3:ℤ)^(808+66*t)=1+2^29*z) ↔ t%67108864=58974444 := by
  exact (lower_order t 26).trans (residue26 t)

#print axioms nine_scale
#print axioms nine_delta
#print axioms nine_order
#print axioms lower_order
#print axioms lower27
#print axioms lower29
end CollatzConjecture.PreparedLowerDyadicOrderNow
