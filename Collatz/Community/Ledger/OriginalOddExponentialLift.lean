import Collatz.Community.Ledger.OriginalDenseLadder
namespace CollatzConjecture.OriginalOddExponentialLift
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def term (c B t : ℕ):=c*B^t

theorem squares {B u : ℕ} (base : B=1+8*(2*u+1)) (d : ℕ) :
    ∃ k,B^(2^d)=1+2^(d+3)*(2*k+1) :=by
  induction d with
  | zero=>exact ⟨u,by simpa using base⟩
  | succ d ih=>
    obtain ⟨k,eq⟩:=ih
    refine ⟨k+2^(d+1)*(2*k+1)^2,?_⟩
    rw [pow_succ,pow_mul,eq]
    simp only [pow_add,pow_one];ring

theorem jump {B u c : ℕ} (base : B=1+8*(2*u+1)) (cp : Odd c) (d t : ℕ) :
    ∃ k,term c B (t+2^d)=term c B t+2^(d+3)*(2*k+1) :=by
  obtain ⟨k,h⟩:=squares base d
  have odd : Odd B :=by rw [base];exact ⟨4*(2*u+1),by ring⟩
  obtain ⟨v,hv⟩:=cp.mul (odd.pow (n:=t))
  refine ⟨v+k+2*v*k,?_⟩
  unfold term
  rw [pow_add,h,←Nat.mul_assoc,hv]
  ring

private theorem bridge {M x y z k : ℕ} (before : x≡y [MOD M]) (next : z=x+M*(2*k+1)) :
    x≡y [MOD 2*M] ∨ z≡y [MOD 2*M] :=by
  obtain ⟨t,eq⟩:=Nat.modEq_iff_dvd.mp before
  by_cases even : t%2=0
  · apply Or.inl
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨t/2,?_⟩
    calc
      _ = (M:ℤ)*t :=eq
      _ = (M:ℤ)*(2*(t/2)) :=congrArg _ (by omega)
      _ = _ :=by push_cast;ring
  · apply Or.inr
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨t/2-(k:ℤ),?_⟩
    rw [next];push_cast
    have parity : t=2*(t/2)+1 :=by omega
    nlinarith only [eq,congrArg (fun n : ℤ=>(M:ℤ)*n) parity]

theorem period {B u c : ℕ} (base : B=1+8*(2*u+1)) (d t z : ℕ) :
    term c B (t+2^d*z)≡term c B t [MOD 2^(d+3)] :=by
  obtain ⟨k,h⟩:=squares base d
  have one : B^(2^d)≡1 [MOD 2^(d+3)] :=by rw [h];exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
  have many:=(one.pow z).mul_left (term c B t)
  simpa only [term,pow_add,pow_mul,one_pow,Nat.mul_one,Nat.mul_assoc] using many

theorem lift {B u c : ℕ} (base : B=1+8*(2*u+1)) (cp : Odd c)
    {d r y : ℕ} (start : term c B r≡y [MOD 2^(d+3)]) (e : ℕ) :
    ∃ t,t≡r [MOD 2^d] ∧ term c B t≡y [MOD 2^(d+e+3)] :=by
  induction e with
  | zero=>exact ⟨r,Nat.ModEq.refl _,start⟩
  | succ e ih=>
    obtain ⟨t,sub,hit⟩:=ih
    obtain ⟨k,step⟩:=jump base cp (d+e) t
    have eq : 2^(d+(e+1)+3)=2*2^(d+e+3) :=by rw [show d+(e+1)+3=(d+e+3)+1 by omega,pow_succ];ring
    rw [eq]
    rcases bridge hit step with left|right
    · exact ⟨t,sub,left⟩
    · refine ⟨t+2^(d+e),?_,right⟩
      have div : 2^d∣2^(d+e) :=Nat.pow_dvd_pow _ (by omega)
      rw [pow_add]
      exact Nat.add_modulus_mul_modEq_iff.mpr sub
#print axioms lift
#print axioms period
end CollatzConjecture.OriginalOddExponentialLift
