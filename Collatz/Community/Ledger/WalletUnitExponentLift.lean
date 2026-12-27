import Collatz.Community.Ledger.Wallet286TwoArms
namespace CollatzConjecture.WalletUnitExponentLift

theorem primitive (n : ℕ) : ∃ z:ℕ, 3^(2^(n+1))=1+2^(n+3)*(2*z+1) :=by
  induction n with
  | zero=>exact ⟨0,by decide⟩
  | succ n ih=>
    obtain ⟨z,eq⟩:=ih
    use z+2^(n+1)*(2*z+1)^2
    rw [show 2^(n+1+1)=2^(n+1)*2 by ring,pow_mul,eq,
      show 2^(n+1+3)=2^(n+3)*2 by ring,show n+3=(n+1)+2 by omega,pow_add]
    ring

theorem exponent (w n : ℕ) (small : w%8=1 ∨ w%8=3) :
    ∃ a b:ℕ, 3^a*w=1+2^(n+3)*b :=by
  induction n with
  | zero =>
    obtain h|h:=small
    · exact ⟨0,w/8,by norm_num;omega⟩
    · exact ⟨1,1+3*(w/8),by norm_num;omega⟩
  | succ n ih =>
    obtain ⟨a,b,eq⟩:=ih
    obtain eb|ob:=Nat.mod_two_eq_zero_or_one b
    · use a,b/2
      rw [eq,show 2^(n+1+3)=2^(n+3)*2 by ring, Nat.mul_assoc,show 2*(b/2)=b by omega]
    · obtain ⟨z,p⟩:=primitive n
      use a+2^(n+1),b/2+z+1+2^(n+2)*b*(2*z+1)
      rw [pow_add,show 3^a*3^(2^(n+1))*w=3^(2^(n+1))*(3^a*w) by ring,eq,p,
        show 2^(n+1+3)=2^(n+3)*2 by ring,show n+3=(n+2)+1 by omega,pow_succ]
      have odd:b=2*(b/2)+1:=by omega
      generalize b/2=u at *
      rw [odd];ring

theorem arbitrarily_large {n w : ℕ} (small : w%8=1 ∨ w%8=3) (bound : ℕ) :
    ∃ a≥bound, 3^a*w ≡ 1 [MOD 2^(n+3)] :=by
  obtain ⟨a,b,eq⟩:=exponent w n small
  obtain ⟨z,period⟩:=primitive n
  have one : 3^a*w ≡ 1 [MOD 2^(n+3)] :=by rw [eq];simp [Nat.ModEq,Nat.add_mod]
  have step : 3^(2^(n+1)) ≡ 1 [MOD 2^(n+3)] :=by rw [period];simp [Nat.ModEq,Nat.add_mod]
  refine ⟨a+2^(n+1)*bound,?_,?_⟩
  · have pp : 0<(2:ℕ)^(n+1):=by positivity
    have lo:=Nat.mul_le_mul_right bound (show 1≤2^(n+1) by omega)
    omega
  · rw [pow_add (3:ℕ) a _,pow_mul (3:ℕ) (2^(n+1)) bound,show 3^a*(3^(2^(n+1)))^bound*w=(3^a*w)*(3^(2^(n+1)))^bound by ring]
    simpa only [one_pow,one_mul] using one.mul (step.pow bound)

#print axioms arbitrarily_large
end CollatzConjecture.WalletUnitExponentLift
