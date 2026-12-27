import Collatz.Community.Ledger.WalletHardDonorPlacing
namespace CollatzConjecture.WalletConsecutiveDigits
open WalletHardSharpSpine (a Head)
set_option maxHeartbeats 300000
theorem inner (A s j : ℕ) (odd : Odd s) :
    ∃ R<2^(j+3),∀ n,∃ u v,A+s*(R+2^(j+3)*n)=2^(j+1)*u ∧ 3^j*u=4*v+3 :=by
  obtain ⟨r,rb,b,run⟩:=WalletSuffixKernel.residue A s (j+1) odd
  have oo : Odd (3^j*s) :=(show Odd (3:ℕ) by decide).pow.mul odd
  obtain ⟨z,zb,d,dig⟩:=WalletSuffixKernel.residue (1+3^j*b) (3^j*s) 2 oo
  have cast : 2^(j+3)=2^(j+1)*4 :=by rw [show j+3=(j+1)+2 by omega,pow_add];rfl
  refine ⟨r+2^(j+1)*z,?_,?_⟩
  · rw [cast]
    calc
      _ < 2^(j+1)+2^(j+1)*z :=Nat.add_lt_add_right rb _
      _ = 2^(j+1)*(z+1) :=by ring
      _ ≤ _ :=Nat.mul_le_mul_left _ zb
  intro n
  let e:=z+4*n
  let w:=b+s*e
  have main:=run e
  have ep : 1+3^j*w=4*(d+3^j*s*n) :=by
    convert dig n using 1 <;> dsimp [w,e] <;> ring
  have plus : r+2^(j+1)*z+2^(j+3)*n=r+2^(j+1)*e :=by rw [cast];dsimp [e];ring
  have somepos : 0<d+3^j*s*n :=by omega
  refine ⟨w,d+3^j*s*n-1,?_,?_⟩
  · rw [plus];exact main
  · omega
theorem odd_height (k j seed m : ℕ) (odd : Odd m) :
    let h:=29+2*k
    ∃ R<2^(h+(j+3)),∀ n,∃ w u v,
      Head h (seed+m*(R+2^(h+(j+3))*n)) w ∧
      3+27*(3^(k+8)*w)=2^(j+1)*u ∧ 3^j*u=4*v+3 :=by
  dsimp only
  let h:=29+2*k
  let s:=3^44*m
  have os : Odd s:=(show Odd (3^44:ℕ) by decide +kernel).mul odd
  obtain ⟨r,rb,w0,run⟩:=WalletSuffixKernel.residue (a seed) s h os
  let g:=27*3^(k+8)
  have og : Odd g:=(show Odd (27:ℕ) by decide).mul (show Odd (3:ℕ) by decide).pow
  obtain ⟨z,zb,children⟩:=inner (3+g*w0) (g*s) j (og.mul os)
  refine ⟨r+2^h*z,?_,?_⟩
  · rw [pow_add 2 (29+2*k) (j+3)]
    calc
      _ < 2^h+2^h*z :=Nat.add_lt_add_right rb _
      _ = 2^h*(z+1) :=by ring
      _ ≤ _ :=Nat.mul_le_mul_left _ zb
  intro n
  let i:=z+2^(j+3)*n
  obtain ⟨u,v,eq,phase⟩:=children n
  refine ⟨w0+s*i,u,v,?_,?_,phase⟩
  · unfold Head
    rw [WalletHardSharpSpine.affine,←run i]
    dsimp [h,s,i];rw [pow_add 2 (29+2*k) (j+3)];ring
  · dsimp [g,i] at eq ⊢
    rw [←eq];ring
#print axioms inner
#print axioms odd_height
end CollatzConjecture.WalletConsecutiveDigits
