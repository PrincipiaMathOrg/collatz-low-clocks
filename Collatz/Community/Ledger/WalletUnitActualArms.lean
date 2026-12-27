import Collatz.Community.Ledger.WalletUnitDonorCone
import Collatz.Community.Ledger.WalletClockPaddingCore
namespace CollatzConjecture.WalletUnitActualArms
open WalletUnitDonorCone (depthOf)
open private scaled priced enough next_pow from Collatz.Community.Ledger.WalletUnitDonorCone
local notation "T" => shortcutStep

theorem endpoints {b h k : ℕ} (bp : 0<b) (lo : T^[h] b=1) (hi : T^[k] (9*b-1)=1)
    (C depth : ℕ) (t : ℕ) (tp : 0<t) :
    let M:=depthOf b h k C depth
    let x:=b+2^M*t
    ∃ i j,0<T^[i] x ∧ 0<T^[j] (9*x-1) ∧ C*(T^[i] x+1)<x ∧ C*(T^[j] (9*x-1)+1)<x :=by
  let H:=max h k
  let a:=H-h
  let c:=H-k
  let p:=shortcutOddCount h b
  let q:=shortcutOddCount k (9*b-1)
  let U:=2^a*3^p
  let V:=2^c*3^(q+2)
  let N:=2*(U+V)
  let A:=(C*(2+8*N)).log2+1
  let j:=max (3*A+2) (max depth (b.log2+1))
  let M:=H+3+2*j
  let x:=b+2^M*t
  change ∃ i j,0<T^[i] x ∧ 0<T^[j] (9*x-1) ∧ C*(T^[i] x+1)<x ∧ C*(T^[j] (9*x-1)+1)<x
  have hl : h+a=H :=by dsimp [H,a];omega
  have hu : k+c=H :=by dsimp [H,c];omega
  have low:=scaled b h a j t lo
  have high:=scaled (9*b-1) k c j (9*t) hi
  rw [hl] at low;rw [hu] at high
  have top : 9*x-1=(9*b-1)+2^M*(9*t) :=by dsimp only [x];rw [Nat.mul_add,Nat.mul_left_comm];omega
  change T^[h] x=1+4^j*(8*(U*t)) at low
  change T^[k] ((9*b-1)+2^M*(9*t))=1+4^j*(8*((2^c*3^q)*(9*t))) at high
  rw [←top,show (2^c*3^q)*(9*t)=V*t by dsimp only [V];rw [pow_add];ring] at high
  have roll (u : ℕ) : T^[2*j] (1+4^j*(8*(u*t)))=1+8*(3^j*t*u) :=by
    rw [show (4:ℕ)^j=2^(2*j) from (pow_mul 2 2 j).symm,
      WalletClockPaddingCore.repeat2 1 (Or.inl rfl)]
    ring
  have fee:=priced C N j A (next_pow _) (enough _ _ (by dsimp only [j];omega)) t
  have small : 4^j*t≤x :=by
    apply Nat.le_trans _ (Nat.le_add_left _ b)
    apply Nat.mul_le_mul_right
    rw [show (4:ℕ)^j=2^(2*j) from (pow_mul 2 2 j).symm]
    apply Nat.pow_le_pow_right (by decide);dsimp only [M];omega
  refine ⟨2*j+h,2*j+k,?_⟩
  simp only [Function.iterate_add_apply,low,high,roll]
  exact ⟨by omega,by omega,(fee U tp (by dsimp only [N];omega)).trans_le small,
    (fee V tp (by dsimp only [N];omega)).trans_le small⟩

#print axioms endpoints
end CollatzConjecture.WalletUnitActualArms
