import Collatz.Community.Ledger.WalletPoleAffineWord
namespace CollatzConjecture.WalletPoleMixedCRT
private theorem inverse {d m : ℕ} (cop : d.Coprime m) (a : ℕ) :
    ∃ w, d*w ≡ a [MOD m] := by
  obtain ⟨base,zero,goal⟩:=Nat.chineseRemainder cop 0 a
  obtain ⟨w,eq⟩:=Nat.modEq_zero_iff_dvd.mp zero
  exact ⟨w,eq ▸ goal⟩
theorem addresses (k i j x y bound : ℕ) : ∃ w u v, 0<w ∧ bound≤w ∧
    3^k*w=x+1+2^i*u ∧ 2^k*w=y+1+3^j*v := by
  obtain ⟨a,ha⟩:=inverse ((by decide:Nat.Coprime 3 2).pow k i) (x+1)
  obtain ⟨b,hb⟩:=inverse ((by decide:Nat.Coprime 2 3).pow k j) (y+1)
  obtain ⟨c,ca,cb⟩:=Nat.chineseRemainder ((by decide:Nat.Coprime 2 3).pow i j) a b
  let height:=x+y+bound+2
  let w:=2^i*3^j*height+c
  have large : height≤w :=
    (Nat.le_mul_of_pos_left height (by positivity : 0<2^i*3^j)).trans (Nat.le_add_right _ _)
  have eq : w ≡ c [MOD 2^i*3^j] := Nat.ModEq.modulus_mul_add
  have modx := ((eq.of_dvd (dvd_mul_right _ _)).trans ca).mul_left (3^k)
  have mody := ((eq.of_dvd (dvd_mul_left _ _)).trans cb).mul_left (2^k)
  have lx : w≤3^k*w := Nat.le_mul_of_pos_left _ (by positivity)
  have ly : w≤2^k*w := Nat.le_mul_of_pos_left _ (by positivity)
  dsimp [height] at large
  obtain ⟨u,hu⟩:=(Nat.modEq_iff_exists_eq_add (by omega : x+1≤3^k*w)).mp (modx.trans ha).symm
  obtain ⟨v,hv⟩:=(Nat.modEq_iff_exists_eq_add (by omega : y+1≤2^k*w)).mp (mody.trans hb).symm
  exact ⟨w,u,v,by omega,by omega,hu,hv⟩
theorem middle {k w X Y : ℕ} (x : X+1=3^k*w) (y : Y+1=2^k*w) : 3^k*Y≤2^k*X := by
  have eq : 3^k*(Y+1)=2^k*(X+1) := by rw [x,y];ring
  simp only [Nat.mul_add,Nat.mul_one] at eq
  have h : 2^k≤3^k := Nat.pow_le_pow_left (by decide) _
  omega
#print axioms addresses
end CollatzConjecture.WalletPoleMixedCRT
