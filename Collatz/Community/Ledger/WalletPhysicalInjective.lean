import Mathlib
namespace CollatzConjecture.WalletPhysicalInjective
def Shape (K b w : ℕ) : Prop := w=b ∨ ∃ e,0<e ∧ w=K*(2^e*b)

private theorem div4 {b e : ℕ} (row : b%4=2) (positive : 0<e) : 4∣2^e*b :=by
  cases e with
  | zero => omega
  | succ e =>
    rw [pow_succ,Nat.mul_assoc]
    exact dvd_mul_of_dvd_right (show 4∣2*b from ⟨b/2,by omega⟩) _

private theorem impossible {a b i j : ℕ} (x : a%4=2) (y : b%4=2) (lt : i < j)
    (eq : 2^i*a=2^j*b) : False :=by
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le lt.le
  have kp : 0<k :=by omega
  rw [hk,pow_add,Nat.mul_assoc] at eq
  have same : a=2^k*b := Nat.eq_of_mul_eq_mul_left (by positivity) eq
  have bad := div4 y kp
  rw [←same] at bad;omega

theorem injective {K a b w : ℕ} (kp : 0<K) (x : a%4=2) (y : b%4=2)
    (l : Shape K a w) (r : Shape K b w) : a=b :=by
  rcases l with h|⟨i,ip,h⟩ <;> rcases r with g|⟨j,jp,g⟩
  · omega
  · have d : 4∣K*(2^j*b) := dvd_mul_of_dvd_right (div4 y jp) _
    omega
  · have d : 4∣K*(2^i*a) := dvd_mul_of_dvd_right (div4 x ip) _
    omega
  · have eq := Nat.eq_of_mul_eq_mul_left kp (h.symm.trans g)
    by_cases u : i < j
    · exact (impossible x y u eq).elim
    by_cases v : j < i
    · exact (impossible y x v eq.symm).elim
    obtain rfl : i=j :=by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) eq
#print axioms injective
end CollatzConjecture.WalletPhysicalInjective
