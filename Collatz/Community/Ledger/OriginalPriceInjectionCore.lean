import Mathlib.Tactic
namespace CollatzConjecture.OriginalPriceInjectionCore
private theorem equal_scaled {x y i j : ℕ} (xrow : x%4=2) (yrow : y%4=2) (ij : i≤j)
    (eq : 2^i*x=2^j*y) : x=y := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ij
  rw [pow_add,Nat.mul_assoc] at eq
  have same:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) eq
  cases k with
  | zero => simpa using same
  | succ k =>
    have half : y=2*(y/2) := by omega
    have four : x=4*(2^k*(y/2)) := by calc
      x = 2^(k+1)*y := same
      _ = 2^(k+1)*(2*(y/2)) := congrArg (2^(k+1)*·) half
      _ = _ := by ring
    omega

theorem injective {K x y : ℕ} (kp : 0<K) (xr : x%4=2) (yr : y%4=2)
    {fx fy : ℕ} (xe : fx=x ∨ ∃ j,fx=K*(2^(j+1)*x))
    (ye : fy=y ∨ ∃ j,fy=K*(2^(j+1)*y)) (eq : fx=fy) : x=y := by
  have four (z j : ℕ) (h : z%4=2) : 4 ∣ K*(2^(j+1)*z) := by
    refine ⟨K*(2^j*(z/2)),?_⟩
    have half : z=2*(z/2) := by omega
    calc K*(2^(j+1)*z) = K*(2^(j+1)*(2*(z/2))) := congrArg (fun t=>K*(2^(j+1)*t)) half
         _ = _ := by ring
  rcases xe with rfl|⟨i,rfl⟩ <;> rcases ye with rfl|⟨j,rfl⟩
  · exact eq
  · have h:=four y j yr;omega
  · have h:=four x i xr;omega
  · have same:=Nat.eq_of_mul_eq_mul_left kp eq
    rcases le_total (i+1) (j+1) with h|h
    · exact equal_scaled xr yr h same
    · exact (equal_scaled yr xr h same.symm).symm
#print axioms injective
end CollatzConjecture.OriginalPriceInjectionCore
