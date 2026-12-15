import Collatz.Community.Ledger.MixedBundleTrajectory
namespace CollatzConjecture.MixedLateTernary
open Function

private theorem same_multiple {d m n : ℕ} (dm : d ∣ m) (dn : d ∣ n)
    (lo : m < n+d) (hi : n < m+d) : m=n := by
  obtain ⟨x,rfl⟩:=dm
  obtain ⟨y,rfl⟩:=dn
  by_cases small : x < y
  · have le:=Nat.mul_le_mul_left d (by omega : x+1 ≤ y)
    rw [Nat.mul_succ] at le;omega
  by_cases large : y < x
  · have le:=Nat.mul_le_mul_left d (by omega : y+1 ≤ x)
    rw [Nat.mul_succ] at le;omega
  rw [show x=y by omega]

private theorem odd3 (n : ℕ) : (3:ℕ)^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ,Nat.mul_mod,ih]

/-- An upper state after leaving the lifted minus-seventeen template
cannot acquire a ternary divisibility exponent exceeding its elapsed
clock by three. The proof uses the actual positive shortcut itinerary. -/
theorem upper_valuation (P q : ℕ) (size : q+3 ≤ P) :
    ¬3^(q+3) ∣ shortcutStep^[q] (3^P-17)+1 := by
  let V:=3^P-17
  let S:=shortcutSlope q V
  let x:=S*3^P
  let y:=2^q*(shortcutStep^[q] V+1)
  let d:=(3:ℕ)^(q+3)
  have pos:=Nat.pow_pos (by decide : 0 < (3:ℕ)) (n:=q)
  have pbig:=Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 3 ≤ P by omega)
  have f : V+17=3^P := by dsimp [V];omega
  have id : x=S*V+17*S := by dsimp only [x];rw [←f,Nat.mul_add];ring
  have cap : S ≤ 3^q := shortcutSlope_le_three_pow _ _
  obtain ⟨a,b⟩:=shortcutIterate_add_one_bounds q V
  change S*(V+1) ≤ y at a
  change y ≤ S*V+3^q at b
  have delta : d=3^q*27 := by dsimp [d];rw [pow_add];rfl
  have low : x < y+d := by rw [id,delta];rw [Nat.mul_add,Nat.mul_one] at a;omega
  have high : y < x+d := by rw [id,delta];omega
  intro hit
  have dx : d∣x := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 size) S
  have dy : d∣y := dvd_mul_of_dvd_right hit _
  have eq:=same_multiple dx dy low high
  cases q with
  | zero =>
    change shortcutSlope 0 V*3^P=2^0*(shortcutStep^[0] V+1) at eq
    simp only [shortcutSlope,pow_zero,one_mul,iterate_zero_apply] at eq
    omega
  | succ q =>
    have xo : x%2=1 := by dsimp [x,S];rw [shortcutSlope_eq_three_pow,←pow_add];exact odd3 _
    have ye : y%2=0 := by dsimp [y];rw [pow_succ];exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_left 2 _) _)
    omega
#print axioms upper_valuation
end CollatzConjecture.MixedLateTernary
