import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

namespace CollatzConjecture.Row314JointCrestFactors

def unitFactor (a w : ℕ) : ℤ :=
  (4 : ℤ)^a * (if w % 4 = 1 then 1 else -1)

def readSmall (r : ℕ) : ℤ :=
  if r % 2 = 1 then (if r % 4 = 1 then 1 else -1)
  else if r % 4 = 2 then (if r % 8 = 2 then 4 else -4)
  else if r % 16 = 4 then 16 else -16

theorem read_unit (a w : ℕ) (odd : w % 2 = 1) (small : 2^a*w % 8 ≠ 0) :
    readSmall (2^a*w % 16) = unitFactor a w := by
  have bound : a ≤ 2 := by
    by_contra h
    obtain ⟨i, hi⟩ : ∃ i, a = 3+i := ⟨a-3,by omega⟩
    rw [hi,pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_assoc] at small
    omega
  interval_cases a <;> norm_num [readSmall,unitFactor] at * <;>
    split_ifs <;> omega

theorem split29 (x y : ℕ) (heads : y+444=27*x) : x%8≠0 ∨ y%8≠0 := by omega

theorem split31 (x y : ℕ) (heads : y+363=27*x) : x%2≠0 ∨ y%2≠0 := by omega

theorem native29 (t : ℕ) :
    (63298385234400 + 3^30*t)%8 ≠ 0 ∨ (1709056401328356 + 3^33*t)%8 ≠ 0 := by
  apply split29
  ring

theorem native31 (t : ℕ) :
    (433519661603268 + 3^31*t)%2 ≠ 0 ∨ (11705030863287873 + 3^34*t)%2 ≠ 0 := by
  apply split31
  ring

/-- For either odd head, the second dyadic digit is determined by whether the
even head has valuation one. -/
theorem odd_sign (x y : ℕ) (h : y%4=(3*x+1)%4) :
    (x%2=1 → (x%4=3 ↔ y%4=2)) ∧ (y%2=1 → (y%4=3 ↔ x%4=2)) := by
  omega

theorem native29_scaled (x y : ℕ) (h : y+444=27*x) (hx : x%4=0) :
    y%4=0 ∧ (y/4)%4=(3*(x/4)+1)%4 := by omega

theorem native31_mod4 (x y : ℕ) (h : y+363=27*x) :
    y%4=(3*x+1)%4 := by omega

#print axioms odd_sign
#print axioms native29_scaled
#print axioms native31_mod4
#print axioms read_unit
#print axioms native29
#print axioms native31
end CollatzConjecture.Row314JointCrestFactors
