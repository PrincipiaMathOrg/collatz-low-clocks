import Mathlib
import Collatz.Community.Ledger.WidePaidEnumeration

/-! Slope and floor constraints for the last affordable point of a wide-family path. -/
namespace CollatzConjecture.WidePaidPathGeometry
open WidePaidEnumeration WidePaidProgression

theorem strip_and_offset {B y j a : ℕ} (pos : 0 < y) (paid : 196609*y ≤ B)
    (band : 2*(B/196609)+1 ≤ 3*y) (clock : j ≤ y)
    (lo : 3^a*y ≤ 2^j*(9*B-1)) (hi : 2^j*(9*B-1) ≤ 3^a*(y+j)) :
    2^j ≤ 3^a ∧ 3^a ≤ (20*196609)*2^j ∧
      ∃ d ≤ j, (2^j*(9*B-1))/3^a = y+d := by
  have Upos : 0 < 9*B-1 := by omega
  have small : y+j ≤ 9*B-1 := by omega
  have large : 9*B-1 ≤ (20*196609)*y := by omega
  have slo := Nat.le_of_mul_le_mul_right (hi.trans (Nat.mul_le_mul_left (3^a) small)) Upos
  have sup : 3^a ≤ (20*196609)*2^j := by
    apply Nat.le_of_mul_le_mul_right _ pos
    exact lo.trans ((Nat.mul_le_mul_left (2^j) large).trans_eq (by ring))
  have power : 0 < (3:ℕ)^a := by positivity
  have low : y ≤ (2^j*(9*B-1))/3^a := (Nat.le_div_iff_mul_le power).mpr (by simpa only [Nat.mul_comm y] using lo)
  have top : (2^j*(9*B-1))/3^a ≤ y+j := by
    apply Nat.le_of_mul_le_mul_left _ power
    exact (Nat.mul_div_le (2^j*(9*B-1)) (3^a)).trans hi
  exact ⟨slo,sup,(2^j*(9*B-1))/3^a-y,by omega,by omega⟩

noncomputable def intercept (m j a : ℕ) : ℝ :=
  (2^j:ℝ)*((9*parent m (first m)-1 : ℕ):ℝ)/3^a

noncomputable def increment (m j a : ℕ) : ℝ := (2^j:ℝ)*9*(stride m:ℝ)/3^a

/-- Exact affine dependence of the upper endpoint's inverse envelope on the parent index. -/
theorem value_at {m : ℕ} (hm : 1 ≤ m) (j a t : ℕ) :
    intercept m j a + (t:ℝ)*increment m j a =
      ((2^j*(9*parent m (term m t)-1) : ℕ):ℝ)/(3^a:ℕ) := by
  rw [parent_at hm]
  have init : 0 < 9*parent m (first m) := by unfold parent; omega
  have affine : 9*(parent m (first m)+stride m*t)-1 = (9*parent m (first m)-1)+9*(stride m*t) := by rw [Nat.mul_add]; omega
  rw [affine]
  unfold intercept increment
  push_cast
  ring

/-- Reduction of the rotation slope on the actual parent stride. -/
theorem reduced_slope {m j a k : ℕ} (hm : 1 ≤ m) (hk : k ≤ 1000*m+109+j)
    (ha : 10*m+1 ≤ a) :
    increment m j a / ((2^k:ℕ):ℝ) =
      ((2^(1000*m+109+j-k):ℕ):ℝ) / ((3^(a-(10*m+1)):ℕ):ℝ) := by
  let e := 1000*m+109+j-k
  let v := a-(10*m+1)
  have two : (2:ℝ)^j * 2^(1000*m+109) = 2^e * 2^k := by rw [←pow_add,←pow_add]; congr 1; dsimp [e]; omega
  have split3 : 2+(10*m-1)+v = a := by dsimp [v]; omega
  have three : (9:ℝ)*3^(10*m-1)*3^v = 3^a := calc
    _ = ((3:ℝ)^2*3^(10*m-1))*3^v := by rw [show (3:ℝ)^2=9 by norm_num]
    _ = 3^a := by rw [←pow_add,←pow_add,split3]
  unfold increment stride
  push_cast
  change (2:ℝ)^j*9*(2^(1000*m+109)*3^(10*m-1))/3^a/2^k = 2^e/3^v
  rw [div_div,div_eq_div_iff (by positivity) (by positivity)]
  calc
    (2:ℝ)^j*9*(2^(1000*m+109)*3^(10*m-1))*3^v = (2^j*2^(1000*m+109))*(9*3^(10*m-1)*3^v) := by ring
    _ = 2^e*(3^a*2^k) := by rw [two,three]; ring

/-- The residue of the integer last source is exactly the residue counted by the rotation. -/
theorem floor_residue {m j a t y d J : ℕ} (hm : 1 ≤ m)
    (offset : (2^j*(9*parent m (term m t)-1))/3^a = y+d) :
    (⌊intercept m j a + (t:ℝ)*increment m j a⌋-(d:ℤ)) % (J:ℤ) = ((y%J:ℕ):ℤ) := by
  rw [value_at hm, Int.floor_div_natCast, Int.floor_natCast, ←Int.natCast_div, offset]
  simp

#print axioms strip_and_offset
#print axioms value_at
#print axioms reduced_slope
#print axioms floor_residue

end CollatzConjecture.WidePaidPathGeometry
