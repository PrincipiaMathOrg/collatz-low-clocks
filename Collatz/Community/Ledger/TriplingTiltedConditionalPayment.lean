import Mathlib

/-! Conditional upper bound for inverse-word integrality at first economic
crossing. Reading an odd inverse consumes a ternary digit. An even inverse
preserves the available precision. A nonnegative superharmonic function
bounds the part of the tilted binary tree compatible with that address. -/
namespace CollatzConjecture.TriplingTiltedConditionalPayment

def evenAddress (d x : ℕ) := (2*x) % 3^d
def oddAddress (d x : ℕ) := ((2*x-1)/3) % 3^(d-1)
def allowsOdd (d x : ℕ) : Bool := decide (d=0 ∨ x%3=2)

def weight (m o : ℕ) : ℚ := (3:ℚ)^o/4^m

theorem weight_even (m o : ℕ) : weight (m+1) o = weight m o / 4 := by
  unfold weight
  rw [pow_succ]
  ring

theorem weight_odd (m o : ℕ) : weight (m+1) (o+1) = 3*weight m o / 4 := by
  unfold weight
  rw [pow_succ, pow_succ]
  ring

/-- The value at the stopping front is the free ternary cylinder mass. -/
theorem stop_price {a m o : ℕ} (pa : 0 < a) (gain : a*2^m ≤ 3^o) :
    (1:ℚ)/3^o ≤ weight m o/(a:ℚ)^2 := by
  have g : (a:ℚ)*2^m ≤ (3:ℚ)^o := by exact_mod_cast gain
  have sq := mul_self_le_mul_self (show (0:ℚ) ≤ (a:ℚ)*2^m by positivity) g
  have conv : (4:ℚ)^m = (2:ℚ)^m * 2^m := by rw [←mul_pow];norm_num
  unfold weight
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    1*((4:ℚ)^m*(a:ℚ)^2) = ((a:ℚ)*2^m)*((a:ℚ)*2^m) := by rw [conv]; ring
    _ ≤ _ := sq

/-- Finite free-cylinder upper sum over first hits which have read d
prescribed odd digits. Words stopping before reading the digits are omitted;
the next lemma states a sufficient condition ruling out any such word. -/
def stoppedMass (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, m,o,d,_ => if a*2^m ≤ 3^o ∧ d=0 then 1/(3:ℚ)^o else 0
  | t+1,m,o,d,x =>
    if a*2^m ≤ 3^o then (if d=0 then 1/(3:ℚ)^o else 0)
    else stoppedMass a t (m+1) o d (evenAddress d x) +
      (if allowsOdd d x then stoppedMass a t (m+1) (o+1) (d-1) (oddAddress d x) else 0)

theorem enough_digits {a d m o : ℕ} (room : (3:ℕ)^d < a*2^d) (odd_le : o ≤ m)
    (gain : a*2^m ≤ 3^o) : d < o := by
  by_contra! small
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le small
  have f : a*2^o ≤ 3^o := (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) odd_le)).trans gain
  have bad : a*2^(o+r) ≤ 3^(o+r) := by
    rw [pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul f (Nat.pow_le_pow_left (by decide) r)
  omega

/-- A bounded table of address weights is usable whenever it bounds one
more inverse move and equals one at depth zero. -/
theorem stopped_bound {F : ℕ → ℕ → ℚ} {a : ℕ} (pa : 0 < a)
    (nonneg : ∀ d x, 0 ≤ F d x) (base : ∀ x, F 0 x=1)
    (super : ∀ d x, F d (evenAddress d x)/4 +
       (if allowsOdd d x then 3*F (d-1) (oddAddress d x)/4 else 0) ≤ F d x)
    (t m o d x : ℕ) :
    stoppedMass a t m o d x ≤ (weight m o / (a:ℚ)^2) * F d x := by
  have zero {m o d x : ℕ} : (0:ℚ) ≤ (weight m o / (a:ℚ)^2) * F d x := by
    exact mul_nonneg (by unfold weight; positivity) (nonneg _ _)
  induction t generalizing m o d x with
  | zero =>
    rw [stoppedMass]
    split
    · rename_i g
      obtain ⟨gain,rfl⟩ := g
      rw [base,mul_one]
      exact stop_price pa gain
    · exact zero
  | succ t ih =>
    rw [stoppedMass]
    split
    · rename_i gain
      split
      · rename_i hz
        subst d
        rw [base,mul_one]
        exact stop_price pa gain
      · exact zero
    · let w := weight m o/(a:ℚ)^2
      have wp : 0≤w := by dsimp [w,weight];positivity
      have ev := ih (m+1) o d (evenAddress d x)
      rw [weight_even] at ev
      by_cases odd : allowsOdd d x=true
      · have od := ih (m+1) (o+1) (d-1) (oddAddress d x)
        rw [weight_odd] at od
        rw [ite_eq_left odd]
        have s := super d x
        rw [ite_eq_left odd] at s
        calc _ ≤ _ := add_le_add ev od
             _ = w*(F d (evenAddress d x)/4+3*F (d-1) (oddAddress d x)/4) := by dsimp [w];ring
             _ ≤ _ := mul_le_mul_of_nonneg_left s wp
      · rw [ite_eq_right odd,add_zero]
        have s := super d x
        rw [ite_eq_right odd,add_zero] at s
        calc _ ≤ _ := ev
             _ = w*(F d (evenAddress d x)/4) := by dsimp [w];ring
             _ ≤ _ := mul_le_mul_of_nonneg_left s wp

#print axioms stop_price
#print axioms enough_digits
#print axioms stopped_bound
end CollatzConjecture.TriplingTiltedConditionalPayment
