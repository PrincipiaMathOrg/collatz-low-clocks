import Collatz.Ledger.ATGDigitCells

/-!
# Divisibility and mixed Frobenius energy

The residual is centered after subtracting the integer polynomial.
The whole integer correction is retained as a separate matrix.
-/

namespace CollatzConjecture.ATGDigitError
noncomputable section

open Finset ATGDigitBasis ATGDigitRank ATGDigitCells ATGCopiedParity

variable {m : ℕ}

def centered (r x : ℤ) : ℤ := (x + r) % (2*r) - r

theorem center_bound {r : ℤ} (hr : 0 < r) (x : ℤ) :
    -r ≤ centered r x ∧ centered r x < r := by
  have hp : 0 < 2*r := by omega
  have h := Int.emod_nonneg (x+r) hp.ne'
  have g := Int.emod_lt_of_pos (x+r) hp
  unfold centered
  omega

theorem center_zero {r : ℤ} (hr : 0 < r) : centered r 0 = 0 := by
  rw [centered, zero_add, Int.emod_eq_of_lt hr.le (by omega), sub_self]

theorem center_dvd (r x : ℤ) : 2*r ∣ x - centered r x := by
  refine ⟨(x+r)/(2*r), ?_⟩
  have h := Int.emod_add_mul_ediv (x+r) (2*r)
  unfold centered
  omega

def E (F : ℕ → ℤ) (D q : ℕ) : Table m :=
  fun i j => centered (2^(q-1)) (H F i j - Z F D i j)

def G (F : ℕ → ℤ) (D q : ℕ) : Table m :=
  H F - Z F D - E F D q

theorem fit (F : ℕ → ℤ) (D q : ℕ) (i : Row m) (j : Col m) :
    H F i j = Z F D i j + G F D q i j + E F D q i j := by
  simp only [G, Pi.sub_apply]
  ring

theorem divisible (F : ℕ → ℤ) (D : ℕ) {q : ℕ} (hq : 1 ≤ q) (i : Row m) (j : Col m) :
    (2:ℤ)^q ∣ G F D q i j := by
  have he : (2:ℤ)^q = 2*2^(q-1) := by rw [← pow_succ', Nat.sub_add_cancel hq]
  rw [he]
  exact center_dvd _ _

theorem vanish (F : ℕ → ℤ) (D q : ℕ) (i : Row m) (j : Col m)
    (h : price (site i j) ≤ D) : E F D q i j = 0 ∧ G F D q i j = 0 := by
  have he : E F D q i j = 0 := by
    rw [E, ATGDigitCells.exact F D i j h, sub_self, center_zero (by positivity)]
  refine ⟨he, ?_⟩
  simp [G, he, ATGDigitCells.exact F D i j h]

theorem square (F : ℕ → ℤ) (D q : ℕ) (i : Row m) (j : Col m) :
    E F D q i j ^ 2 ≤ ((2:ℤ)^(q-1))^2 := by
  have h := center_bound (r := (2:ℤ)^(q-1)) (by positivity) (H F i j - Z F D i j)
  unfold E
  exact sq_le_sq' h.1 h.2.le

/-- Exact count of all cells where the price cut allows a discrepancy. -/
def exceptions (m D : ℕ) : ℤ :=
  ∑ i : Row m, ∑ j : Col m, if D < price (site i j) then 1 else 0

theorem energy (m : ℕ) (F : ℕ → ℤ) (D q : ℕ) :
    Layout.energy (E F D q : Table m) ≤ ((2:ℤ)^(q-1))^2 * exceptions m D := by
  simp only [Layout.energy, exceptions, mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · rw [mul_one]
    exact square _ _ _ _ _
  · rename_i h
    simp [(vanish F D q i j (not_lt.mp h)).1]

theorem tail (m D : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (exceptions m D : ℝ) * z^D ≤ 32 * (2+z+z^2)^m := by
  rw [← cell_weight]
  unfold exceptions
  push_cast
  simp only [sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · rename_i h
    rw [one_mul]
    exact pow_le_pow_right₀ hz h.le
  · rw [zero_mul]
    exact pow_nonneg (zero_le_one.trans hz) _

/-- Valid at any positive integral precision. -/
theorem energy_tilt (m : ℕ) (F : ℕ → ℤ) (D q : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (Layout.energy (E F D q : Table m) : ℝ) * z^D ≤
      (2^(q-1):ℝ)^2 * (32 * (2+z+z^2)^m) := by
  have h : (Layout.energy (E F D q : Table m) : ℝ) ≤ (2^(q-1):ℝ)^2 * exceptions m D := by
    exact_mod_cast energy m F D q
  calc
    _ ≤ ((2^(q-1):ℝ)^2 * exceptions m D) * z^D :=
      mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hz) _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tail m D hz) (by positivity)

end
end CollatzConjecture.ATGDigitError

#print axioms CollatzConjecture.ATGDigitError.center_bound
#print axioms CollatzConjecture.ATGDigitError.center_zero
#print axioms CollatzConjecture.ATGDigitError.center_dvd
#print axioms CollatzConjecture.ATGDigitError.fit
#print axioms CollatzConjecture.ATGDigitError.divisible
#print axioms CollatzConjecture.ATGDigitError.vanish
#print axioms CollatzConjecture.ATGDigitError.square
#print axioms CollatzConjecture.ATGDigitError.energy
#print axioms CollatzConjecture.ATGDigitError.tail
#print axioms CollatzConjecture.ATGDigitError.energy_tilt
