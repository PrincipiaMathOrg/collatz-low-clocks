import Collatz.Community.Ledger.ThreeRow314Price

namespace CollatzConjecture.Row314HelperRowWall

open ThreeRow224Price (Live)

theorem grade_pos {c : ℕ} (row : c % 288 ≠ 82) : 1 ≤ Row224FourHeights.grade c := by
  unfold Row224FourHeights.grade
  rw [if_neg row]
  split_ifs <;> decide

/-- A live helper outside row 314 costs at least `multiplier * L * c`. -/
theorem helper_floor {L : ℕ} {price : ℕ → ℕ} {multiplier c : ℕ} (lpos : 0 < L)
    (live : Live c) (row : c % 288 ≠ 82) :
    multiplier * (L * c) ≤ ThreeRow314Price.weight L price multiplier c := by
  rw [ThreeRow314Price.weight, ThreeRow224Price.at_live live]
  simp only [ThreeRow314Price.coefficient, if_neg row]
  have step : L ≤ L ^ Row224FourHeights.grade c := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ Row224FourHeights.grade c := Nat.pow_le_pow_right lpos (grade_pos row)
  calc multiplier * (L * c) = multiplier * L * c := (Nat.mul_assoc _ _ _).symm
    _ ≤ multiplier * L ^ Row224FourHeights.grade c * c :=
      Nat.mul_le_mul_right c (Nat.mul_le_mul_left multiplier step)

/-- Row wall: a live row-314 caller can only buy a live helper outside
row 314 that is smaller than the caller by the whole factor `L`. -/
theorem row_wall {L : ℕ} {price : ℕ → ℕ} {multiplier b c : ℕ} (lpos : 0 < L)
    (bound : ∀ n, price n ≤ multiplier)
    (liveB : Live b) (rowB : b % 288 = 82) (liveC : Live c) (rowC : c % 288 ≠ 82)
    (lt : ThreeRow314Price.weight L price multiplier c <
      ThreeRow314Price.weight L price multiplier b) :
    L * c < b := by
  rw [ThreeRow314Price.at_open314 liveB rowB] at lt
  have h1 : multiplier * (L * c) < multiplier * b :=
    calc multiplier * (L * c) ≤ ThreeRow314Price.weight L price multiplier c :=
          helper_floor lpos liveC rowC
      _ < price b * b := lt
      _ ≤ multiplier * b := Nat.mul_le_mul_right b (bound b)
  exact Nat.lt_of_mul_lt_mul_left h1

/-- Fixed-ratio form: a helper with `b ≤ K * c`, `K ≤ L`, is never below the caller. -/
theorem no_fixed_ratio_helper {L K : ℕ} {price : ℕ → ℕ} {multiplier b c : ℕ} (lpos : 0 < L)
    (bound : ∀ n, price n ≤ multiplier) (ratio : K ≤ L) (near : b ≤ K * c)
    (liveB : Live b) (rowB : b % 288 = 82) (liveC : Live c) (rowC : c % 288 ≠ 82) :
    ¬ ThreeRow314Price.weight L price multiplier c <
      ThreeRow314Price.weight L price multiplier b := by
  intro lt
  have h := row_wall lpos bound liveB rowB liveC rowC lt
  have : K * c ≤ L * c := Nat.mul_le_mul_right c ratio
  omega

end CollatzConjecture.Row314HelperRowWall
