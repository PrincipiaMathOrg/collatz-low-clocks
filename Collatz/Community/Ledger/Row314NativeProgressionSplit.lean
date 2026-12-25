import Mathlib.Init

namespace CollatzConjecture.Row314NativeProgressionSplit

/-- Join three consecutive ternary children at precisely the original progression. -/
theorem join {P : Nat → Prop} (r m : Nat)
    (zero : ∀ n, P (r + 3*m*n))
    (one : ∀ n, P (r+m + 3*m*n))
    (two : ∀ n, P (r+m+m + 3*m*n)) (n : Nat) : P (r+m*n) := by
  have reconstruct := Nat.mod_add_div n 3
  have expand : r+m*n = r + m*(n%3) + 3*m*(n/3) := by
    calc
      _ = r + m*(n%3 + 3*(n/3)) := congrArg (fun x => r+m*x) reconstruct.symm
      _ = _ := by simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm]
  rw [expand]
  rcases Nat.lt_trichotomy (n%3) 1 with h | h | h
  · have digit : n%3 = 0 := by omega
    simpa [digit] using zero (n/3)
  · simpa [h] using one (n/3)
  · have digit : n%3 = 2 := by omega
    simpa [digit, Nat.mul_succ, Nat.add_assoc] using two (n/3)

#print axioms join
end CollatzConjecture.Row314NativeProgressionSplit
