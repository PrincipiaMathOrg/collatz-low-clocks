import Mathlib

namespace CollatzConjecture.MarkedEnlargementCap

/-- Abstract core for lean-df1bd9f63245.
Types `(A, B)` with `A ≤ 8`, `B ≤ 2`; `p ≤ 8`, `q ≤ 2`;
`feas p q i j A B := min (p + i) 8 > A ∨ min (q + j) 2 > B`;
`cost I J i j := 2 ^ (i - I) * 3 ^ (j - J)` (Nat subtraction, i.e.
`2 ^ max 0 (i - I) * 3 ^ max 0 (j - J)`).
(1) The single witness `i = max I (8 - p)`, `j = max J (2 - q)` is
feasible for every type except `(8, 2)`, and its cost equals
`2 ^ (8 - p - I) * 3 ^ (2 - q - J)`.
(2) Sharpness: feasibility for both types `(7, 2)` and `(8, 1)`
forces `i ≥ 8 - p` and `j ≥ 2 - q`, so at `I = J = 0` the cost is
at least `2 ^ (8 - p) * 3 ^ (2 - q)`.
Identification with Marked/Shield pricing in situ is an explicit
unproved link, not established here. -/

def feas (p q i j A B : ℕ) : Prop :=
  min (p + i) 8 > A ∨ min (q + j) 2 > B

def cost (I J i j : ℕ) : ℕ :=
  2 ^ (i - I) * 3 ^ (j - J)

theorem witness_feasible {p q I J A B : ℕ}
    (hA : A ≤ 8) (hB : B ≤ 2) (hnot : ¬ (A = 8 ∧ B = 2)) :
    feas p q (max I (8 - p)) (max J (2 - q)) A B := by
  by_cases hA8 : A = 8
  · right
    have hB2 : B < 2 := by
      by_contra h
      push_neg at h
      exact hnot ⟨hA8, by omega⟩
    have hj : q + max J (2 - q) ≥ 2 := by
      have : 2 - q ≤ max J (2 - q) := le_max_right _ _
      omega
    omega
  · left
    have hA' : A < 8 := by omega
    have hi : p + max I (8 - p) ≥ 8 := by
      have : 8 - p ≤ max I (8 - p) := le_max_right _ _
      omega
    omega

theorem witness_cost (p q I J : ℕ) :
    cost I J (max I (8 - p)) (max J (2 - q))
      = 2 ^ (8 - p - I) * 3 ^ (2 - q - J) := by
  unfold cost
  congr 1 <;> congr 1 <;> omega

theorem enlargement_cap {p q I J A B : ℕ}
    (hA : A ≤ 8) (hB : B ≤ 2) (hnot : ¬ (A = 8 ∧ B = 2)) :
    ∃ i j, feas p q i j A B
      ∧ cost I J i j ≤ 2 ^ (8 - p - I) * 3 ^ (2 - q - J) := by
  exact ⟨max I (8 - p), max J (2 - q), witness_feasible hA hB hnot,
    le_of_eq (witness_cost p q I J)⟩

theorem sharp_i {p q i j : ℕ} (h : feas p q i j 7 2) : 8 - p ≤ i := by
  unfold feas at h
  rcases h with h | h
  · omega
  · omega

theorem sharp_j {p q i j : ℕ} (h : feas p q i j 8 1) : 2 - q ≤ j := by
  unfold feas at h
  rcases h with h | h
  · omega
  · omega

theorem sharp_cost {p q i j : ℕ}
    (h1 : feas p q i j 7 2) (h2 : feas p q i j 8 1) :
    2 ^ (8 - p) * 3 ^ (2 - q) ≤ cost 0 0 i j := by
  unfold cost
  simp only [Nat.sub_zero]
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by norm_num) (sharp_i h1)
  · exact Nat.pow_le_pow_right (by norm_num) (sharp_j h2)

end CollatzConjecture.MarkedEnlargementCap
