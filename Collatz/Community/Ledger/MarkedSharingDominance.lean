import Mathlib

namespace CollatzConjecture
namespace MarkedSharingDominance

/-- Abstract feasibility for an exempt type `(A, B)`, where `x = v₂(s)` and
`y = v₃(s)` are carried as plain naturals (only their capped sums matter):
`feas x y i j A B := min (x + i) 8 > A ∨ min (y + j) 2 > B`. -/
def feas (x y i j A B : ℕ) : Prop :=
  min (x + i) 8 > A ∨ min (y + j) 2 > B

/-- (1) Feasibility depends only on the capped type `(min A 8, min B 2)`. -/
theorem feas_capped (x y i j A B : ℕ) :
    feas x y i j A B ↔ feas x y i j (min A 8) (min B 2) := by
  unfold feas
  constructor
  · rintro (h | h)
    · exact Or.inl (lt_of_le_of_lt (min_le_left A 8) h)
    · exact Or.inr (lt_of_le_of_lt (min_le_left B 2) h)
  · rintro (h | h)
    · left
      by_cases hA : A ≤ 8
      · rwa [min_eq_left hA] at h
      · push Not at hA
        have h1 : min (x + i) 8 ≤ 8 := min_le_right _ _
        omega
    · right
      by_cases hB : B ≤ 2
      · rwa [min_eq_left hB] at h
      · push Not at hB
        have h1 : min (y + j) 2 ≤ 2 := min_le_right _ _
        omega

/-- (2) Dominance: feasibility for a larger type implies feasibility for any
componentwise smaller type. -/
theorem feas_dominance {x y i j A₁ B₁ A₂ B₂ : ℕ}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (h : feas x y i j A₂ B₂) :
    feas x y i j A₁ B₁ := by
  rcases h with h | h
  · exact Or.inl (lt_of_le_of_lt hA h)
  · exact Or.inr (lt_of_le_of_lt hB h)

/-- (3a) Monotonicity in `i`. -/
theorem feas_mono_i {x y i₁ i₂ j A B : ℕ} (hi : i₁ ≤ i₂)
    (h : feas x y i₁ j A B) : feas x y i₂ j A B := by
  rcases h with h | h
  · left
    have h1 : min (x + i₁) 8 ≤ min (x + i₂) 8 :=
      min_le_min (Nat.add_le_add_left hi x) le_rfl
    omega
  · exact Or.inr h

/-- (3b) Monotonicity in `j`. -/
theorem feas_mono_j {x y i j₁ j₂ A B : ℕ} (hj : j₁ ≤ j₂)
    (h : feas x y i j₁ A B) : feas x y i j₂ A B := by
  rcases h with h | h
  · exact Or.inl h
  · right
    have h1 : min (y + j₁) 2 ≤ min (y + j₂) 2 :=
      min_le_min (Nat.add_le_add_left hj y) le_rfl
    omega

/-- (3) Joint monotonicity in `(i, j)`. -/
theorem feas_mono {x y i₁ i₂ j₁ j₂ A B : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h : feas x y i₁ j₁ A B) :
    feas x y i₂ j₂ A B :=
  feas_mono_j hj (feas_mono_i hi h)

/-- (4) Corner cover: if every type in a finite list is feasible at some
`(i, j)` with `i ≤ I` and `j ≤ J`, then every type is feasible at the corner
`(I, J)`. -/
theorem feas_corner {x y I J : ℕ} {types : List (ℕ × ℕ)}
    (h : ∀ t ∈ types, ∃ i j, i ≤ I ∧ j ≤ J ∧ feas x y i j t.1 t.2) :
    ∀ t ∈ types, feas x y I J t.1 t.2 := by
  intro t ht
  obtain ⟨i, j, hi, hj, hfeas⟩ := h t ht
  exact feas_mono hi hj hfeas

/-- Dominated types are redundant: if a type is feasible at the corner, so is
every componentwise smaller type, at the same corner. -/
theorem feas_corner_dominated {x y I J A₁ B₁ A₂ B₂ : ℕ}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (h : feas x y I J A₂ B₂) :
    feas x y I J A₁ B₁ :=
  feas_dominance hA hB h

end MarkedSharingDominance
end CollatzConjecture
