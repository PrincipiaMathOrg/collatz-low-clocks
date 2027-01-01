import Mathlib

/-!
# Matrix telescoping instantiation for the DonorMaxPN core

Part `lean-07146d9d5747`. Instantiates the landed
`DonorMaxPNTelescoping` signed-term core: with
`t j = μ ⬝ᵥ ((B^j * (B - R) * R^(m-1-j)) *ᵥ f)`, the sum of the `t j`
telescopes to the scalar deviation `μ ⬝ᵥ (B^m *ᵥ f) - μ ⬝ᵥ (R^m *ᵥ f)`,
hence `-N ≤ dev ≤ P` and `|dev| ≤ max P N` for `P, N` the positive and
negative masses of the `t j` exactly as in `DonorMaxPNTelescoping`.
No stochasticity, census constants, or donor selection.
-/

namespace DonorMatrixTelescoping

open Finset Matrix

variable {n : ℕ} (B R : Matrix (Fin n) (Fin n) ℝ) (μ f : Fin n → ℝ)

/-- Matrix telescoping identity, indexing as stated in the part:
`B^m - R^m = ∑ j < m, B^j * (B - R) * R^(m-1-j)`. -/
theorem pow_sub_pow_eq_sum (m : ℕ) :
    B ^ m - R ^ m =
      ∑ j ∈ range m, B ^ j * (B - R) * R ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [pow_one]
    · have hsplit :
          (∑ j ∈ range (m + 1), B ^ j * (B - R) * R ^ (m + 1 - 1 - j)) =
            (∑ j ∈ range m, B ^ j * (B - R) * R ^ (m - 1 - j)) * R +
              B ^ m * (B - R) := by
        rw [sum_range_succ]
        congr 1
        · rw [Finset.sum_mul]
          apply sum_congr rfl
          intro j hj
          rw [mem_range] at hj
          have : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
          rw [this, pow_succ]
          noncomm_ring
        · simp
      rw [hsplit, ← ih]
      have h1 : B ^ (m + 1) = B ^ m * B := pow_succ B m
      have h2 : R ^ (m + 1) = R ^ m * R := pow_succ R m
      rw [h1, h2]
      noncomm_ring

/-- Scalar deviation and its signed telescoping terms. -/
noncomputable def dev (m : ℕ) : ℝ :=
  μ ⬝ᵥ (B ^ m *ᵥ f) - μ ⬝ᵥ (R ^ m *ᵥ f)

noncomputable def term (m j : ℕ) : ℝ :=
  μ ⬝ᵥ ((B ^ j * (B - R) * R ^ (m - 1 - j)) *ᵥ f)

/-- Positive/negative masses, exactly as in `DonorMaxPNTelescoping`. -/
noncomputable def posMass (m : ℕ) : ℝ :=
  ∑ j ∈ range m, max (term B R μ f m j) 0

noncomputable def negMass (m : ℕ) : ℝ :=
  ∑ j ∈ range m, max (-term B R μ f m j) 0

theorem dev_eq_sum_term (m : ℕ) :
    dev B R μ f m =
      ∑ j ∈ range m, term B R μ f m j := by
  have h := pow_sub_pow_eq_sum B R m
  have hdev : dev B R μ f m =
      μ ⬝ᵥ ((B ^ m - R ^ m) *ᵥ f) := by
    rw [dev, sub_mulVec, dotProduct_sub]
  rw [hdev, h]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  rfl

/-- Asymmetric allowance and max bound for the deviation. -/
theorem dev_bounds (m : ℕ) :
    -negMass B R μ f m ≤ dev B R μ f m ∧
    dev B R μ f m ≤ posMass B R μ f m ∧
    |dev B R μ f m| ≤
      max (posMass B R μ f m) (negMass B R μ f m) := by
  rw [dev_eq_sum_term]
  have hP : ∑ j ∈ range m, term B R μ f m j ≤
      posMass B R μ f m :=
    sum_le_sum fun j _ => le_max_left _ _
  have hN : -negMass B R μ f m ≤
      ∑ j ∈ range m, term B R μ f m j := by
    rw [negMass, ← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    have h := le_max_left (-term B R μ f m j) 0
    linarith
  refine ⟨hN, hP, ?_⟩
  rw [abs_le]
  constructor <;> linarith [le_max_left (posMass B R μ f m)
    (negMass B R μ f m),
    le_max_right (posMass B R μ f m)
      (negMass B R μ f m)]

end DonorMatrixTelescoping
