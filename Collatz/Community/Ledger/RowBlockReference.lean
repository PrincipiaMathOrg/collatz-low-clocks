import Mathlib

/-!
# Row-block assembled reference: stochasticity + telescoping maxPN bound

Part `lean-e05b1c7d09fb`. Abstract only, no Collatz kernel instantiation,
no numeric claim. Assembling a reference matrix row-wise from per-block
stochastic matrices gives a stochastic matrix, and the deviation against
any matrix `P` telescopes into signed terms whose positive/negative
masses bound it in `[-N, P]`, same typing as the single-donor reference.
-/

namespace RowBlockReference

open Finset Matrix

variable {n : ℕ} {ι : Type*} (block : Fin n → ι)
  (Rc : ι → Matrix (Fin n) (Fin n) ℝ)

/-- Row-block assembled reference: row `s` comes from block `block s`. -/
noncomputable def assembled : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s t => Rc (block s) s t

theorem assembled_apply (s t : Fin n) :
    assembled block Rc s t = Rc (block s) s t := rfl

/-- (1) The assembled reference is stochastic when every block matrix is. -/
theorem assembled_stochastic
    (hnonneg : ∀ c s t, 0 ≤ Rc c s t)
    (hrowsum : ∀ c s, ∑ t, Rc c s t = 1) :
    (∀ s t, 0 ≤ assembled block Rc s t) ∧
    ∀ s, ∑ t, assembled block Rc s t = 1 :=
  ⟨fun s t => hnonneg _ s t, fun s => hrowsum _ s⟩

variable (P : Matrix (Fin n) (Fin n) ℝ) (μ f : Fin n → ℝ) (H : ℕ)

/-- Signed telescoping terms against the assembled reference. -/
noncomputable def term (j : ℕ) : ℝ :=
  μ ⬝ᵥ ((P ^ j * (P - assembled block Rc) *
    assembled block Rc ^ (H - 1 - j)) *ᵥ f)

noncomputable def posMass : ℝ := ∑ j ∈ range H, max (term block Rc P μ f H j) 0
noncomputable def negMass : ℝ := ∑ j ∈ range H, max (-term block Rc P μ f H j) 0

theorem pow_sub_pow_eq_sum (A B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    A ^ m - B ^ m = ∑ j ∈ range m, A ^ j * (A - B) * B ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [pow_one]
    · have hsplit :
          (∑ j ∈ range (m + 1), A ^ j * (A - B) * B ^ (m + 1 - 1 - j)) =
            (∑ j ∈ range m, A ^ j * (A - B) * B ^ (m - 1 - j)) * B +
              A ^ m * (A - B) := by
        rw [sum_range_succ]
        congr 1
        · rw [Finset.sum_mul]
          apply sum_congr rfl
          intro j hj
          rw [mem_range] at hj
          have hidx : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
          rw [hidx, pow_succ]
          noncomm_ring
        · simp
      rw [hsplit, ← ih, pow_succ A m, pow_succ B m]
      noncomm_ring

/-- (2) Telescoping deviation identity and signed-mass bound. -/
theorem dev_telescoping_and_bounds :
    μ ⬝ᵥ (P ^ H *ᵥ f) - μ ⬝ᵥ (assembled block Rc ^ H *ᵥ f) =
      ∑ j ∈ range H, term block Rc P μ f H j ∧
    -negMass block Rc P μ f H ≤
      μ ⬝ᵥ (P ^ H *ᵥ f) - μ ⬝ᵥ (assembled block Rc ^ H *ᵥ f) ∧
    μ ⬝ᵥ (P ^ H *ᵥ f) - μ ⬝ᵥ (assembled block Rc ^ H *ᵥ f) ≤
      posMass block Rc P μ f H := by
  have hid : μ ⬝ᵥ (P ^ H *ᵥ f) - μ ⬝ᵥ (assembled block Rc ^ H *ᵥ f) =
      ∑ j ∈ range H, term block Rc P μ f H j := by
    have h := pow_sub_pow_eq_sum P (assembled block Rc) H
    have hdev : μ ⬝ᵥ (P ^ H *ᵥ f) -
        μ ⬝ᵥ (assembled block Rc ^ H *ᵥ f) =
        μ ⬝ᵥ ((P ^ H - assembled block Rc ^ H) *ᵥ f) := by
      rw [sub_mulVec, dotProduct_sub]
    rw [hdev, h, Matrix.sum_mulVec, dotProduct_sum]
    rfl
  refine ⟨hid, ?_, ?_⟩
  · rw [hid, negMass, ← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    have h := le_max_left (-term block Rc P μ f H j) 0
    linarith
  · rw [hid, posMass]
    exact sum_le_sum fun j _ => le_max_left _ _

end RowBlockReference
