import Mathlib

/-!
# Deficit identity for the drops of a closed-word block (n-c320e555a9)

Drops `b_0, …, b_{t-1} ≥ 2`, partial sums `P_j = b_0 + … + b_{j-1}`, `B = P_t`.
`F = ∑_{j<t} 3^(t-1-j) 2^(P_j) (2^(b_j-1) - 1)` satisfies `F = 2^B - 3^t - Def` with
`Def = ∑_{j<t} 3^(t-1-j) 2^(P_j) (2^(b_j-1) - 2) ≥ 0`, and `Def = 0` iff every drop is `2`.
-/

namespace CollatzConjecture.CycleBlockDeficit


open Finset

/-- Partial sums of the drops. -/
def P (b : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, b i

def Fsum (b : ℕ → ℕ) (t : ℕ) : ℤ :=
  ∑ j ∈ range t, 3 ^ (t - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 1)

def Def (b : ℕ → ℕ) (t : ℕ) : ℤ :=
  ∑ j ∈ range t, 3 ^ (t - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 2)

/-- Telescoping: `2^(P_t) - 3^t = ∑_{j<t} 3^(t-1-j) 2^(P_j) (2^(b_j) - 3)`. -/
theorem telescope (b : ℕ → ℕ) : ∀ t : ℕ,
    (2 : ℤ) ^ P b t - 3 ^ t = ∑ j ∈ range t, 3 ^ (t - 1 - j) * 2 ^ P b j * (2 ^ b j - 3)
  | 0 => by simp [P]
  | t + 1 => by
    have ih := telescope b t
    have hP : P b (t + 1) = P b t + b t := sum_range_succ _ _
    rw [sum_range_succ, hP, pow_add, pow_succ]
    have hs : ∑ j ∈ range t, (3 : ℤ) ^ (t + 1 - 1 - j) * 2 ^ P b j * (2 ^ b j - 3) =
        3 * ∑ j ∈ range t, (3 : ℤ) ^ (t - 1 - j) * 2 ^ P b j * (2 ^ b j - 3) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have : t + 1 - 1 - j = (t - 1 - j) + 1 := by have := mem_range.1 hj; omega
      rw [this, pow_succ]; ring
    rw [hs, ← ih, show t + 1 - 1 - t = 0 by omega, pow_zero]
    ring

/-- Deficit identity `F = 2^B - 3^t - Def`. -/
theorem F_eq (b : ℕ → ℕ) (t : ℕ) (hb : ∀ j < t, 1 ≤ b j) :
    Fsum b t = 2 ^ P b t - 3 ^ t - Def b t := by
  rw [telescope, Fsum, Def, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := hb j (mem_range.1 hj)
  have e : (2 : ℤ) ^ b j = 2 * 2 ^ (b j - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e]; ring

theorem Def_nonneg (b : ℕ → ℕ) (t : ℕ) (hb : ∀ j < t, 2 ≤ b j) : 0 ≤ Def b t := by
  apply sum_nonneg
  intro j hj
  have h := hb j (mem_range.1 hj)
  have : (2 : ℤ) ≤ 2 ^ (b j - 1) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (b j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have : (0 : ℤ) ≤ 2 ^ (b j - 1) - 2 := by linarith
  positivity

theorem Def_eq_zero_iff (b : ℕ → ℕ) (t : ℕ) (hb : ∀ j < t, 2 ≤ b j) :
    Def b t = 0 ↔ ∀ j < t, b j = 2 := by
  have hterm : ∀ j ∈ range t, (0 : ℤ) ≤ 3 ^ (t - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 2) := by
    intro j hj
    have h := hb j (mem_range.1 hj)
    have : (2 : ℤ) ≤ 2 ^ (b j - 1) := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (b j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0 : ℤ) ≤ 2 ^ (b j - 1) - 2 := by linarith
    positivity
  rw [Def, sum_eq_zero_iff_of_nonneg hterm]
  constructor
  · intro h j hj
    have h0 := h j (mem_range.2 hj)
    have hpos : (0 : ℤ) < 3 ^ (t - 1 - j) * 2 ^ P b j := by positivity
    have h1 : (2 : ℤ) ^ (b j - 1) - 2 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hpos.ne'
      · exact h
    have h2 : (2 : ℤ) ^ (b j - 1) = 2 ^ 1 := by linarith
    have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2 : 2 ^ (b j - 1) = 2 ^ 1)
    have := hb j hj
    omega
  · intro h j hj
    rw [h j (mem_range.1 hj)]; norm_num

end CollatzConjecture.CycleBlockDeficit
