import Mathlib

/-!
# Aggregate contraction versus per-block contraction: sharp bound and countermodel

Source: findings note n-43b9b9a54b (context n-f628e2dd18).

Conventions (unnormalized live counts): blocks are indexed by a finite type; `a i = R_0(i)` is
the initial live count of block `i` and `b i = R_H(i)` its live count at the horizon.
`A = ∑ a`, `B = ∑ b`, aggregate ratio `ρ = B/A`, block ratio `r_i = b i / a i`,
initial share `s_i = a i / A`.

* `block_bound`: `r_i * s_i ≤ ρ` (Theorem 1), and `block_rate`: `ρ ≤ θ * s_i → r_i ≤ θ`.
* `countermodel`: with `N` blocks of initial mass 1, one block reaching `2^H` and the others 0,
  the sums are `N` and `2^H` and the bad block's ratio is exactly `2^H = ρ / s_0`
  (equality in Theorem 1).
* `depth_seven`: the instance `N = 256`, `H = 7`: sums `256` and `128 = 256/2`, bad ratio `128`.

Normalized shares (`R_d / 2^d`) give the same bound with `r_i` replaced by the share ratio.
Neither row-314 callback is discharged by this file.
-/

namespace CollatzConjecture.AggregatePerBlockSharpBound

open Finset

variable {ι : Type*} [Fintype ι]

/-- Theorem 1: `r_i * s_i ≤ ρ`. -/
theorem block_bound (a b : ι → ℚ) (hb : ∀ j, 0 ≤ b j) (hA : 0 < ∑ j, a j) (i : ι)
    (hai : 0 < a i) :
    (b i / a i) * (a i / ∑ j, a j) ≤ (∑ j, b j) / ∑ j, a j := by
  have e : (b i / a i) * (a i / ∑ j, a j) = b i / ∑ j, a j := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ hA.le
  exact single_le_sum (fun j _ => hb j) (mem_univ i)

/-- Corollary: an aggregate rate `ρ ≤ θ * s_i` forces the block rate `r_i ≤ θ`. -/
theorem block_rate (a b : ι → ℚ) (hb : ∀ j, 0 ≤ b j) (hA : 0 < ∑ j, a j) (i : ι)
    (hai : 0 < a i) (θ : ℚ) (h : (∑ j, b j) / (∑ j, a j) ≤ θ * (a i / ∑ j, a j)) :
    b i / a i ≤ θ := by
  have hs : 0 < a i / ∑ j, a j := div_pos hai hA
  have := (block_bound a b hb hA i hai).trans h
  exact le_of_mul_le_mul_right this hs

/-- The countermodel masses: `N+1` blocks of mass 1. -/
def mass (N : ℕ) : Fin (N+1) → ℚ := fun _ => 1

/-- The countermodel horizon counts: block 0 reaches `2^H`, all others die. -/
def alive (N H : ℕ) : Fin (N+1) → ℚ := fun i => if i = 0 then 2^H else 0

theorem mass_sum (N : ℕ) : ∑ j, mass N j = N+1 := by
  simp [mass]

theorem alive_sum (N H : ℕ) : ∑ j, alive N H j = 2^H := by
  simp [alive]

/-- Theorem 2: equality in Theorem 1, with bad ratio `2^H = ρ / s_0`. -/
theorem countermodel (N H : ℕ) :
    alive N H 0 / mass N 0 = 2^H ∧
    alive N H 0 / mass N 0 =
      ((∑ j, alive N H j) / ∑ j, mass N j) / (mass N 0 / ∑ j, mass N j) := by
  rw [mass_sum, alive_sum]
  have hN : (N:ℚ)+1 ≠ 0 := by positivity
  simp only [alive, mass, if_true, div_one]
  refine ⟨trivial, ?_⟩
  field_simp

/-- The depth-7 instance: 256 blocks, aggregate halving, bad block ratio 128. -/
theorem depth_seven :
    ∑ j, mass 255 j = 256 ∧ ∑ j, alive 255 7 j = 128 ∧
    (∑ j, alive 255 7 j) = (∑ j, mass 255 j) / 2 ∧ alive 255 7 0 / mass 255 0 = 128 := by
  refine ⟨by rw [mass_sum]; norm_num, by rw [alive_sum]; norm_num, ?_, ?_⟩
  · rw [mass_sum, alive_sum]; norm_num
  · rw [(countermodel 255 7).1]; norm_num

/-- Aggregate rate alone implies nothing per block: for any `ρ > 0` and horizon `H`, taking
`N+1 > 2^H/ρ` blocks gives aggregate ratio below `ρ` with a block of ratio `2^H`. -/
theorem no_aggregate_control (H : ℕ) (ρ : ℚ) (hρ : 0 < ρ) :
    ∃ N : ℕ, (∑ j, alive N H j) / (∑ j, mass N j) < ρ ∧ alive N H 0 / mass N 0 = 2^H := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2:ℚ)^H / ρ)
  refine ⟨N, ?_, (countermodel N H).1⟩
  rw [mass_sum, alive_sum, div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hρ).mp hN
  nlinarith

#print axioms block_bound
#print axioms block_rate
#print axioms countermodel
#print axioms depth_seven
#print axioms no_aggregate_control

end CollatzConjecture.AggregatePerBlockSharpBound
