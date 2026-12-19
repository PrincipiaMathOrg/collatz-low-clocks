import Mathlib

/-! # Arithmetic of a short word's endpoints: `3^o x = 2^S B - K`

A parity word of length `S` with `o` odd steps acts as `x ↦ (3^o x + K)/2^S`; read backwards,
an endpoint `B` comes from the integer start `x = (2^S B - K)/3^o`.  This file gives the
arithmetic part of the word-congruence theorem (lean-a640bbc17671), with `K` arbitrary:
the admissible endpoints `B` form one residue class mod `3^o`, every class is hit, and moving `B`
by `3^o m` moves the start by `2^S m` (so all starts share one residue mod `2^S`). -/

namespace CollatzConjecture
namespace WordCongruenceAP


theorem coprime (S o : ℕ) : IsCoprime ((3 : ℤ) ^ o) (2 ^ S) :=
  IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))

/-- The admissible endpoints form one residue class mod `3^o`. -/
theorem dvd_iff (S o : ℕ) (K B B₀ : ℤ) (h₀ : (3 : ℤ) ^ o ∣ 2 ^ S * B₀ - K) :
    (3 : ℤ) ^ o ∣ 2 ^ S * B - K ↔ (3 : ℤ) ^ o ∣ B - B₀ := by
  have e : 2 ^ S * B - K = 2 ^ S * (B - B₀) + (2 ^ S * B₀ - K) := by ring
  rw [e, dvd_add_left h₀]
  constructor
  · intro h; exact (coprime S o).dvd_of_dvd_mul_left h
  · intro h; exact dvd_mul_of_dvd_right h _

/-- Some endpoint is admissible for every `K`. -/
theorem exists_admissible (S o : ℕ) (K : ℤ) : ∃ B₀ : ℤ, (3 : ℤ) ^ o ∣ 2 ^ S * B₀ - K := by
  obtain ⟨a, b, hab⟩ := (coprime S o).symm
  exact ⟨a * K, ⟨-(b * K), by linear_combination K * hab⟩⟩

/-- Shifting the endpoint by `3^o m` shifts the start by `2^S m`. -/
theorem start_shift (S o : ℕ) (K B x m : ℤ) (hx : 3 ^ o * x = 2 ^ S * B - K) :
    3 ^ o * (x + 2 ^ S * m) = 2 ^ S * (B + 3 ^ o * m) - K := by
  linear_combination hx

/-- Two starts of the same word with endpoints `B`, `B'` agree mod `2^S`, and their difference
is `2^S (B' - B)/3^o`. -/
theorem start_diff (S o : ℕ) (K B B' x x' : ℤ) (hx : 3 ^ o * x = 2 ^ S * B - K)
    (hx' : 3 ^ o * x' = 2 ^ S * B' - K) : 3 ^ o * (x' - x) = 2 ^ S * (B' - B) ∧
      (2 : ℤ) ^ S ∣ x' - x := by
  have h : 3 ^ o * (x' - x) = 2 ^ S * (B' - B) := by linear_combination hx' - hx
  refine ⟨h, ?_⟩
  exact (coprime S o).symm.dvd_of_dvd_mul_left ⟨B' - B, by linear_combination h⟩

end WordCongruenceAP
end CollatzConjecture
