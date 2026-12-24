import Mathlib

namespace CollatzConjecture
namespace FiniteClassAlgebra702a

/-- The `A`-step on residue representatives. -/
def A (r : ℕ) : ℕ := 4 * r + 1

/-- `r` is a `J`-lift of `x` modulo `2^k`: `4r + 1 ≡ x (mod 2^k)`. -/
def JLift (k x r : ℕ) : Prop := 4 * r + 1 ≡ x [MOD 2 ^ k]

/-- `r` is an `H`-lift of `x` modulo `2^k`: `2r ≡ x (mod 2^k)`. -/
def HLift (k x r : ℕ) : Prop := 2 * r ≡ x [MOD 2 ^ k]

/-- Odd `r` gives `4r + 1 ≡ 5 (mod 8)`, and `r` is a `J`-lift of `4r + 1`
modulo every `2^k`. -/
theorem odd_four_mul_add_one {r : ℕ} (hr : Odd r) :
    (4 * r + 1) % 8 = 5 ∧ ∀ k, JLift k (4 * r + 1) r := by
  obtain ⟨m, hm⟩ := hr
  constructor
  · omega
  · intro k
    exact Nat.ModEq.refl _

/-- Closed form for the `A`-orbit: `A^[n] r = 4^n * r + c` with
`3c + 1 = 4^n`, so `3 * A^[n] r + 1 = 4^n * (3r + 1)`. -/
theorem A_iterate_formula (n r : ℕ) :
    ∃ c, A^[n] r = 4 ^ n * r + c ∧ 3 * c + 1 = 4 ^ n := by
  induction n with
  | zero => exact ⟨0, by simp [A], by norm_num⟩
  | succ n ih =>
    obtain ⟨c, hc, hc3⟩ := ih
    refine ⟨4 * c + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hc]
      unfold A
      ring
    · have h : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
      omega

theorem three_mul_A_iterate_add_one (n r : ℕ) :
    3 * A^[n] r + 1 = 4 ^ n * (3 * r + 1) := by
  obtain ⟨c, hc, hc3⟩ := A_iterate_formula n r
  rw [hc]
  linear_combination hc3

/-- The `A`-orbit reaches the `-1/3` class modulo `2^k` once `k ≤ 2n`:
`3 * A^[n] r + 1 ≡ 0 (mod 2^k)`, for every starting `r`. -/
theorem A_iterate_reaches_neg_inv_three {k n r : ℕ} (h : k ≤ 2 * n) :
    3 * A^[n] r + 1 ≡ 0 [MOD 2 ^ k] := by
  rw [three_mul_A_iterate_add_one]
  apply Nat.modEq_zero_iff_dvd.mpr
  have h1 : (2 : ℕ) ^ k ∣ 4 ^ n := by
    rw [show (4 : ℕ) ^ n = 2 ^ (2 * n) by rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]]
    exact Nat.pow_dvd_pow 2 h
  exact Dvd.dvd.mul_right h1 _

/-- In at most `⌈k/2⌉` steps: with `n = (k + 1) / 2`, every `A`-orbit is in
the `-1/3` class modulo `2^k`. -/
theorem A_orbit_reaches_in_ceil_half (k r : ℕ) :
    3 * A^[(k + 1) / 2] r + 1 ≡ 0 [MOD 2 ^ k] :=
  A_iterate_reaches_neg_inv_three (by omega)

/-- The reached class is independent of the starting point: for `k ≤ 2n`,
`A^[n] r ≡ A^[n] r' (mod 2^k)`. -/
theorem A_iterate_independent {k n r r' : ℕ} (h : k ≤ 2 * n) :
    A^[n] r ≡ A^[n] r' [MOD 2 ^ k] := by
  obtain ⟨c, hc, hc3⟩ := A_iterate_formula n r
  obtain ⟨c', hc', hc3'⟩ := A_iterate_formula n r'
  have hcc : c = c' := by omega
  rw [hc, hc', ← hcc]
  have h1 : (2 : ℕ) ^ k ∣ 4 ^ n := by
    rw [show (4 : ℕ) ^ n = 2 ^ (2 * n) by rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]]
    exact Nat.pow_dvd_pow 2 h
  have h2 : 4 ^ n * r ≡ 4 ^ n * r' [MOD 2 ^ k] :=
    (Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right h1 r)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right h1 r')).symm
  exact Nat.ModEq.add_right c h2

/-- `H`-lifts of `2r` include `r` itself, modulo every `2^k`. -/
theorem hLift_self (k r : ℕ) : HLift k (2 * r) r :=
  Nat.ModEq.refl _

/-- The other `H`-lift: `r + 2^(k-1)` is also an `H`-lift of `2r` modulo
`2^k` for `k ≥ 1`. -/
theorem hLift_other {k r : ℕ} (hk : 1 ≤ k) :
    HLift k (2 * r) (r + 2 ^ (k - 1)) := by
  unfold HLift
  have h : 2 * (r + 2 ^ (k - 1)) = 2 * r + 2 ^ k := by
    have h1 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    omega
  rw [h]
  exact Nat.add_mod_right (2 * r) (2 ^ k)

end FiniteClassAlgebra702a
end CollatzConjecture
