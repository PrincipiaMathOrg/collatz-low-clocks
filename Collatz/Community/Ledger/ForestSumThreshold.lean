import Mathlib

/-!
Finite-D threshold of the forest bound (n-af92170869):
`S D = Σ_{i ≤ D} (min(27·3^i, C(D,i)) + min(2187·3^i, C(D,i)))`.

Correction to the requested statement: `S 62 ≥ 2^62`
(`S 62 = 4651475824615086703 > 2^62 = 4611686018427387904`), so the threshold is
`D = 63`: `2^D ≤ S D` for all `D ≤ 62` and `S D < 2^D` for `63 ≤ D ≤ 100`.
-/

namespace CollatzConjecture.ForestSumThreshold

def term (D i : ℕ) : ℕ := min (27 * 3 ^ i) (D.choose i) + min (2187 * 3 ^ i) (D.choose i)

def S (D : ℕ) : ℕ := ∑ i ∈ Finset.range (D + 1), term D i

/-- Kernel-friendly form (binomial via descending factorial). -/
def termF (D i : ℕ) : ℕ :=
  min (27 * 3 ^ i) (D.descFactorial i / i.factorial) +
    min (2187 * 3 ^ i) (D.descFactorial i / i.factorial)

def SF (D : ℕ) : ℕ := ∑ i ∈ Finset.range (D + 1), termF D i

theorem S_eq_SF (D : ℕ) : S D = SF D := by
  simp only [S, SF, term, termF, Nat.choose_eq_descFactorial_div_factorial]

theorem S_lt_of_63_le {D : ℕ} (h1 : 63 ≤ D) (h2 : D ≤ 100) : S D < 2 ^ D := by
  have key : ∀ k < 38, SF (k + 63) < 2 ^ (k + 63) := by decide +kernel
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 63 := ⟨D - 63, by omega⟩
  rw [S_eq_SF]
  exact key k (by omega)

theorem pow_le_of_le_62 {D : ℕ} (h : D ≤ 62) : 2 ^ D ≤ S D := by
  have key : ∀ k < 63, 2 ^ k ≤ SF k := by decide +kernel
  rw [S_eq_SF]
  exact key D (by omega)

theorem S_60 : S 60 = 1199296194378158999 := by rw [S_eq_SF]; decide +kernel
theorem S_62 : S 62 = 4651475824615086703 := by rw [S_eq_SF]; decide +kernel
theorem S_63 : S 63 = 8953935743997373570 := by rw [S_eq_SF]; decide +kernel
theorem S_80 : S 80 = 795343779739472326148354 := by rw [S_eq_SF]; decide +kernel
theorem S_100 : S 100 = 514177608939228824237932455049 := by rw [S_eq_SF]; decide +kernel

/-- `D = 62` is not below threshold: the requested range must start at 63. -/
theorem not_lt_62 : ¬ S 62 < 2 ^ 62 := by rw [S_62]; norm_num

end CollatzConjecture.ForestSumThreshold
