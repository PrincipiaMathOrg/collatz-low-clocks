import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # Odd runs of the shortcut map and the 2-adic valuation of `y + 1`

For `y + 1 = 2^m * u` with `u` odd, the shortcut map `T` (`n/2` or `(3n+1)/2`) takes exactly
`m` odd steps from `y` before the first even value: `T^i y + 1 = 3^i * 2^(m-i) * u` for `i ≤ m`.
This is the run-length/valuation link used by the block decomposition of closed words
(part lean-28a7b5c13476, note n-c320e555a9). -/

namespace CollatzConjecture
namespace OddRunValuation


theorem shortcut_odd {z : ℕ} (hz : Odd z) : shortcutStep z = (3 * z + 1) / 2 := by
  have : ¬ z % 2 = 0 := by rcases hz with ⟨k, rfl⟩; omega
  simp [shortcutStep, Nat.even_iff, this]

/-- Along the odd run, `T^i y + 1 = 3^i * 2^(m-i) * u`. -/
theorem iterate_add_one (m u : ℕ) (hu : Odd u) :
    ∀ i ≤ m, shortcutStep^[i] (2 ^ m * u - 1) + 1 = 3 ^ i * 2 ^ (m - i) * u := by
  have hpos : 1 ≤ 2 ^ m * u := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by positivity) (by rcases hu with ⟨k, rfl⟩; omega))
  intro i
  induction i with
  | zero => intro _; simp only [Function.iterate_zero, id, pow_zero, one_mul, Nat.sub_zero]; omega
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    set z := shortcutStep^[i] (2 ^ m * u - 1) with hzdef
    have hm : m - i = (m - (i + 1)) + 1 := by omega
    rw [hm, pow_succ] at h
    have hN : z + 1 = 2 * (3 ^ i * 2 ^ (m - (i + 1)) * u) := by rw [h]; ring
    have hN1 : 1 ≤ 3 ^ i * 2 ^ (m - (i + 1)) * u :=
      Nat.one_le_iff_ne_zero.mpr (by rcases hu with ⟨k, rfl⟩; positivity)
    rw [Function.iterate_succ_apply', ← hzdef,
      show 3 ^ (i + 1) * 2 ^ (m - (i + 1)) * u = 3 * (3 ^ i * 2 ^ (m - (i + 1)) * u) by ring]
    generalize 3 ^ i * 2 ^ (m - (i + 1)) * u = N at hN hN1 ⊢
    have hzo : Odd z := ⟨N - 1, by omega⟩
    rw [shortcut_odd hzo]
    omega

/-- The first `m` values of the run are odd. -/
theorem iterate_odd (m u : ℕ) (hu : Odd u) {i : ℕ} (hi : i < m) :
    Odd (shortcutStep^[i] (2 ^ m * u - 1)) := by
  have h := iterate_add_one m u hu i hi.le
  have hm : m - i = (m - (i + 1)) + 1 := by omega
  rw [hm, pow_succ] at h
  have hN1 : 1 ≤ 3 ^ i * 2 ^ (m - (i + 1)) * u :=
    Nat.one_le_iff_ne_zero.mpr (by rcases hu with ⟨k, rfl⟩; positivity)
  rw [show 3 ^ i * (2 ^ (m - (i + 1)) * 2) * u = 2 * (3 ^ i * 2 ^ (m - (i + 1)) * u) by ring] at h
  generalize 3 ^ i * 2 ^ (m - (i + 1)) * u = N at h hN1
  exact ⟨N - 1, by omega⟩

/-- After exactly `m` odd steps the value is even: `T^m y + 1 = 3^m * u` is odd. -/
theorem iterate_even (m u : ℕ) (hu : Odd u) : Even (shortcutStep^[m] (2 ^ m * u - 1)) := by
  have h := iterate_add_one m u hu m le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at h
  have ho : Odd (3 ^ m * u) := (Odd.pow (by decide)).mul hu
  rw [← h] at ho
  rcases ho with ⟨k, hk⟩
  exact ⟨k, by omega⟩

/-- Block form: the odd run from `y` with `v₂(y+1) = m` ends at
`3^m * (y + 1) / 2^m - 1`. -/
theorem run_end (m u : ℕ) (hu : Odd u) :
    2 ^ m * (shortcutStep^[m] (2 ^ m * u - 1) + 1) = 3 ^ m * (2 ^ m * u - 1 + 1) := by
  have h := iterate_add_one m u hu m le_rfl
  have hpos : 1 ≤ 2 ^ m * u :=
    Nat.one_le_iff_ne_zero.mpr (by rcases hu with ⟨k, rfl⟩; positivity)
  rw [h, Nat.sub_add_cancel hpos, Nat.sub_self, pow_zero]; ring

end OddRunValuation
end CollatzConjecture
