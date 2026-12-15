import Mathlib

/-!
# Sanity lemmas for the Lau challenge definitions (n-d09529ef02)

The definitions below are copied verbatim from `Challenge/Basic.lean` of
AxiomMath/CollatzPositiveDensity at c2e1f71e5ac8, inside a namespace.
* `collatz_zero`: `collatz 0 = 0`.
* `reachWithin_zero_iff`: reaching within `0` steps means `n = target`.
* `collatzAccel_odd`: `collatzAccel n` is odd for every `n` (since `3n+1 ≠ 0`).
* `collatzDensity_pos`, `collatzDensityDep_pos` (`t ≥ 1`): both constants are positive.
* `collatzDensityDep_zero` and `not_coprime_zero_six`: at `t = 0` the constant is `0`,
  and `t = 0` is excluded by the coprimality hypothesis.
-/

namespace LauDefinitionSanity

def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

@[reducible]
def ReachWithin {α : Type*} (f : α → α) (target n : α) (steps : ℕ) : Prop :=
  ∃ r ≤ steps, f^[r] n = target

def collatzDensity : ℚ :=
  1 / 2 ^ 2 ^ 2 ^ 163

def collatzAccel (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

noncomputable def collatzDensityDep (t : ℕ) : ℝ :=
  1 / (t ^ (25 / 11 : ℝ) * 2 ^ 2 ^ 2 ^ 163)

theorem collatz_zero : collatz 0 = 0 := by
  unfold collatz; simp

theorem reachWithin_zero_iff {α : Type*} (f : α → α) (target n : α) :
    ReachWithin f target n 0 ↔ n = target := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain rfl : r = 0 := by omega
    simpa using h
  · intro h
    exact ⟨0, le_rfl, by simpa using h⟩

theorem odd_div_two_pow_padicValNat (m : ℕ) (hm : m ≠ 0) :
    Odd (m / 2 ^ padicValNat 2 m) := by
  have hf : m.factorization 2 = padicValNat 2 m := by
    first
      | exact (Nat.factorization_def m Nat.prime_two).trans (by first | rfl | (unfold padicValNat; simp [hm]) | simp [padicValNat, hm])
      | simp [Nat.factorization_def m Nat.prime_two, padicValNat, hm]
      | rw [Nat.factorization_def m Nat.prime_two]; unfold padicValNat; simp [hm]
  have hd : 2 ^ padicValNat 2 m ∣ m :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr (le_of_eq hf.symm)
  have hnd : ¬ 2 ^ (padicValNat 2 m + 1) ∣ m := fun h => by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp h
    omega
  have hm' : m = 2 ^ padicValNat 2 m * (m / 2 ^ padicValNat 2 m) :=
    (Nat.mul_div_cancel' hd).symm
  rw [Nat.odd_iff]
  by_contra hk
  have h2 : 2 ∣ m / 2 ^ padicValNat 2 m := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨j, hj⟩ := h2
  apply hnd
  refine ⟨j, ?_⟩
  calc m = 2 ^ padicValNat 2 m * (m / 2 ^ padicValNat 2 m) := hm'
    _ = 2 ^ (padicValNat 2 m + 1) * j := by rw [hj, pow_succ]; ring

theorem collatzAccel_odd (n : ℕ) : Odd (collatzAccel n) :=
  odd_div_two_pow_padicValNat (3 * n + 1) (by omega)

theorem collatzAccel_odd_of_odd (n : ℕ) (_hn : Odd n) : Odd (collatzAccel n) :=
  collatzAccel_odd n

theorem collatzDensity_pos : 0 < collatzDensity := by
  unfold collatzDensity; positivity

theorem collatzDensityDep_pos (t : ℕ) (ht : 1 ≤ t) : 0 < collatzDensityDep t := by
  unfold collatzDensityDep
  have : 0 < (t : ℝ) ^ (25 / 11 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast ht) _
  positivity

theorem collatzDensityDep_zero : collatzDensityDep 0 = 0 := by
  unfold collatzDensityDep
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num), zero_mul, div_zero]

theorem not_coprime_zero_six : ¬ Nat.Coprime 0 6 := by decide

theorem pos_of_coprime_six (t : ℕ) (ht : t.Coprime 6) : 1 ≤ t := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; exact absurd ht not_coprime_zero_six
  · exact h

end LauDefinitionSanity
