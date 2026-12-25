import Mathlib

/-!
# Halving counts at the extremes of a cycle

For a set `A` of odd naturals mapped into itself by `f` with `3z+1 = 2^(e z) f z`:
* the maximum `P` has `e P ≥ 2` (its successor is `≤ P`);
* any state `y` with `f y = P > 1` (the predecessor of the maximum) has `e y = 1`;
* any state `y` with `f y = m` (the predecessor of the minimum) has `e y ≥ 2`.
Together with `CycleMinCount.min_count_one` (`e m = 1` for `m > 1`).
-/

namespace CollatzConjecture.CycleExtremeCounts

theorem max_count_ge_two {A : Finset ℕ} {f e : ℕ → ℕ} {P : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hP : P ∈ A) (hmax : ∀ x ∈ A, x ≤ P) : 2 ≤ e P := by
  have hle := hmax (f P) (hA P hP)
  have hex := he P hP
  by_contra h
  push Not at h
  interval_cases hk : e P
  · simp at hex; omega
  · simp at hex; omega

theorem pred_max_count_one {A : Finset ℕ} {f e : ℕ → ℕ} {P y : ℕ}
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hy : y ∈ A) (hfy : f y = P) (hmax : ∀ x ∈ A, x ≤ P) (hP1 : 1 < P)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hPA : P ∈ A) :
    e y = 1 := by
  have hle := hmax y hy
  have hyo := hodd y hy
  have hPo := hodd P hPA
  have hex := he y hy
  rw [hfy] at hex
  rcases Nat.lt_or_ge (e y) 2 with hlt | hge
  · interval_cases hk : e y
    · simp at hex; omega
    · rfl
  · exfalso
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
    rw [hk, pow_add] at hex
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 4 * P ≤ 3 * y + 1 := by
      calc 4 * P ≤ 4 * (2 ^ k * P) := by nlinarith
        _ = 2 ^ 2 * 2 ^ k * P := by ring
        _ = 3 * y + 1 := hex.symm
    omega

theorem pred_min_count_ge_two {A : Finset ℕ} {f e : ℕ → ℕ} {m y : ℕ}
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hy : y ∈ A) (hfy : f y = m) (hmin : ∀ x ∈ A, m ≤ x) : 2 ≤ e y := by
  have hle := hmin y hy
  have hex := he y hy
  rw [hfy] at hex
  by_contra h
  push Not at h
  interval_cases hk : e y
  · simp at hex; omega
  · simp at hex; omega

end CollatzConjecture.CycleExtremeCounts
