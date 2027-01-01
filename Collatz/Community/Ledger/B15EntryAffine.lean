import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace B15EntryAffine

/-- The B15 entry orbit for a fixed odd parameter `Q` (in the application
`Q = 3 ^ r`). -/
def orbit (Q y₀ : ℤ) : ℕ → ℤ
  | 0 => y₀
  | m + 1 =>
      if Odd (orbit Q y₀ m) then (3 * orbit Q y₀ m - Q) / 2
      else orbit Q y₀ m / 2

/-- Number of odd positions among the first `m` orbit values. -/
def oddCount (Q y₀ : ℤ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => oddCount Q y₀ m + if Odd (orbit Q y₀ m) then 1 else 0

/-- The coefficient in the affine entry formula.  If the odd positions in
`m` steps are `j₁ < ... < jᵤ`, this is
`∑ s, 3 ^ (u - s) * 2 ^ jₛ` with `s` ranging over `1, ..., u`. -/
def coeff (Q y₀ : ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m,
    if Odd (orbit Q y₀ j) then
      (3 : ℤ) ^ (oddCount Q y₀ m - oddCount Q y₀ (j + 1)) * 2 ^ j
    else 0

theorem orbit_succ (Q y₀ : ℤ) (m : ℕ) :
    orbit Q y₀ (m + 1) =
      if Odd (orbit Q y₀ m) then (3 * orbit Q y₀ m - Q) / 2
      else orbit Q y₀ m / 2 := rfl

theorem oddCount_succ (Q y₀ : ℤ) (m : ℕ) :
    oddCount Q y₀ (m + 1) =
      oddCount Q y₀ m + if Odd (orbit Q y₀ m) then 1 else 0 := rfl

theorem two_mul_orbit_succ {Q y₀ : ℤ} (hQ : Odd Q) (m : ℕ) :
    2 * orbit Q y₀ (m + 1) =
      if Odd (orbit Q y₀ m) then 3 * orbit Q y₀ m - Q else orbit Q y₀ m := by
  rw [orbit_succ]
  by_cases h : Odd (orbit Q y₀ m)
  · rw [if_pos h, if_pos h]
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := hQ
    omega
  · rw [if_neg h, if_neg h]
    have : Even (orbit Q y₀ m) := Int.not_odd_iff_even.mp h
    obtain ⟨a, ha⟩ := this
    omega

theorem oddCount_mono {Q y₀ : ℤ} {a b : ℕ} (h : a ≤ b) :
    oddCount Q y₀ a ≤ oddCount Q y₀ b := by
  induction b with
  | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero h
      simp [this]
  | succ b ih =>
      by_cases hab : a ≤ b
      · have := ih hab
        rw [oddCount_succ]
        omega
      · have : a = b + 1 := by omega
        simp [this]

theorem coeff_succ {Q y₀ : ℤ} (m : ℕ) :
    coeff Q y₀ (m + 1) =
      if Odd (orbit Q y₀ m) then 3 * coeff Q y₀ m + 2 ^ m else coeff Q y₀ m := by
  unfold coeff
  rw [Finset.sum_range_succ]
  by_cases h : Odd (orbit Q y₀ m)
  · rw [if_pos h, if_pos h]
    have hcount : oddCount Q y₀ (m + 1) = oddCount Q y₀ m + 1 := by
      rw [oddCount_succ, if_pos h]
    rw [hcount]
    have hterm :
        (∑ j ∈ Finset.range m,
          if Odd (orbit Q y₀ j) then
            (3 : ℤ) ^ (oddCount Q y₀ m + 1 - oddCount Q y₀ (j + 1)) * 2 ^ j
          else 0) =
        3 * ∑ j ∈ Finset.range m,
          if Odd (orbit Q y₀ j) then
            (3 : ℤ) ^ (oddCount Q y₀ m - oddCount Q y₀ (j + 1)) * 2 ^ j
          else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjodd : Odd (orbit Q y₀ j)
      · rw [if_pos hjodd, if_pos hjodd]
        have hjle : j + 1 ≤ m := Finset.mem_range.mp hj
        have hle : oddCount Q y₀ (j + 1) ≤ oddCount Q y₀ m :=
          oddCount_mono hjle
        have hexp :
            oddCount Q y₀ m + 1 - oddCount Q y₀ (j + 1) =
              (oddCount Q y₀ m - oddCount Q y₀ (j + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · rw [if_neg hjodd, if_neg hjodd]
        ring
    rw [hterm]
    have hexp : oddCount Q y₀ m + 1 - oddCount Q y₀ (m + 1) = 0 := by
      rw [hcount]
      omega
    simp
  · rw [if_neg h, if_neg h]
    have hcount : oddCount Q y₀ (m + 1) = oddCount Q y₀ m := by
      rw [oddCount_succ, if_neg h]
      simp
    rw [hcount]
    simp

/-- Affine entry formula requested in `lean-b16275afab4b`
(jackrichardson, n-1bddfd37b1). -/
theorem affine_formula {Q y₀ : ℤ} (hQ : Odd Q) (m : ℕ) :
    (2 : ℤ) ^ m * orbit Q y₀ m =
      (3 : ℤ) ^ oddCount Q y₀ m * y₀ - Q * coeff Q y₀ m := by
  induction m with
  | zero => simp [orbit, oddCount, coeff]
  | succ m ih =>
      have hstep := two_mul_orbit_succ (Q := Q) (y₀ := y₀) hQ m
      have hcoeff := coeff_succ (Q := Q) (y₀ := y₀) m
      by_cases h : Odd (orbit Q y₀ m)
      · rw [if_pos h] at hstep hcoeff
        have hcount : oddCount Q y₀ (m + 1) = oddCount Q y₀ m + 1 := by
          rw [oddCount_succ, if_pos h]
        rw [hcoeff, hcount, pow_succ, pow_succ]
        linear_combination 3 * ih + (2 : ℤ) ^ m * hstep
      · rw [if_neg h] at hstep hcoeff
        have hcount : oddCount Q y₀ (m + 1) = oddCount Q y₀ m := by
          rw [oddCount_succ, if_neg h]
          simp
        rw [hcoeff, hcount, pow_succ]
        linear_combination ih + (2 : ℤ) ^ m * hstep

/-- If the orbit hits a multiple of `Q = 3 ^ r`, then `3 ^ r` divides
`3 ^ u * y₀`, where `u` is the number of odd positions.  This is the
divisibility form of `u + v₃(y₀) ≥ r` for nonzero `y₀`. -/
theorem pow_three_dvd_of_orbit_eq {r m : ℕ} {y₀ z : ℤ}
    (h : orbit (3 ^ r) y₀ m = z * 3 ^ r) :
    (3 : ℤ) ^ r ∣ (3 : ℤ) ^ oddCount (3 ^ r) y₀ m * y₀ := by
  have hQ : Odd ((3 : ℤ) ^ r) := by
    exact Odd.pow (by decide)
  have hform := affine_formula (Q := (3 : ℤ) ^ r) (y₀ := y₀) hQ m
  rw [h] at hform
  refine ⟨(2 : ℤ) ^ m * z + coeff (3 ^ r) y₀ m, ?_⟩
  linear_combination -hform

/-- Valuation consequence in elementary divisibility form: when `u ≤ r`,
hitting a multiple of `3 ^ r` forces `3 ^ (r - u) ∣ y₀`. -/
theorem pow_three_sub_dvd_of_orbit_eq {r m : ℕ} {y₀ z : ℤ}
    (hu : oddCount (3 ^ r) y₀ m ≤ r)
    (h : orbit (3 ^ r) y₀ m = z * 3 ^ r) :
    (3 : ℤ) ^ (r - oddCount (3 ^ r) y₀ m) ∣ y₀ := by
  obtain ⟨w, hw⟩ := pow_three_dvd_of_orbit_eq h
  set u := oddCount (3 ^ r) y₀ m with hu_def
  have hsplit : (3 : ℤ) ^ r =
      (3 : ℤ) ^ u * (3 : ℤ) ^ (r - u) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at hw
  have hcancel :
      (3 : ℤ) ^ oddCount (3 ^ r) y₀ m * y₀ =
        (3 : ℤ) ^ oddCount (3 ^ r) y₀ m *
          ((3 : ℤ) ^ (r - oddCount (3 ^ r) y₀ m) * w) := by
    linear_combination hw
  have hne : (3 : ℤ) ^ oddCount (3 ^ r) y₀ m ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨w, Int.eq_of_mul_eq_mul_left hne hcancel⟩

#print axioms affine_formula
#print axioms pow_three_sub_dvd_of_orbit_eq

end B15EntryAffine
