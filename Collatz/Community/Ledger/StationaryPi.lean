import Mathlib.Tactic

namespace CollatzConjecture.StationaryPi

variable {n : ℕ} (π : Fin n → ℚ) (P : Fin n → Fin n → ℚ)

/-- Stationary recursion `π = π P` (row-vector convention). -/
def Stationary : Prop := ∀ j, π j = ∑ i, π i * P i j

/-- Kernel powers by recursion on the right. -/
def Ppow : ℕ → Fin n → Fin n → ℚ
  | 0 => fun i j => if i = j then 1 else 0
  | (m + 1) => fun i j => ∑ k, Ppow m i k * P k j

theorem stationary_pow (hπ : Stationary π P) :
    ∀ m j, π j = ∑ i, π i * Ppow P m i j := by
  intro m
  induction m with
  | zero =>
      intro j
      simp [Ppow]
  | succ m ih =>
      intro j
      calc π j = ∑ k, π k * P k j := hπ j
      _ = ∑ k, (∑ i, π i * Ppow P m i k) * P k j := by
          congr 1
          ext k
          rw [ih k]
      _ = ∑ i, π i * (∑ k, Ppow P m i k * P k j) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          ext i
          rw [Finset.mul_sum]
          congr 1
          ext k
          ring
      _ = ∑ i, π i * Ppow P (m + 1) i j := rfl

/-- Mass bound: a nonnegative stationary vector of total mass 1 has
    every coordinate at most 1. -/
theorem coord_le_one (hnn : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1)
    (j : Fin n) : π j ≤ 1 := by
  have h := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
  rw [hsum] at h
  exact h

/-- Scaled-integer bound: if `π i = a i / N` with `a i` nonnegative
    integers summing to `N`, each `a i ≤ N`; equivalently the scaled
    certificate entries are bounded by the scale. -/
theorem scaled_bound {N : ℕ} (a : Fin n → ℕ) (hsum : ∑ i, a i = N)
    (j : Fin n) : a j ≤ N := by
  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
    (Finset.mem_univ j)
  rw [hsum] at h
  exact h

/-- Digit recursion consequence: stationarity at every scale gives
    the same coordinate from every kernel power, so two scales'
    certificates must agree. -/
theorem scales_agree (hπ : Stationary π P) (m₁ m₂ : ℕ) (j : Fin n) :
    (∑ i, π i * Ppow P m₁ i j) = ∑ i, π i * Ppow P m₂ i j := by
  rw [← stationary_pow π P hπ m₁ j, ← stationary_pow π P hπ m₂ j]

end CollatzConjecture.StationaryPi
