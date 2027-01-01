import Mathlib

/-!
# Killed-gap measure: Doob/Azuma increment interface, slice 9

Part `lean-694b54315283`, staged remainder after
`KilledGapCoverCore` landed (note `n-12973e4f06`).

Increment interface: bounded increments have total displacement
at most horizon times bound (triangle inequality); squared
increment budget is at most horizon times squared bound; a
finite horizon attains its maximum partial displacement; and
zero-mean increments sum to zero total drift.  The concrete
Doob cylinder process is not instantiated here.

Explicit remaining, not proved here: Doob instantiation,
Azuma verification on the concrete process,
Borel-Cantelli/Hausdorff identification, exact critical
value `1 / 2`.  Collatz is not proved.
-/

namespace KilledGapDoobCore

/-- Bounded increments: total displacement bound. -/
theorem displacement_bound {n : ℕ} {d : ℕ → ℝ} {c : ℝ}
    (hc : ∀ i ∈ Finset.range n, |d i| ≤ c) :
    |∑ i ∈ Finset.range n, d i| ≤ n * c := by
  calc |∑ i ∈ Finset.range n, d i|
      ≤ ∑ i ∈ Finset.range n, |d i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, c := Finset.sum_le_sum hc
    _ = n * c := by simp

/-- Squared increment budget bound. -/
theorem variance_budget {n : ℕ} {d : ℕ → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ i ∈ Finset.range n, |d i| ≤ c) :
    ∑ i ∈ Finset.range n, (d i) ^ 2 ≤ n * c ^ 2 := by
  have h : ∑ i ∈ Finset.range n, (d i) ^ 2
      ≤ ∑ _i ∈ Finset.range n, c ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have h1 : (d i) ^ 2 = |d i| ^ 2 := by rw [sq_abs]
    rw [h1]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc i hi) 2
  simpa using h

/-- A finite horizon attains its maximum displacement. -/
theorem max_displacement_attained {n : ℕ} (hn : 0 < n)
    (d : ℕ → ℝ) :
    ∃ k ∈ Finset.range n, ∀ i ∈ Finset.range n, d i ≤ d k := by
  obtain ⟨k, hk, hmax⟩ :=
    Finset.exists_max_image (Finset.range n) d
      ⟨0, Finset.mem_range.mpr hn⟩
  exact ⟨k, hk, fun i hi => hmax i hi⟩

/-- Zero-drift increments have zero total. -/
theorem zero_drift_total {n : ℕ} {d : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.range n, d i = 0) :
    ∑ i ∈ Finset.range n, d i = 0 :=
  Finset.sum_eq_zero hd

/-- Increment budget splits over two horizons. -/
theorem budget_split {d : ℕ → ℝ} (m n : ℕ) :
    ∑ i ∈ Finset.range (m + n), (d i) ^ 2
      = (∑ i ∈ Finset.range m, (d i) ^ 2)
        + ∑ i ∈ Finset.range n, (d (m + i)) ^ 2 :=
  Finset.sum_range_add _ m n

end KilledGapDoobCore
