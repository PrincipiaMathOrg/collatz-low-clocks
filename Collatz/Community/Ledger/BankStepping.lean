import Mathlib.Tactic

namespace CollatzConjecture.BankStepping

/-- Excess DP step: next excess at state `j` is the minimum over
    predecessor states `i` in a nonempty finite set of
    `E i + cost i j`. -/
def dpStep {ι : Type*} (t : Finset ι) (ht : t.Nonempty) (E : ι → ℚ)
    (cost : ι → ι → ℚ) (j : ι) : ℚ :=
  t.inf' ht (fun i => E i + cost i j)

/-- Stepping upper bound: any single predecessor gives a bound. -/
theorem dpStep_le {ι : Type*} {t : Finset ι} {ht : t.Nonempty}
    {E : ι → ℚ} {cost : ι → ι → ℚ} {i j : ι} (hi : i ∈ t) :
    dpStep t ht E cost j ≤ E i + cost i j :=
  Finset.inf'_le _ hi

/-- Stepping lower bound: if every predecessor path costs at least
    `c`, the stepped excess is at least `c`. -/
theorem le_dpStep {ι : Type*} {t : Finset ι} {ht : t.Nonempty}
    {E : ι → ℚ} {cost : ι → ι → ℚ} {j : ι} {c : ℚ}
    (h : ∀ i ∈ t, c ≤ E i + cost i j) :
    c ≤ dpStep t ht E cost j :=
  Finset.le_inf' _ _ h

/-- Monotonicity: larger predecessor excesses give larger stepped
    excess (bank stepping preserves order). -/
theorem dpStep_mono {ι : Type*} {t : Finset ι} {ht : t.Nonempty}
    {E E' : ι → ℚ} {cost : ι → ι → ℚ} {j : ι}
    (h : ∀ i ∈ t, E i ≤ E' i) :
    dpStep t ht E cost j ≤ dpStep t ht E' cost j := by
  apply le_dpStep
  intro i hi
  have hle := dpStep_le (t := t) (ht := ht) (E := E) (cost := cost)
    (i := i) (j := j) hi
  have := h i hi
  linarith

/-- Two-step bound: stepping twice is bounded by any two-edge path. -/
theorem dpStep_two_le {ι : Type*} {t : Finset ι} {ht : t.Nonempty}
    {E : ι → ℚ} {cost : ι → ι → ℚ} {i k j : ι}
    (hi : i ∈ t) (hk : k ∈ t) :
    dpStep t ht (dpStep t ht E cost) cost j
      ≤ E i + cost i k + cost k j := by
  have h1 : dpStep t ht (dpStep t ht E cost) cost j
      ≤ dpStep t ht E cost k + cost k j :=
    dpStep_le (t := t) (ht := ht) (E := dpStep t ht E cost)
      (cost := cost) (i := k) (j := j) hk
  have h2 : dpStep t ht E cost k ≤ E i + cost i k :=
    dpStep_le (t := t) (ht := ht) (E := E) (cost := cost)
      (i := i) (j := k) hi
  linarith

end CollatzConjecture.BankStepping
