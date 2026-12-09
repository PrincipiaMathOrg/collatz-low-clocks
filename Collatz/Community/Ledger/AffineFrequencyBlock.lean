import Mathlib

/-!
# Finite affine forcing in reduced-period frequency blocks

This proves the finite composition component of norm-comparison.md (2).
The recurrence and the twisted endpoint are explicit hypotheses.
-/

namespace CollatzConjecture.AffineFrequencyBlock

def prefixExponent (e : ℕ → ℕ) (L : ℕ) : ℕ :=
  ∑ t ∈ Finset.range L, e t

def blockForcing {R : Type*} [CommRing R] (e : ℕ → ℕ) (V : ℕ → R) (L : ℕ) : R :=
  ∑ i ∈ Finset.range L,
    (3 : R) ^ (L - 1 - i) * (2 : R) ^ (prefixExponent e i) * V i

section Ring
variable {R : Type*} [CommRing R]

theorem blockForcing_zero (e : ℕ → ℕ) (V : ℕ → R) :
    blockForcing e V 0 = 0 := by
  simp [blockForcing]

/-- The explicit finite forcing sum has the same last-step update as the recurrence. -/
theorem blockForcing_succ (e : ℕ → ℕ) (V : ℕ → R) (L : ℕ) :
    blockForcing e V (L + 1) =
      3 * blockForcing e V L + (2 : R) ^ (prefixExponent e L) * V L := by
  simp only [blockForcing, Finset.sum_range_succ, Nat.add_sub_cancel,
    Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hiL : i < L := Finset.mem_range.mp hi
  have he : L - i = (L - 1 - i) + 1 := by omega
  rw [he, pow_succ]
  ring

/-- Exact finite composition, without division or nonzero assumptions. -/
theorem affine_endpoint (e : ℕ → ℕ) (Y V : ℕ → R) (L : ℕ)
    (hrec : ∀ t < L, (2 : R) ^ (e t) * Y (t + 1) = 3 * Y t + V t) :
    (2 : R) ^ (prefixExponent e L) * Y L =
      (3 : R) ^ L * Y 0 + blockForcing e V L := by
  revert hrec
  induction L with
  | zero =>
    intro hrec
    simp [prefixExponent, blockForcing]
  | succ L ih =>
    intro hrec
    have hprev := ih (fun t ht => hrec t (Nat.lt_succ_of_lt ht))
    have hlast := hrec L (Nat.lt_succ_self L)
    have hE : prefixExponent e (L + 1) = prefixExponent e L + e L := by
      simp [prefixExponent, Finset.sum_range_succ]
    rw [hE, pow_add, pow_succ, blockForcing_succ]
    calc
      (2 : R) ^ (prefixExponent e L) * (2 : R) ^ (e L) * Y (L + 1) =
          (2 : R) ^ (prefixExponent e L) *
            ((2 : R) ^ (e L) * Y (L + 1)) := by ring
      _ = (2 : R) ^ (prefixExponent e L) * (3 * Y L + V L) := by rw [hlast]
      _ = 3 * ((2 : R) ^ (prefixExponent e L) * Y L) +
          (2 : R) ^ (prefixExponent e L) * V L := by ring
      _ = 3 * ((3 : R) ^ L * Y 0 + blockForcing e V L) +
          (2 : R) ^ (prefixExponent e L) * V L := by rw [hprev]
      _ = _ := by ring

/-- The fully expanded finite-sum statement. -/
theorem affine_endpoint_sum (e : ℕ → ℕ) (Y V : ℕ → R) (L : ℕ)
    (hrec : ∀ t < L, (2 : R) ^ (e t) * Y (t + 1) = 3 * Y t + V t) :
    (2 : R) ^ (∑ t ∈ Finset.range L, e t) * Y L =
      (3 : R) ^ L * Y 0 +
        ∑ i ∈ Finset.range L,
          (3 : R) ^ (L - 1 - i) *
            (2 : R) ^ (∑ t ∈ Finset.range i, e t) * V i := by
  exact affine_endpoint e Y V L hrec

/-- A twisted endpoint turns the affine formula into the frequency-block equation. -/
theorem twisted_endpoint (e : ℕ → ℕ) (Y V : ℕ → R) (L : ℕ) (η : R)
    (hrec : ∀ t < L, (2 : R) ^ (e t) * Y (t + 1) = 3 * Y t + V t)
    (hboundary : Y L = η * Y 0) :
    ((2 : R) ^ (prefixExponent e L) * η - (3 : R) ^ L) * Y 0 =
      blockForcing e V L := by
  have h := affine_endpoint e Y V L hrec
  rw [hboundary] at h
  linear_combination h

section Family
variable {ι : Type*} [Fintype ι]

/-- A fixed finite weighting of a family of scalar sequences. -/
def weighted (χ : ι → R) (Z : ι → ℕ → R) (t : ℕ) : R :=
  ∑ j, χ j * Z j t

/-- A common dyadic schedule permits any fixed finite weighting. -/
theorem weighted_recurrence (χ : ι → R) (e : ℕ → ℕ)
    (Y V : ι → ℕ → R) (L : ℕ)
    (hrec : ∀ j, ∀ t < L,
      (2 : R) ^ (e t) * Y j (t + 1) = 3 * Y j t + V j t) :
    ∀ t < L, (2 : R) ^ (e t) * weighted χ Y (t + 1) =
      3 * weighted χ Y t + weighted χ V t := by
  intro t ht
  unfold weighted
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    (2 : R) ^ (e t) * (χ j * Y j (t + 1)) =
        χ j * ((2 : R) ^ (e t) * Y j (t + 1)) := by ring
    _ = χ j * (3 * Y j t + V j t) := by rw [hrec j t ht]
    _ = 3 * (χ j * Y j t) + χ j * V j t := by ring

/-- The weighted family has the exact explicit finite forcing formula. -/
theorem weighted_affine_endpoint (χ : ι → R) (e : ℕ → ℕ)
    (Y V : ι → ℕ → R) (L : ℕ)
    (hrec : ∀ j, ∀ t < L,
      (2 : R) ^ (e t) * Y j (t + 1) = 3 * Y j t + V j t) :
    (2 : R) ^ (prefixExponent e L) * (∑ j, χ j * Y j L) =
      (3 : R) ^ L * (∑ j, χ j * Y j 0) +
        ∑ i ∈ Finset.range L,
          (3 : R) ^ (L - 1 - i) * (2 : R) ^ (prefixExponent e i) *
            (∑ j, χ j * V j i) := by
  exact affine_endpoint e (weighted χ Y) (weighted χ V) L
    (weighted_recurrence χ e Y V L hrec)

/-- The scalar boundary of the supplied weighting is retained as an explicit input. -/
theorem weighted_twisted_endpoint (χ : ι → R) (e : ℕ → ℕ)
    (Y V : ι → ℕ → R) (L : ℕ) (η : R)
    (hrec : ∀ j, ∀ t < L,
      (2 : R) ^ (e t) * Y j (t + 1) = 3 * Y j t + V j t)
    (hboundary : (∑ j, χ j * Y j L) = η * (∑ j, χ j * Y j 0)) :
    ((2 : R) ^ (prefixExponent e L) * η - (3 : R) ^ L) *
        (∑ j, χ j * Y j 0) =
      ∑ i ∈ Finset.range L,
        (3 : R) ^ (L - 1 - i) * (2 : R) ^ (prefixExponent e i) *
          (∑ j, χ j * V j i) := by
  exact twisted_endpoint e (weighted χ Y) (weighted χ V) L η
    (weighted_recurrence χ e Y V L hrec) hboundary

end Family


end Ring

#print axioms blockForcing_zero
#print axioms blockForcing_succ
#print axioms affine_endpoint
#print axioms affine_endpoint_sum
#print axioms twisted_endpoint

/-- The inverse-frequency version of the reduced-period block identity. -/
theorem frequency_block_identity
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (χ : ι → K) (e : ℕ → ℕ) (Y V : ι → ℕ → K) (L : ℕ) (ζ : K)
    (hrec : ∀ j, ∀ t < L,
      (2 : K) ^ (e t) * Y j (t + 1) = 3 * Y j t + V j t)
    (hboundary : (∑ j, χ j * Y j L) = ζ⁻¹ * (∑ j, χ j * Y j 0)) :
    ((2 : K) ^ (prefixExponent e L) * ζ⁻¹ - (3 : K) ^ L) *
        (∑ j, χ j * Y j 0) =
      ∑ i ∈ Finset.range L,
        (3 : K) ^ (L - 1 - i) * (2 : K) ^ (prefixExponent e i) *
          (∑ j, χ j * V j i) := by
  exact weighted_twisted_endpoint χ e Y V L ζ⁻¹ hrec hboundary

#print axioms weighted_recurrence
#print axioms weighted_affine_endpoint
#print axioms weighted_twisted_endpoint
#print axioms frequency_block_identity


end CollatzConjecture.AffineFrequencyBlock
