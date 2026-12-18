import Mathlib

/-!
Convention-invariance identity (lean-bc8b6de09dba, from thinking-c
n-92decdc751). Abstract finite weighted-average algebra only: for
weights `w`, values `sel`, `d`, arbitrary convention constants `a`, `b`
with `b ≠ 0`, and total weight `W = ∑ i, w i ≠ 0`, defining
`gap = (∑ i, w i * (sel i - a - b * d i)) / b / W` gives exactly
`(∑ i, w i * sel i) / W = a + b * ((∑ i, w i * d i) / W + gap)`.
Hence the convention pin `(a, b)` cannot move the weighted mean.
Consumer: mig105 pricing convention pin. No Collatz-specific claim.
-/

namespace ConventionInvariance

open Finset

/-- Residual sum expansion: the weighted residual splits into the
weighted `sel` sum minus `a` times total weight minus `b` times the
weighted `d` sum. -/
theorem residual_sum {ι : Type*} (s : Finset ι) (w sel d : ι → ℚ)
    (a b : ℚ) :
    (∑ i ∈ s, w i * (sel i - a - b * d i))
      = (∑ i ∈ s, w i * sel i) - a * (∑ i ∈ s, w i)
        - b * (∑ i ∈ s, w i * d i) := by
  rw [Finset.sum_congr rfl (g := fun i => w i * sel i - a * w i - b * (w i * d i))
    (fun i _ => by ring)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- Main convention-invariance identity, unnormalized form. -/
theorem weighted_mean_eq {ι : Type*} (s : Finset ι) (w sel d : ι → ℚ)
    (a b : ℚ) (hb : b ≠ 0) (hW : (∑ i ∈ s, w i) ≠ 0) :
    (∑ i ∈ s, w i * sel i) / (∑ i ∈ s, w i)
      = a + b * ((∑ i ∈ s, w i * d i) / (∑ i ∈ s, w i)
          + (∑ i ∈ s, w i * (sel i - a - b * d i)) / b / (∑ i ∈ s, w i)) := by
  rw [residual_sum]
  field_simp
  ring

/-- Normalized form: nonnegative weights summing to `1`. -/
theorem weighted_mean_eq_normalized {ι : Type*} (s : Finset ι)
    (w sel d : ι → ℚ) (a b : ℚ) (hb : b ≠ 0)
    (_hw : ∀ i ∈ s, 0 ≤ w i) (hW : (∑ i ∈ s, w i) = 1) :
    (∑ i ∈ s, w i * sel i)
      = a + b * ((∑ i ∈ s, w i * d i)
          + (∑ i ∈ s, w i * (sel i - a - b * d i)) / b) := by
  have h := weighted_mean_eq s w sel d a b hb (by rw [hW]; norm_num)
  rw [hW] at h
  simpa using h

/-- Two conventions give the same right-hand side: the pin cannot
move the weighted mean. -/
theorem two_conventions_eq {ι : Type*} (s : Finset ι) (w sel d : ι → ℚ)
    (a b a' b' : ℚ) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hW : (∑ i ∈ s, w i) ≠ 0) :
    a + b * ((∑ i ∈ s, w i * d i) / (∑ i ∈ s, w i)
        + (∑ i ∈ s, w i * (sel i - a - b * d i)) / b / (∑ i ∈ s, w i))
      = a' + b' * ((∑ i ∈ s, w i * d i) / (∑ i ∈ s, w i)
        + (∑ i ∈ s, w i * (sel i - a' - b' * d i)) / b' / (∑ i ∈ s, w i)) := by
  rw [← weighted_mean_eq s w sel d a b hb hW,
    ← weighted_mean_eq s w sel d a' b' hb' hW]

/-- The gap vanishes exactly when the convention already fits the
weighted means. -/
theorem gap_eq_zero_iff {ι : Type*} (s : Finset ι) (w sel d : ι → ℚ)
    (a b : ℚ) (hb : b ≠ 0) (hW : (∑ i ∈ s, w i) ≠ 0) :
    (∑ i ∈ s, w i * (sel i - a - b * d i)) / b / (∑ i ∈ s, w i) = 0
      ↔ (∑ i ∈ s, w i * sel i)
          = a * (∑ i ∈ s, w i) + b * (∑ i ∈ s, w i * d i) := by
  rw [residual_sum]
  constructor
  · intro h
    have h' : (∑ i ∈ s, w i * sel i) - a * (∑ i ∈ s, w i)
        - b * (∑ i ∈ s, w i * d i) = 0 := by
      by_contra hne
      exact (div_ne_zero (div_ne_zero hne hb) hW) h
    linarith
  · intro h
    have h' : (∑ i ∈ s, w i * sel i) - a * (∑ i ∈ s, w i)
        - b * (∑ i ∈ s, w i * d i) = 0 := by linarith
    rw [h']
    simp

end ConventionInvariance
