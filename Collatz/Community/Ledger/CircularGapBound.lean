import Mathlib

/-!
Circular-gap bound core (exact, explicit hypotheses).

Source part `lean-9ef53d162855`. This file proves only the abstract
gap arithmetic behind the stated largest-gap bound
`δ ≥ 1 - 2^(-ΔH)`:
* pigeonhole: finitely many rational gaps summing to `1` have a
  largest gap at least `1 / (number of gaps)`;
* the bound function `1 - (1/2)^ΔH` is monotone in `ΔH`, lies in
  `[0, 1)`, and at `ΔH = 69` equals the exact fraction
  `590295810358705651711 / 590295810358705651712`;
* assembly: if a largest gap `δ` satisfies the per-port envelope
  hypothesis `1 - (1/2)^ΔH ≤ δ` (explicit hypothesis), then every
  `ΔH' ≤ ΔH` also satisfies `1 - (1/2)^ΔH' ≤ δ`.

NOT established here: the per-port envelope projection, the H=69
list count 53 / first forbidden G=2372 census, identification of
abstract gaps with actual price holes, or the common-clock proofs
(the part states the author owns those). Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.CircularGapBound

/-- Pigeonhole largest-gap bound: gaps summing to `1` have a gap
at least `1 / card`. -/
theorem exists_gap_ge {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    (hs : s.Nonempty) (hsum : ∑ i ∈ s, g i = 1) :
    ∃ i ∈ s, 1 / (s.card : ℚ) ≤ g i := by
  by_contra hcon
  push_neg at hcon
  have hcard : (0 : ℚ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hlt : ∑ i ∈ s, g i < ∑ _i ∈ s, 1 / (s.card : ℚ) :=
    Finset.sum_lt_sum (fun i hi => le_of_lt (hcon i hi))
      (by obtain ⟨i, hi⟩ := hs; exact ⟨i, hi, hcon i hi⟩)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard)] at hlt
  rw [hsum] at hlt
  exact lt_irrefl 1 hlt

/-- The bound function is monotone in the horizon gap `ΔH`. -/
theorem bound_mono {a b : ℕ} (h : a ≤ b) :
    1 - (1 / 2 : ℚ) ^ a ≤ 1 - (1 / 2 : ℚ) ^ b := by
  have hpow : (1 / 2 : ℚ) ^ b ≤ (1 / 2 : ℚ) ^ a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

/-- The bound function lies in `[0, 1)`. -/
theorem bound_mem (d : ℕ) : 0 ≤ 1 - (1 / 2 : ℚ) ^ d ∧ 1 - (1 / 2 : ℚ) ^ d < 1 := by
  constructor
  · have h : (1 / 2 : ℚ) ^ d ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have h : (0 : ℚ) < (1 / 2 : ℚ) ^ d := by positivity
    linarith

/-- Exact value at `ΔH = 69`. -/
theorem bound_69 :
    1 - (1 / 2 : ℚ) ^ 69 = 590295810358705651711 / 590295810358705651712 := by
  norm_num

/-- Assembly from the per-port envelope hypothesis: a largest gap
`δ` above the bound at horizon `ΔH` is above the bound at every
smaller horizon. The envelope inequality is an explicit hypothesis. -/
theorem gap_ge_of_envelope {δ : ℚ} {d d' : ℕ} (hd : d' ≤ d)
    (henv : 1 - (1 / 2 : ℚ) ^ d ≤ δ) :
    1 - (1 / 2 : ℚ) ^ d' ≤ δ :=
  le_trans (bound_mono hd) henv

end CollatzConjecture.CircularGapBound
