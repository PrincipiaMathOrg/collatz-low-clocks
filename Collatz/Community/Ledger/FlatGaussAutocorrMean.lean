import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Stage 3 for jackrichardson's flat Gauss spectrum / parity grouping
note n-d9a7c371d9 (part lean-f926bf62ffe3). Stages 1-2
(`FlatGaussParityCore`, `FlatGaussEncoding`, local PASS, poller-wired,
not landed at writing) proved the flat-spectrum value, the parity
grouping identity, the encoding `g(r) = exp (2*pi*i * 2^r / 3^(s+1))`,
its periodicity, and the autocorrelation summand
`g(r+h) * conj (g(r)) = exp (2*pi*i * 2^r * (2^h - 1) / 3^(s+1))`.

What is proved here, exactly: the autocorrelation mean over the units
modulo `3^(s+1)`. For any `c : ℕ`,

  `∑ u ∈ {u < 3^(s+1) | ¬ 3 ∣ u}, exp (2*pi*i * u*c / 3^(s+1))`
    `= 2*3^s`  if `3^(s+1) ∣ c`,
    `= -3^s`   if `3^s ∣ c` but `3^(s+1) ∤ c`,
    `= 0`      otherwise,

i.e. the Ramanujan sum at the prime power `3^(s+1)`, proved by
subtracting the multiples of `3` from all residues and evaluating both
geometric phase sums. Dividing by the unit count `2*3^s`, the mean is
`1`, `-1/2`, or `0` in the three cases. Applied with `c = 2^h - 1`
this evaluates the unit-mean form of jackrichardson's autocorrelation
`A_h` (§1) in terms of divisibility of `2^h - 1` by powers of `3`.

Explicit gaps (not claimed): identification of the `r`-mean
`(1/(2*3^s)) * ∑ r < 2*3^s, exp (2*pi*i * 2^r * (2^h-1) / 3^(s+1))`
with this unit mean (i.e. that `r ↦ 2^r` enumerates the units mod
`3^(s+1)`), the recursive encoding of `f_s` and its lift invariance,
Fourier inversion, the mean identity in the encoding, `E_s <= 9/7`,
and `C_h` decay. Neither callback is discharged; Collatz is not proved.
-/

namespace FlatGaussAutocorrMean

open Complex Finset

/-- The additive phase `exp (2*pi*i * k / M)`. -/
noncomputable def phase (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k / M : ℝ))

theorem phase_mul_pow (M u c : ℕ) : phase M (u * c) = phase M c ^ u := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_eq_one_iff {M c : ℕ} (hM : M ≠ 0) :
    phase M c = 1 ↔ M ∣ c := by
  constructor
  · intro h
    unfold phase at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_pos.ne']
    have hreal : (c / M : ℝ) = n := by
      have h2 : 2 * Real.pi * Complex.I * (c / M : ℝ)
          = 2 * Real.pi * Complex.I * (n : ℂ) := by
        rw [hn]; push_cast; ring
      have h3 := mul_left_cancel₀ hpi h2
      exact_mod_cast h3
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
    have hc : (c : ℝ) = n * M := by
      field_simp at hreal
      linarith [hreal]
    have hn0 : 0 ≤ n := by
      by_contra hneg
      push_neg at hneg
      have : (n : ℝ) * M < 0 := by
        apply mul_neg_of_neg_of_pos
        · exact_mod_cast hneg
        · exact_mod_cast Nat.pos_of_ne_zero hM
      rw [← hc] at this
      exact absurd this (not_lt.mpr (by positivity))
    refine ⟨n.toNat, ?_⟩
    have hc' : (c : ℝ) = n.toNat * M := by
      rw [hc]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hn0).symm
    have hc'' : c = n.toNat * M := by exact_mod_cast hc'
    rw [hc'', mul_comm]
  · rintro ⟨k, rfl⟩
    unfold phase
    have harg : 2 * Real.pi * Complex.I * ((M * k : ℕ) / M : ℝ)
        = k * (2 * Real.pi * Complex.I) := by
      have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
      push_cast
      field_simp
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I k

/-- Geometric phase sum over all residues mod `M`: `M` if `M ∣ c`,
else `0`. -/
theorem sum_phase_range {M c : ℕ} (hM : M ≠ 0) :
    ∑ u ∈ Finset.range M, phase M (u * c) = if M ∣ c then M else 0 := by
  by_cases hdvd : M ∣ c
  · rw [if_pos hdvd]
    have h1 : phase M c = 1 := (phase_eq_one_iff hM).mpr hdvd
    simp [phase_mul_pow, h1]
  · rw [if_neg hdvd]
    have hz : phase M c ≠ 1 := fun h => hdvd ((phase_eq_one_iff hM).mp h)
    have hgeom : (phase M c - 1) * ∑ u ∈ Finset.range M, phase M c ^ u
        = phase M c ^ M - 1 := by
      rw [mul_comm]; exact geom_sum_mul _ _
    have hpow : phase M c ^ M = 1 := by
      rw [← phase_mul_pow, mul_comm]
      exact (phase_eq_one_iff hM).mpr ⟨c, mul_comm c M⟩
    rw [hpow, sub_self] at hgeom
    have hsum : ∑ u ∈ Finset.range M, phase M c ^ u = 0 := by
      rcases mul_eq_zero.mp hgeom with h | h
      · exact absurd (sub_eq_zero.mp h) hz
      · exact h
    simp_rw [phase_mul_pow]
    exact hsum

/-- The unit (Ramanujan) sum at `3^(s+1)`, three-case evaluation. -/
theorem unit_sum (s c : ℕ) :
    ∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
        phase (3 ^ (s + 1)) (u * c)
      = if 3 ^ (s + 1) ∣ c then 2 * 3 ^ s
        else if 3 ^ s ∣ c then -(3 ^ s : ℂ) else 0 := by
  have hsplit :
      ∑ u ∈ Finset.range (3 ^ (s + 1)), phase (3 ^ (s + 1)) (u * c)
        = (∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
            phase (3 ^ (s + 1)) (u * c))
          + ∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => 3 ∣ u),
            phase (3 ^ (s + 1)) (u * c) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => ¬ 3 ∣ u)]
    congr 1
    apply Finset.sum_congr _ (fun u _ => rfl)
    ext u
    simp only [Finset.mem_filter, not_not]
  have hmult :
      ∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => 3 ∣ u),
          phase (3 ^ (s + 1)) (u * c)
        = ∑ v ∈ Finset.range (3 ^ s), phase (3 ^ s) (v * c) := by
    symm
    apply Finset.sum_bij (fun v _ => 3 * v)
    · intro v hv
      simp only [Finset.mem_range] at hv
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have h3 : (3 : ℕ) ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
        rw [h3]
        omega
      · exact ⟨v, rfl⟩
    · intro v₁ _ v₂ _ h
      exact Nat.mul_left_cancel (by norm_num) h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      obtain ⟨v, rfl⟩ := hu.2
      refine ⟨v, ?_, rfl⟩
      simp only [Finset.mem_range] at hu ⊢
      have h3 : (3 : ℕ) ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
      rw [h3] at hu
      have hu1 := hu.1
      omega
    · intro v _
      unfold phase
      congr 1
      have h3 : (3 : ℂ) ^ (s + 1) = 3 * (3 : ℂ) ^ s := by
        rw [pow_succ]; ring
      push_cast
      rw [h3]
      have hne : (3 : ℂ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      field_simp
  have hall := sum_phase_range (M := 3 ^ (s + 1)) (c := c) (by positivity)
  have hsub := sum_phase_range (M := 3 ^ s) (c := c) (by positivity)
  rw [hmult, hsub] at hsplit
  rw [hall] at hsplit
  by_cases h1 : 3 ^ (s + 1) ∣ c
  · have h2 : 3 ^ s ∣ c := dvd_trans (by
      exact pow_dvd_pow 3 (Nat.le_succ s)) h1
    rw [if_pos h1] at hsplit ⊢
    rw [if_pos h2] at hsplit
    have h3 : (3 : ℂ) ^ (s + 1) = 3 * 3 ^ s := by
      rw [pow_succ]; ring
    push_cast at hsplit ⊢
    rw [h3] at hsplit
    linear_combination -hsplit
  · rw [if_neg h1] at hsplit ⊢
    by_cases h2 : 3 ^ s ∣ c
    · rw [if_pos h2] at hsplit ⊢
      push_cast at hsplit
      linear_combination -hsplit
    · rw [if_neg h2] at hsplit ⊢
      simpa using hsplit.symm

/-- Unit count: there are `2*3^s` units mod `3^(s+1)` in range form. -/
theorem unit_card (s : ℕ) :
    ((Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u)).card
      = 2 * 3 ^ s := by
  have h := unit_sum s 0
  simp [phase] at h
  exact_mod_cast h

/-- The autocorrelation unit mean: `1`, `-1/2`, or `0` according as
`3^(s+1) ∣ c`, `3^s ∣ c` only, or neither. -/
theorem unit_mean (s c : ℕ) :
    (∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
        phase (3 ^ (s + 1)) (u * c)) / (2 * 3 ^ s)
      = if 3 ^ (s + 1) ∣ c then 1
        else if 3 ^ s ∣ c then -1 / 2 else 0 := by
  rw [unit_sum]
  have hne : ((2 * 3 ^ s : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (by norm_num) (pow_ne_zero s (by norm_num)))
  by_cases h1 : 3 ^ (s + 1) ∣ c
  · rw [if_pos h1, if_pos h1]
    push_cast
    field_simp
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : 3 ^ s ∣ c
    · rw [if_pos h2, if_pos h2]
      push_cast
      have h3 : ((3 : ℝ) ^ s) ≠ 0 := by positivity
      field_simp
    · rw [if_neg h2, if_neg h2]
      simp

/-- Applied form for jackrichardson's autocorrelation (§1 of
n-d9a7c371d9): with `c = 2^h - 1`, the unit mean is `1` if
`3^(s+1) ∣ 2^h - 1`, `-1/2` if only `3^s ∣ 2^h - 1`, else `0`.
The identification with the `r`-mean over `r < 2*3^s` is the explicit
remaining gap. -/
theorem autocorr_unit_mean (s h : ℕ) :
    (∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
        phase (3 ^ (s + 1)) (u * (2 ^ h - 1))) / (2 * 3 ^ s)
      = if 3 ^ (s + 1) ∣ 2 ^ h - 1 then 1
        else if 3 ^ s ∣ 2 ^ h - 1 then -1 / 2 else 0 :=
  unit_mean s (2 ^ h - 1)

end FlatGaussAutocorrMean
