import Mathlib

/-!
[lean-g] Top-merge s=3 (v2(d)=1) stage, lean-54d251ff5cff stage (a).
Source: thinking-n run65 (audit/thinking_n_run65_verify.log): for v2(d)=1,
bd' = (9*bd+1)/2^v with v = v2(9*bd+1), and
b_{d+1}(d+2) = oddpart(((24*2^v-9)*bd+(3*2^v-1))/2^v).
Here the division is removed exactly: the numerator equals
2^v * (24*bd - bd' + 3) whenever 2^v * bd' = 9*bd+1, so the oddpart
argument is the integer 24*bd - bd' + 3. All hypotheses explicit;
the branching-tree leaf instantiation for the 90 mod-2048 classes and
the forced-density enumeration are NOT proved here (follow-up delegate).
Gamma/concrete NOT established; mu=0.53 paper+finite NOT Lean.
-/

namespace CollatzConjecture.TopMergeS3Stage

/-- Exact numerator identity for the s=3 stage. -/
theorem s3_numerator_eq {bd bdp : ℤ} {v : ℕ}
    (h : (2 : ℤ) ^ v * bdp = 9 * bd + 1) :
    (24 * (2 : ℤ) ^ v - 9) * bd + (3 * (2 : ℤ) ^ v - 1)
      = (2 : ℤ) ^ v * (24 * bd - bdp + 3) := by
  linarith [h]

/-- The s=3 quotient is the integer `24*bd - bdp + 3`. -/
theorem s3_quotient_eq {bd bdp : ℤ} {v : ℕ}
    (h : (2 : ℤ) ^ v * bdp = 9 * bd + 1) :
    ((24 * (2 : ℤ) ^ v - 9) * bd + (3 * (2 : ℤ) ^ v - 1)) / (2 : ℤ) ^ v
      = 24 * bd - bdp + 3 := by
  rw [s3_numerator_eq h]
  exact Int.mul_ediv_cancel_left _ (by positivity)

/-- Oddpart bridge: any oddpart function applied to the s=3 quotient
equals it applied to `24*bd - bdp + 3`. -/
theorem s3_oddpart_eq {bd bdp bnext : ℤ} {v : ℕ}
    (h : (2 : ℤ) ^ v * bdp = 9 * bd + 1)
    (oddpart : ℤ → ℤ)
    (hb : bnext
      = oddpart (((24 * (2 : ℤ) ^ v - 9) * bd + (3 * (2 : ℤ) ^ v - 1))
          / (2 : ℤ) ^ v)) :
    bnext = oddpart (24 * bd - bdp + 3) := by
  rw [hb, s3_quotient_eq h]

/-- Exactness of v: if `2^(v+1)` does not divide `9*bd+1`, then the
peeled value `bdp` is odd. -/
theorem s3_bdp_not_even {bd bdp : ℤ} {v : ℕ}
    (h : (2 : ℤ) ^ v * bdp = 9 * bd + 1)
    (hnot : ¬ (2 : ℤ) ^ (v + 1) ∣ 9 * bd + 1) :
    ¬ (2 : ℤ) ∣ bdp := by
  intro hdvd
  apply hnot
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  rw [← h, hk]
  ring

/-- For odd `bd`, `9*bd+1` is even, so the s=3 exponent satisfies v ≥ 1
in the sense that `2 ∣ 9*bd+1`. -/
theorem s3_even_of_odd {bd : ℤ} (hbd : Odd bd) :
    (2 : ℤ) ∣ 9 * bd + 1 := by
  obtain ⟨k, hk⟩ := hbd
  exact ⟨9 * k + 5, by rw [hk]; ring⟩

/-- Difference of s=3 quotient arguments for two towers. -/
theorem s3_quotient_sub (bd bdp c cp : ℤ) :
    (24 * bd - bdp + 3) - (24 * c - cp + 3)
      = 24 * (bd - c) - (bdp - cp) := by ring

/-- Numerator difference is the odd-coefficient multiple of the bd
difference (coefficient `24*2^v-9` is odd for v ≥ 1, stated as the
exact factorisation). -/
theorem s3_numerator_sub (bd c : ℤ) (v : ℕ) :
    ((24 * (2 : ℤ) ^ v - 9) * bd + (3 * (2 : ℤ) ^ v - 1))
      - ((24 * (2 : ℤ) ^ v - 9) * c + (3 * (2 : ℤ) ^ v - 1))
    = (24 * (2 : ℤ) ^ v - 9) * (bd - c) := by ring

/-- The coefficient `24*2^v-9` is odd for v ≥ 1. -/
theorem s3_coeff_odd {v : ℕ} (hv : 1 ≤ v) :
    Odd (24 * (2 : ℤ) ^ v - 9) := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  refine ⟨24 * (2 : ℤ) ^ w - 5, ?_⟩
  rw [pow_succ]
  ring

/-- v2 facts for the 7 new full mod-2048 classes of run65
(252, 336, 632, 856, 1416, 1420, 1852): exact 2-adic valuations
2, 4, 3, 3, 3, 2, 2 in divisibility form. Tree-leaf forcing for these
classes is not proved here. -/
theorem new_class_v2 :
    ((4 : ℤ) ∣ 252 ∧ ¬ (8 : ℤ) ∣ 252)
    ∧ ((16 : ℤ) ∣ 336 ∧ ¬ (32 : ℤ) ∣ 336)
    ∧ ((8 : ℤ) ∣ 632 ∧ ¬ (16 : ℤ) ∣ 632)
    ∧ ((8 : ℤ) ∣ 856 ∧ ¬ (16 : ℤ) ∣ 856)
    ∧ ((8 : ℤ) ∣ 1416 ∧ ¬ (16 : ℤ) ∣ 1416)
    ∧ ((4 : ℤ) ∣ 1420 ∧ ¬ (8 : ℤ) ∣ 1420)
    ∧ ((4 : ℤ) ∣ 1852 ∧ ¬ (8 : ℤ) ∣ 1852) := by
  norm_num

/-- Forced-density constant of run65: 3884795/33554432 exceeds 11/100
and is below 12/100. The density theorem itself (tree enumeration)
is not proved here. -/
theorem forced_density_numeric :
    (11 : ℚ) / 100 < 3884795 / 33554432
    ∧ (3884795 : ℚ) / 33554432 < 12 / 100 := by
  norm_num

end CollatzConjecture.TopMergeS3Stage
