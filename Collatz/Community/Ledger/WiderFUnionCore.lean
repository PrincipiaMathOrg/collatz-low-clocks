import Mathlib

/- Exact wider F union d24: abstract core.
Staged slice of lean-89ee5620bf04. The F/tau/e definitions, helper
pool checker data, exact certified/residual mass at depth 24,
three-helper overlaps and actual buyer price are NOT established here
(note n-df7aafe68b; estimate 0.6338 is not exact/pointwise). This file
proves the union layer: inclusion-exclusion for three helper sets,
union mass bounds from individual/overlap masses, residual mass
accounting, and the exact rational arithmetic 470540/1000000 +
162600/1000000 = 633140/1000000 < 6338/10000. Collatz is not proved;
neither open step is discharged. -/

namespace CollatzConjecture.WiderFUnionCore

variable {α : Type} [DecidableEq α]

/-- Three-helper inclusion-exclusion (cardinality form). -/
theorem three_union_card (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card
      = A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have h4 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x; simp only [Finset.mem_inter]; tauto
  have h5 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [h3] at h1
  rw [h4] at h5
  omega

/-- Union mass upper bound from individual masses (rational form):
mass(A∪B∪C) ≤ mass A + mass B + mass C given the inclusion-exclusion
identity with nonnegative overlaps. -/
theorem union_mass_le {u a b c ab ac bc abc : ℚ}
    (hie : u + ab + ac + bc = a + b + c + abc)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hbc : 0 ≤ bc) (habc : abc ≤ ab) :
    u ≤ a + b + c := by linarith

/-- Residual accounting: certified + residual = total gives
residual = total - certified, and certified ≤ total iff residual ≥ 0. -/
theorem residual_eq {cert resid total : ℚ} (h : cert + resid = total) :
    resid = total - cert := by linarith

/-- Exact estimate arithmetic: baseline 0.470540 plus gain 0.162600
equals 0.633140, strictly below the quoted 0.6338 estimate; the
estimate is not the exact sum. -/
theorem estimate_arithmetic :
    (470540 : ℚ) / 1000000 + 162600 / 1000000 = 633140 / 1000000 ∧
    (633140 : ℚ) / 1000000 < 6338 / 10000 := by
  constructor <;> norm_num

/-- Depth-24 denominator layer: masses with denominator 2^24 sum
exactly when numerators do. -/
theorem depth24_mass_add {x y z : ℕ} (h : x + y = z) :
    (x : ℚ) / 2 ^ 24 + y / 2 ^ 24 = z / 2 ^ 24 := by
  rw [← add_div, ← Nat.cast_add, h]

end CollatzConjecture.WiderFUnionCore
