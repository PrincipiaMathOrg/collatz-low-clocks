import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.ThreeProfileExplicitRays

open Function

private theorem affine_merger (t a b A C : ℕ)
    (hbase : shortcutStep^[t] a = shortcutStep^[t] b)
    (hslope : shortcutSlope t a * A = shortcutSlope t b * C) (n : ℕ) :
    shortcutStep^[t] (a + 2^t*(A*n)) = shortcutStep^[t] (b + 2^t*(C*n)) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, hbase, ← Nat.mul_assoc,
    ← Nat.mul_assoc, hslope]

set_option maxRecDepth 8000

/-- An equal-clock merger ray at height three in row 224. -/
theorem row224 (n : ℕ) :
    let k := 2^11*n+328
    let B := 288*k+244
    (56+72*k) % 16 = 8 ∧ shortcutStep^[16] B = shortcutStep^[16] (9*B-1) := by
  dsimp only
  constructor
  · rw [show 56+72*(2^11*n+328) = 16*(9216*n+1479)+8 by ring, Nat.mul_add_mod]
  · have lo : 288*(2^11*n+328)+244 = 94708+2^16*(9*n) := by ring
    have hi : 9*(288*(2^11*n+328)+244)-1 = 852371+2^16*(81*n) := by
      rw [lo, Nat.mul_add]
      norm_num
      omega
    exact (congrArg _ lo).trans ((affine_merger 16 94708 852371 9 81 (by decide +kernel) (by decide +kernel) n).trans (congrArg _ hi).symm)

/-- An equal-clock merger ray at height five in row 303. -/
theorem row303 (n : ℕ) :
    let k := 2^6*n+11
    let B := 144*k+91
    (272+432*k) % 64 = 32 ∧ shortcutStep^[10] B = shortcutStep^[10] (9*B-1) := by
  dsimp only
  constructor
  · rw [show 272+432*(2^6*n+11) = 64*(432*n+78)+32 by ring, Nat.mul_add_mod]
  · have lo : 144*(2^6*n+11)+91 = 1675+2^10*(9*n) := by ring
    have hi : 9*(144*(2^6*n+11)+91)-1 = 15074+2^10*(81*n) := by
      rw [lo, Nat.mul_add]
      norm_num
      omega
    exact (congrArg _ lo).trans ((affine_merger 10 1675 15074 9 81 (by decide +kernel) (by decide +kernel) n).trans (congrArg _ hi).symm)

/-- An equal-clock merger ray at height two in row 314. -/
theorem row314 (n : ℕ) :
    let k := 2^10*n+979
    let B := 288*k+82
    (46+162*k) % 8 = 4 ∧ shortcutStep^[15] B = shortcutStep^[15] (9*B-1) := by
  dsimp only
  constructor
  · rw [show 46+162*(2^10*n+979) = 8*(20736*n+19830)+4 by ring, Nat.mul_add_mod]
  · have lo : 288*(2^10*n+979)+82 = 282034+2^15*(9*n) := by ring
    have hi : 9*(288*(2^10*n+979)+82)-1 = 2538305+2^15*(81*n) := by
      rw [lo, Nat.mul_add]
      norm_num
      omega
    exact (congrArg _ lo).trans ((affine_merger 15 282034 2538305 9 81 (by decide +kernel) (by decide +kernel) n).trans (congrArg _ hi).symm)

end CollatzConjecture.ThreeProfileExplicitRays

#print axioms CollatzConjecture.ThreeProfileExplicitRays.row224
#print axioms CollatzConjecture.ThreeProfileExplicitRays.row303
#print axioms CollatzConjecture.ThreeProfileExplicitRays.row314
