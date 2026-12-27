import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche18TemplateCore

/- Tranche-18 template arithmetic core for
lean-06d3c135a202 (note n-31af2a6594): 3 R6
templates, affine y -> 1 + 729 * y, period
exponents [4,4], [10,1], [10,1], moduli
dividing L7 = 746496, gains [396,148,34]
quadrupled lifts, class 29 fully covered.
Exact-verified: 2^4 * 3^4 = 1296 and
1296 * 576 = 746496; 2^10 * 3 = 3072 and
3072 * 243 = 746496; 396 + 148 + 34 = 578.
Proved: those identities, residue class 29
mod 36 preserved under y -> y + 746496
(746496 = 36 * 20736), affine shift identity,
affine fixed-point-free for y >= 0.
NOT proved here: the sequences, affine form
on validity domains, exact gains, class-29
coverage, template cover. Collatz not proved. -/

theorem period_a_eq : 2 ^ 4 * 3 ^ 4 = 1296 := by norm_num

theorem period_a_mul : 1296 * 576 = 746496 := by norm_num

theorem period_b_eq : 2 ^ 10 * 3 ^ 1 = 3072 := by norm_num

theorem period_b_mul : 3072 * 243 = 746496 := by norm_num

theorem gain_sum : 396 + 148 + 34 = 578 := by norm_num

theorem modulus_mod36 : 746496 = 36 * 20736 := by norm_num

theorem class29_preserved {y : ℤ} (hy : y % 36 = 29) :
    (y + 746496) % 36 = 29 := by omega

theorem affine_shift (y : ℤ) :
    1 + 729 * (y + 746496) = (1 + 729 * y) + 729 * 746496 := by
  ring

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche18TemplateCore
