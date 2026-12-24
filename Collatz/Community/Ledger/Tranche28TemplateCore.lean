import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche28TemplateCore

/- Tranche-28 template arithmetic core for
lean-13eb0959d03b (note n-6a58c39b32): two
s=7 R6 templates, affine y -> 1 + 729 * y,
modulus L = 1492992.
Exact-verified from the printed sequences:
seq1 has 47 tokens, seq2 has 40 tokens;
period_exp [8,2] gives 2^8 * 3^2 = 2304 and
2304 * 648 = 1492992; period_exp [11,1] gives
2^11 * 3 = 6144 and 6144 * 243 = 1492992;
profile 58 + 49 + 23 = 130; gains 72 + 130 = 202
and 9141 - 202 = 8939 as arithmetic only.
Proved: those identities, residue class 34 mod 36
preserved under y -> y + 1492992, affine shift
identity, affine fixed-point-free for y >= 0.
NOT proved here: that either sequence is affine
1 + 729 * y on its validity domain, validity
invariance, exact gains against the 9141-lift
missing set, template cover. Collatz not proved. -/

def seq1 : List String :=
  ["H", "R8", "H", "H", "R7", "H", "O", "O", "H", "O",
   "D", "D", "Oi", "Oi", "Oi", "Oi", "D", "Oi", "D", "D",
   "D", "Oi", "D", "D", "Oi", "D", "Oi", "Oi", "Oi", "Oi",
   "Oi", "D", "Ri7", "O", "O", "O", "H", "H", "H", "O",
   "H", "O", "H", "O", "H", "O", "H"]

def seq2 : List String :=
  ["R8", "O", "O", "O", "O", "H", "O", "H", "H", "O",
   "H", "O", "D", "D", "Oi", "Oi", "Oi", "D", "D", "D",
   "Oi", "D", "D", "D", "D", "Oi", "Oi", "D", "D", "Ri7",
   "O", "H", "O", "H", "O", "H", "O", "H", "O", "H"]

theorem seq1_length : seq1.length = 47 := by decide

theorem seq2_length : seq2.length = 40 := by decide

theorem period1_eq : 2 ^ 8 * 3 ^ 2 = 2304 := by norm_num

theorem period1_mul : 2304 * 648 = 1492992 := by norm_num

theorem period2_eq : 2 ^ 11 * 3 ^ 1 = 6144 := by norm_num

theorem period2_mul : 6144 * 243 = 1492992 := by norm_num

theorem profile_sum : 58 + 49 + 23 = 130 := by norm_num

theorem gain_arith : 72 + 130 = 202 ∧ 9141 - 202 = 8939 := by
  constructor <;> norm_num

theorem class_preserved {y : ℤ} (hy : y % 36 = 34) :
    (y + 1492992) % 36 = 34 := by omega

theorem affine_shift (y : ℤ) :
    1 + 729 * (y + 1492992) = (1 + 729 * y) + 729 * 1492992 := by
  ring

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche28TemplateCore
