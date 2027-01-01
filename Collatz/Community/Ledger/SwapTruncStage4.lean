import Mathlib

/- Swap truncation stage 4 (lean-b48af2fb3259): swap1 analogue, item (3).
Abstract exact arithmetic, hypotheses explicit. Swap1: a_last = 1,
b_last = 0, so truncating the last letter gives Ca = 3 * Ca' + 2^(L-1)
(last odd term removed, remaining 3-exponents drop by one) and Cb
unchanged; oa' = oa - 1, ob' = ob, d' = d + 1. Conclusions: defect
identity, (d+1)-merge iff Ca' + 2^(L-2) = 3^(oa-1), and that critical
equality is impossible for oa >= 2, L >= 3 given the stage1/2 lower
bound Ca' >= 2*(3^(oa-1) - 2^(oa-1)).
NOT established: last letters differ, derivation of truncation identity
from word definitions, cluster equation item (5), mu/Gamma.
Abstract-conditional only. -/

namespace SwapTruncStage4

theorem swap1_defect {Ca Cb Cap : ℤ} {oa d L : ℕ}
    (hoa : 1 ≤ oa) (hL : 2 ≤ L)
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (htrunc : Ca = 3 * Cap + 2 ^ (L - 1)) :
    Cb - Cap
      = 2 * (Cap + 2 ^ (L - 2) - 3 ^ (oa - 1))
        + 3 ^ (oa - 1) * (3 ^ (d + 1) - 1) := by
  have h3 : (3 : ℤ) ^ oa = 3 * 3 ^ (oa - 1) := by
    conv_lhs => rw [show oa = (oa - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h2 : (2 : ℤ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega]
    rw [pow_succ]; ring
  have h3d : (3 : ℤ) ^ (d + 1) = 3 * 3 ^ d := by
    rw [pow_succ]; ring
  have hexp1 : (3 : ℤ) ^ oa * (3 ^ d - 1)
      = 3 * (3 ^ (oa - 1) * 3 ^ d) - 3 * 3 ^ (oa - 1) := by
    rw [h3]; ring
  have hexp2 : (3 : ℤ) ^ (oa - 1) * (3 ^ (d + 1) - 1)
      = 3 * (3 ^ (oa - 1) * 3 ^ d) - 3 ^ (oa - 1) := by
    rw [h3d]; ring
  linarith [hmerge, htrunc, h2, hexp1, hexp2]

theorem swap1_merge_iff {Ca Cb Cap : ℤ} {oa d L : ℕ}
    (hoa : 1 ≤ oa) (hL : 2 ≤ L)
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (htrunc : Ca = 3 * Cap + 2 ^ (L - 1)) :
    (Cb - Cap = 3 ^ (oa - 1) * (3 ^ (d + 1) - 1)
      ↔ Cap + 2 ^ (L - 2) = 3 ^ (oa - 1)) := by
  have h := swap1_defect hoa hL hmerge htrunc
  constructor <;> intro hc <;> linarith

theorem two_pow_succ_lt_three_pow_add_two {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℤ) ^ (m + 1) < 3 ^ m + 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by
      rw [pow_succ]; ring
    have h3 : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by
      rw [pow_succ]; ring
    have hpos : (0 : ℤ) ≤ 3 ^ n := by positivity
    have h3ge : (3 : ℤ) ≤ 3 ^ n := by
      have h : (3 : ℤ) ^ 1 ≤ 3 ^ n :=
        pow_le_pow_right₀ (by norm_num) hn
      simpa using h
    rw [h2, h3]
    linarith [ih, hpos, h3ge]

theorem swap1_impossible_oa_ge_two {Cap : ℤ} {oa L : ℕ}
    (hoa : 2 ≤ oa) (hL : 3 ≤ L)
    (hlower : 2 * (3 ^ (oa - 1) - 2 ^ (oa - 1) : ℤ) ≤ Cap)
    (hcrit : Cap + 2 ^ (L - 2) = 3 ^ (oa - 1)) : False := by
  have hpow := two_pow_succ_lt_three_pow_add_two (m := oa - 1) (by omega)
  have h2pos : (2 : ℤ) ≤ 2 ^ (L - 2) := by
    have h : (2 : ℤ) ^ 1 ≤ 2 ^ (L - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using h
  have h2oa : (2 : ℤ) ^ (oa - 1 + 1) = 2 * 2 ^ (oa - 1) := by
    rw [pow_succ]; ring
  linarith [hpow, h2pos, h2oa, hlower, hcrit]

end SwapTruncStage4
