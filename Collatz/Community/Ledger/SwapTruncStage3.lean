import Mathlib

/- Swap truncation stage 3 (lean-b48af2fb3259): swap0 defect algebra,
item (2) core. Abstract exact arithmetic, hypotheses explicit.
Ca, Cb are the pair values with Cb - Ca = 3^oa * (3^d - 1); swap0
(a_last = 0, b_last = 1) truncation gives Cb = 3 * Cb' + 2^(L-1)
(last odd term 2^(L-1), remaining exponents drop by one) and Ca
unchanged. Conclusions: defect identity, (d-1)-merge iff
Ca + 2^(L-2) = 3^oa, impossibility for oa >= 2 given the stage1/2
lower bound Ca >= 2*(3^oa - 2^oa), and oa = 1 forces L <= 2.
NOT established: last letters differ, swap1, cluster equation,
mu/Gamma. Abstract-conditional only. -/

namespace SwapTruncStage3

theorem swap0_defect {Ca Cb Cbp : ℤ} {oa d L : ℕ}
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (htrunc : Cb = 3 * Cbp + 2 ^ (L - 1)) :
    3 * Cbp - Ca = 3 ^ oa * (3 ^ d - 1) - 2 ^ (L - 1) := by
  linarith

theorem swap0_merge_iff {Ca Cb Cbp : ℤ} {oa d L : ℕ}
    (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (htrunc : Cb = 3 * Cbp + 2 ^ (L - 1)) :
    (Cbp - Ca = 3 ^ oa * (3 ^ (d - 1) - 1)
      ↔ Ca + 2 ^ (L - 2) = 3 ^ oa) := by
  have h3 : (3 : ℤ) ^ d = 3 * 3 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have h2 : (2 : ℤ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega]
    rw [pow_succ]
    ring
  have hprod : (3 : ℤ) ^ oa * (3 ^ d - 1)
      = 3 * (3 ^ oa * (3 ^ (d - 1) - 1)) + 2 * 3 ^ oa := by
    rw [h3]; ring
  constructor <;> intro h <;> linarith [hmerge, htrunc, h, h2, hprod]

theorem two_pow_succ_le_three_pow {oa : ℕ} (hoa : 2 ≤ oa) :
    (2 : ℤ) ^ (oa + 1) ≤ 3 ^ oa := by
  induction oa, hoa using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by
      rw [pow_succ]; ring
    have h3 : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by
      rw [pow_succ]; ring
    rw [h2, h3]
    have hpos : (0 : ℤ) ≤ 3 ^ n := by positivity
    linarith [ih, hpos]

theorem swap0_impossible_oa_ge_two {Ca : ℤ} {oa L : ℕ}
    (hoa : 2 ≤ oa) (hL : 2 ≤ L)
    (hlower : 2 * (3 ^ oa - 2 ^ oa : ℤ) ≤ Ca)
    (hcrit : Ca + 2 ^ (L - 2) = 3 ^ oa) : False := by
  have hpow := two_pow_succ_le_three_pow hoa
  have h2pos : (1 : ℤ) ≤ 2 ^ (L - 2) := by
    have h : (2 : ℤ) ^ 0 ≤ 2 ^ (L - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using h
  have h2oa : (2 : ℤ) ^ (oa + 1) = 2 * 2 ^ oa := by
    rw [pow_succ]; ring
  linarith [hpow, h2pos, h2oa, hlower, hcrit]

theorem swap0_oa_one_forces_L_le_two {Ca : ℤ} {L : ℕ}
    (hL : 2 ≤ L)
    (hlower : 2 * (3 ^ 1 - 2 ^ 1 : ℤ) ≤ Ca)
    (hcrit : Ca + 2 ^ (L - 2) = 3 ^ 1) : L ≤ 2 := by
  by_contra h
  push_neg at h
  have h2pos : (2 : ℤ) ≤ 2 ^ (L - 2) := by
    have hh : (2 : ℤ) ^ 1 ≤ 2 ^ (L - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using hh
  norm_num at hlower hcrit
  linarith [h2pos, hlower, hcrit]

end SwapTruncStage3
