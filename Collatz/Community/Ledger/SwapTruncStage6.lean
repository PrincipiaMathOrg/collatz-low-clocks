import Mathlib

/- Swap truncation stage 6 (lean-b48af2fb3259): cluster defect
equation, item (5) core. Source n-48f57cbcff. Abstract exact
arithmetic, hypotheses explicit: pa last three L-5,L-4,L-3 gives
Ca = 27 * Ca2 + 19 * 2 ^ (L - 5) for the length-(L-8) prefix value
Ca2 (oa2 = oa - 3), and pb[-2] <= L - 9 with b_last = L - 1 gives
Cb = 3 * Cb2 + 2 ^ (L - 1) (ob2 = ob - 1). Conclusion: the merge
equation Cb - Ca = 3 ^ oa * (3 ^ d - 1) is equivalent to the cluster
defect equation Cb2 - 9 * Ca2 = 3 ^ (oa - 1) * (3 ^ d - 1) + 2 ^ (L - 5).
NOT established: derivation of the truncation identities from word
definitions, that the cluster configuration occurs, mu/Gamma.
Abstract-conditional only. -/

namespace SwapTruncStage6

theorem cluster_defect_iff {Ca Cb Ca2 Cb2 : ℤ} {oa d L : ℕ}
    (hoa : 1 ≤ oa) (hL : 5 ≤ L)
    (ha : Ca = 27 * Ca2 + 19 * 2 ^ (L - 5))
    (hb : Cb = 3 * Cb2 + 2 ^ (L - 1)) :
    (Cb - Ca = 3 ^ oa * (3 ^ d - 1)
      ↔ Cb2 - 9 * Ca2 = 3 ^ (oa - 1) * (3 ^ d - 1) + 2 ^ (L - 5)) := by
  have h3 : (3 : ℤ) ^ oa = 3 * 3 ^ (oa - 1) := by
    conv_lhs => rw [show oa = (oa - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hexp : (3 : ℤ) ^ oa * (3 ^ d - 1)
      = 3 * (3 ^ (oa - 1) * (3 ^ d - 1)) := by
    rw [h3]; ring
  have h2 : (2 : ℤ) ^ (L - 1) = 16 * 2 ^ (L - 5) := by
    conv_lhs => rw [show L - 1 = (L - 5) + 4 by omega]
    rw [pow_add]; norm_num; ring
  constructor <;> intro h <;> linarith [h, ha, hb, hexp, h2]

end SwapTruncStage6
