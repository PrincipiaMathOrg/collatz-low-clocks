import Mathlib

/- Swap truncation stage 5 (lean-b48af2fb3259): last letters differ,
item (1). Abstract exact arithmetic, hypotheses explicit. First-merge
is encoded as: the length-(L-1) prefix pair is not a merge, in either
normalization (same oa if both last letters 0; oa-1 if both 1, since
both odd counts drop by one and d is unchanged). Truncation identities
are explicit hypotheses per case.
NOT established: derivation of truncation identities / first-merge
from word definitions, cluster equation item (5), mu/Gamma.
Abstract-conditional only. -/

namespace SwapTruncStage5

theorem both_one_prefix_merge {Ca Cb Cap Cbp : ℤ} {oa d L : ℕ}
    (hoa : 1 ≤ oa)
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (ha : Ca = 3 * Cap + 2 ^ (L - 1))
    (hb : Cb = 3 * Cbp + 2 ^ (L - 1)) :
    Cbp - Cap = 3 ^ (oa - 1) * (3 ^ d - 1) := by
  have h3 : (3 : ℤ) ^ oa = 3 * 3 ^ (oa - 1) := by
    conv_lhs => rw [show oa = (oa - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hexp : (3 : ℤ) ^ oa * (3 ^ d - 1)
      = 3 * (3 ^ (oa - 1) * (3 ^ d - 1)) := by
    rw [h3]; ring
  linarith [hmerge, ha, hb, hexp]

theorem last_letters_differ {Ca Cb Cap Cbp : ℤ} {oa d L : ℕ}
    {la lb : Bool} (hoa : 1 ≤ oa)
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (h00 : la = false → lb = false → Cap = Ca ∧ Cbp = Cb)
    (h11 : la = true → lb = true →
      Ca = 3 * Cap + 2 ^ (L - 1) ∧ Cb = 3 * Cbp + 2 ^ (L - 1))
    (hfirst0 : Cbp - Cap ≠ 3 ^ oa * (3 ^ d - 1))
    (hfirst1 : Cbp - Cap ≠ 3 ^ (oa - 1) * (3 ^ d - 1)) :
    la ≠ lb := by
  intro heq
  cases la with
  | false =>
    have hlb : lb = false := heq.symm
    obtain ⟨ha, hb⟩ := h00 rfl hlb
    apply hfirst0
    rw [ha, hb]
    exact hmerge
  | true =>
    have hlb : lb = true := heq.symm
    obtain ⟨ha, hb⟩ := h11 rfl hlb
    exact hfirst1 (both_one_prefix_merge hoa hmerge ha hb)

end SwapTruncStage5
