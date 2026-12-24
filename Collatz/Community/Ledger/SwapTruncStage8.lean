import Mathlib
import Collatz.Community.Ledger.SwapTruncStage5
import Collatz.Community.Ledger.SwapTruncStage6
import Collatz.Community.Ledger.SwapTruncStage7

/- Swap truncation stage 8 (lean-b48af2fb3259): full packaging of
items (1)-(5). Conjunction of stage 5 (last letters differ), stage 7
(swap0/swap1 truncated pair is not a merge, oa >= 2; items (2)(3)
with item (4) C lower bound inside), and stage 6 (cluster defect
iff, item (5) core), under all word-level inputs as explicit
hypotheses. NOT established: derivation of truncation/position/
first-merge hypotheses from word definitions, cluster occurrence,
mu/Gamma. Abstract-conditional only. -/

namespace SwapTruncStage8

theorem swap_truncation_package {Ca Cb Cap Cbp Ca2 Cb2 : ℤ}
    {oa d L : ℕ} {la lb : Bool} {p q : ℕ → ℕ}
    (hoa : 2 ≤ oa) (hd : 1 ≤ d) (hL : 5 ≤ L)
    (hkL : oa ≤ L) (hkL1 : oa - 1 ≤ L)
    (hp : StrictMono p) (hp0 : 1 ≤ p 0) (hplast : p (oa - 1) ≤ L - 1)
    (hCa : Ca = ∑ j ∈ Finset.range oa, (3 : ℤ) ^ (oa - 1 - j) * 2 ^ (p j))
    (hq : StrictMono q) (hq0 : 1 ≤ q 0) (hqlast : q (oa - 1 - 1) ≤ L - 1)
    (hCap : Cap
      = ∑ j ∈ Finset.range (oa - 1), (3 : ℤ) ^ (oa - 1 - 1 - j) * 2 ^ (q j))
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (htruncB : Cb = 3 * Cbp + 2 ^ (L - 1))
    (htruncA : Ca = 3 * Cap + 2 ^ (L - 1))
    (h00 : la = false → lb = false → Cap = Ca ∧ Cbp = Cb)
    (h11 : la = true → lb = true →
      Ca = 3 * Cap + 2 ^ (L - 1) ∧ Cb = 3 * Cbp + 2 ^ (L - 1))
    (hfirst0 : Cbp - Cap ≠ 3 ^ oa * (3 ^ d - 1))
    (hfirst1 : Cbp - Cap ≠ 3 ^ (oa - 1) * (3 ^ d - 1))
    (hclA : Ca = 27 * Ca2 + 19 * 2 ^ (L - 5))
    (hclB : Cb = 3 * Cb2 + 2 ^ (L - 1)) :
    la ≠ lb
      ∧ Cbp - Ca ≠ 3 ^ oa * (3 ^ (d - 1) - 1)
      ∧ Cb - Cap ≠ 3 ^ (oa - 1) * (3 ^ (d + 1) - 1)
      ∧ (Cb - Ca = 3 ^ oa * (3 ^ d - 1)
        ↔ Cb2 - 9 * Ca2 = 3 ^ (oa - 1) * (3 ^ d - 1) + 2 ^ (L - 5)) :=
  ⟨SwapTruncStage5.last_letters_differ (by omega) hmerge h00 h11
      hfirst0 hfirst1,
    SwapTruncStage7.swap0_truncated_not_merge hoa hd (by omega) hkL hp
      hp0 hplast hCa hmerge htruncB,
    SwapTruncStage7.swap1_truncated_not_merge hoa (by omega) hkL1 hq
      hq0 hqlast hCap hmerge htruncA,
    SwapTruncStage6.cluster_defect_iff (by omega) hL hclA hclB⟩

end SwapTruncStage8
