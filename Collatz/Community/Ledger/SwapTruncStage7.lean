import Mathlib
import Collatz.Community.Ledger.SwapTruncStage2
import Collatz.Community.Ledger.SwapTruncStage3
import Collatz.Community.Ledger.SwapTruncStage4

/- Swap truncation stage 7 (lean-b48af2fb3259): packaging of items
(2)+(3)+(4). Swap0: if the truncated pair were a (d-1)-merge then
Ca + 2 ^ (L - 2) = 3 ^ oa (stage 3), impossible for oa >= 2 given the
stage 2 C lower bound from strict-monotone odd positions. Swap1
analogue with Cap and oa - 1. All word-level inputs are explicit
hypotheses. NOT established: derivation of truncation/position
hypotheses from word definitions, cluster occurrence, mu/Gamma.
Abstract-conditional only. -/

namespace SwapTruncStage7

theorem swap0_truncated_not_merge {Ca Cb Cbp : ℤ} {oa d L : ℕ}
    {p : ℕ → ℕ} (hoa : 2 ≤ oa) (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hkL : oa ≤ L) (hp : StrictMono p) (hp0 : 1 ≤ p 0)
    (hplast : p (oa - 1) ≤ L - 1)
    (hCa : Ca = ∑ j ∈ Finset.range oa, (3 : ℤ) ^ (oa - 1 - j) * 2 ^ (p j))
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (htrunc : Cb = 3 * Cbp + 2 ^ (L - 1)) :
    Cbp - Ca ≠ 3 ^ oa * (3 ^ (d - 1) - 1) := by
  intro htm
  have hcrit : Ca + 2 ^ (L - 2) = 3 ^ oa :=
    (SwapTruncStage3.swap0_merge_iff hd hL hmerge htrunc).mp htm
  have hlower : 2 * (3 ^ oa - 2 ^ oa : ℤ) ≤ Ca := by
    rw [hCa]
    exact (SwapTruncStage2.c_bounds_of_strictMono (by omega) hkL hp hp0
      hplast).1
  exact SwapTruncStage3.swap0_impossible_oa_ge_two hoa hL hlower hcrit

theorem swap1_truncated_not_merge {Ca Cb Cap : ℤ} {oa d L : ℕ}
    {q : ℕ → ℕ} (hoa : 2 ≤ oa) (hL : 3 ≤ L)
    (hkL : oa - 1 ≤ L) (hq : StrictMono q) (hq0 : 1 ≤ q 0)
    (hqlast : q (oa - 1 - 1) ≤ L - 1)
    (hCap : Cap
      = ∑ j ∈ Finset.range (oa - 1), (3 : ℤ) ^ (oa - 1 - 1 - j) * 2 ^ (q j))
    (hmerge : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (htrunc : Ca = 3 * Cap + 2 ^ (L - 1)) :
    Cb - Cap ≠ 3 ^ (oa - 1) * (3 ^ (d + 1) - 1) := by
  intro htm
  have hcrit : Cap + 2 ^ (L - 2) = 3 ^ (oa - 1) :=
    (SwapTruncStage4.swap1_merge_iff (by omega) (by omega) hmerge
      htrunc).mp htm
  have hlower : 2 * (3 ^ (oa - 1) - 2 ^ (oa - 1) : ℤ) ≤ Cap := by
    rw [hCap]
    exact (SwapTruncStage2.c_bounds_of_strictMono (by omega) hkL hq hq0
      hqlast).1
  exact SwapTruncStage4.swap1_impossible_oa_ge_two hoa hL hlower hcrit

end SwapTruncStage7
