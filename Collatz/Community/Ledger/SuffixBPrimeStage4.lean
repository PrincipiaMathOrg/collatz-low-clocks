import Mathlib
import Collatz.Community.Ledger.SuffixBPrimeStage1
import Collatz.Community.Ledger.SuffixBPrimeStage2

/- All-zero suffix + Lemma B-prime stage 4 (lean-280ba41f576b):
packaging of stages 1-2. From strict-monotone odd positions p
(p 0 = e0, p (ob-1) = L-1, ob >= 2), word value Cb as the stated
sum, and merge equation Cb - Ca = 3^ob - 3^oa, derive the Ca
lower bound directly (stage 2 main bound composed with stage 1
corollary). NOT established: that p/Cb/Ca arise from words as in
the source notes, predecessor characterization, 2^(s-1) counting
bijection, mu/Gamma. Abstract-conditional only. -/

namespace SuffixBPrimeStage4

theorem bprime_package {Ca Cb : ℤ} {oa ob e0 L : ℕ} {p : ℕ → ℕ}
    (hob : 2 ≤ ob) (hp : StrictMono p) (hp0 : p 0 = e0)
    (hplast : p (ob - 1) = L - 1)
    (hCb : Cb = ∑ j ∈ Finset.range ob, (3 : ℤ) ^ (ob - 1 - j) * 2 ^ (p j))
    (hmerge : Cb - Ca = 3 ^ ob - 3 ^ oa) :
    2 ^ (L - 1) + (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa
      ≤ Ca :=
  SuffixBPrimeStage1.bprime_corollary (by omega)
    (SuffixBPrimeStage2.bprime_main_bound hob hp hp0 hplast hCb) hmerge

end SuffixBPrimeStage4
