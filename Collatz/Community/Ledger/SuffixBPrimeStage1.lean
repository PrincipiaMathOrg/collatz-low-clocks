import Mathlib

/- All-zero suffix + Lemma B-prime stage 1 (lean-280ba41f576b).
Sources n-15a8df44ec, n-3192b44be9. Abstract exact arithmetic,
hypotheses explicit. (a) Lemma B-prime corollary: from the explicit
bound Cb >= 2^(L-1) + 3*2^e0*(3^(ob-1)-2^(ob-1)) and merge equation
Cb - Ca = 3^ob - 3^oa, derive the stated Ca lower bound.
(b) Predecessor parity: the two sw=0 predecessor forms (hh, 2*bb)
and (hh+1, 2*bb + 3^hh) are distinct and parity of the second
coordinate recovers the step type (even vs odd).
NOT established: derivation of the Cb bound from the word sum,
that these are ALL predecessors, the 2^(s-1) counting, mu/Gamma.
Abstract-conditional only. -/

namespace SuffixBPrimeStage1

theorem bprime_corollary {Ca Cb : ℤ} {oa ob e0 L : ℕ} (hob : 1 ≤ ob)
    (hCb : 2 ^ (L - 1) + 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1)) ≤ Cb)
    (hmerge : Cb - Ca = 3 ^ ob - 3 ^ oa) :
    2 ^ (L - 1) + (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa
      ≤ Ca := by
  have h3 : (3 : ℤ) ^ ob = 3 * 3 ^ (ob - 1) := by
    conv_lhs => rw [show ob = (ob - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h2 : (2 : ℤ) ^ (e0 + ob - 1) = 2 ^ e0 * 2 ^ (ob - 1) := by
    rw [show e0 + ob - 1 = e0 + (ob - 1) by omega, pow_add]
  have hexp : 3 * (2 : ℤ) ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1))
      = 2 ^ e0 * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) := by
    rw [h3, h2]; ring
  linarith [hCb, hmerge, hexp]

theorem predecessor_parity_distinct {hh bb : ℕ} :
    (2 * bb) % 2 = 0 ∧ (2 * bb + 3 ^ hh) % 2 = 1
      ∧ (hh, 2 * bb) ≠ (hh + 1, 2 * bb + 3 ^ hh) := by
  refine ⟨by omega, ?_, by simp⟩
  have hodd : Odd (3 ^ hh) := Odd.pow (by norm_num)
  obtain ⟨k, hk⟩ := hodd
  omega

end SuffixBPrimeStage1
