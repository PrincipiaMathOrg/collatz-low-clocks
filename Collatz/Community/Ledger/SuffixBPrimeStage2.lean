import Mathlib

/- All-zero suffix + Lemma B-prime stage 2 (lean-280ba41f576b).
Lemma B-prime main bound (n-3192b44be9), abstract word-sum form:
for strict-monotone odd positions p with p 0 = e0 (first odd
position) and p (ob-1) = L-1 (last letter 1), ob >= 2, the word
value Cb = sum_j 3^(ob-1-j) 2^(p j) satisfies
Cb >= 2^(L-1) + 3*2^e0*(3^(ob-1) - 2^(ob-1)).
Proof: last term is 2^(L-1); earlier positions p j >= e0 + j by
strict monotonicity, and the resulting geometric sum is exact.
NOT established: that p/Cb arise from a word as claimed in the
source note, all-zero suffix counting, mu/Gamma.
Abstract-conditional only. -/

namespace SuffixBPrimeStage2

theorem strictMono_ge_add {p : ℕ → ℕ} (hp : StrictMono p) (j : ℕ) :
    p 0 + j ≤ p j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : p j < p (j + 1) := hp (by omega)
    omega

theorem geom_identity (k e0 : ℕ) :
    ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - j) * 2 ^ (e0 + j)
      = 3 * 2 ^ e0 * (3 ^ k - 2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hfactor : ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k + 1 - j) * 2 ^ (e0 + j)
        = 3 * ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - j) * 2 ^ (e0 + j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hexp : k + 1 - j = (k - j) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have hlast : (3 : ℤ) ^ (k + 1 - k) * 2 ^ (e0 + k) = 3 * 2 ^ e0 * 2 ^ k := by
      have e1 : k + 1 - k = 1 := by omega
      rw [e1, pow_add]; ring
    rw [hfactor, ih, hlast]
    have h3 : (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [h3, h2]; ring

theorem bprime_main_bound {Cb : ℤ} {ob e0 L : ℕ} {p : ℕ → ℕ}
    (hob : 2 ≤ ob) (hp : StrictMono p) (hp0 : p 0 = e0)
    (hplast : p (ob - 1) = L - 1)
    (hCb : Cb = ∑ j ∈ Finset.range ob, (3 : ℤ) ^ (ob - 1 - j) * 2 ^ (p j)) :
    2 ^ (L - 1) + 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1)) ≤ Cb := by
  have hsplit : ∑ j ∈ Finset.range ob, (3 : ℤ) ^ (ob - 1 - j) * 2 ^ (p j)
      = (∑ j ∈ Finset.range (ob - 1), (3 : ℤ) ^ (ob - 1 - j) * 2 ^ (p j))
        + 2 ^ (L - 1) := by
    conv_lhs => rw [show ob = (ob - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
    have hsum : (∑ x ∈ Finset.range (ob - 1),
          (3 : ℤ) ^ (ob - 1 + 1 - 1 - x) * 2 ^ (p x))
        = ∑ j ∈ Finset.range (ob - 1), (3 : ℤ) ^ (ob - 1 - j) * 2 ^ (p j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show ob - 1 + 1 - 1 - j = ob - 1 - j by omega]
    have hlast : (3 : ℤ) ^ (ob - 1 + 1 - 1 - (ob - 1)) * 2 ^ (p (ob - 1))
        = 2 ^ (L - 1) := by
      rw [show ob - 1 + 1 - 1 - (ob - 1) = 0 by omega, hplast]; simp
    rw [hsum, hlast]
  have hge : ∑ j ∈ Finset.range (ob - 1), (3 : ℤ) ^ (ob - 1 - j) * 2 ^ (e0 + j)
      ≤ ∑ j ∈ Finset.range (ob - 1), (3 : ℤ) ^ (ob - 1 - j) * 2 ^ (p j) := by
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
    have hmono := strictMono_ge_add hp j
    omega
  have hgeom := geom_identity (ob - 1) e0
  rw [hCb, hsplit]
  linarith [hge, hgeom]

end SuffixBPrimeStage2
