import Collatz.Community.Ledger.RationalCatalanStages

/-!
# Membership in `E` from prefix ratios (n-88b3126571 §1, survival step)

`E = {n ≥ 1 : T^[j] n ≥ n for 1 ≤ j ≤ L(n)}`, `L(n) = log₂ n + 1` the bit length, with the
shortcut map `RationalCatalanStages.T`. This file proves the survival step of the lower bound
in n-88b3126571 §1 (`mem_E_of_ratios` in the spec n-92d4ada8ac): if every prefix of length `j ≤ H` of the parity word of `n` has ratio
`3^{o_j}/2^j ≥ 1`, and the full ratio is at least `K` with `L(n) ≤ H + log₂ K`, then `n ∈ E`.
-/

namespace RationalCatalanMembership

open RationalCatalanStages

/-- The set `E` of n-88b3126571: `n ≥ 1` and `T^[j] n ≥ n` for `1 ≤ j ≤ log₂ n + 1`. -/
def InE (n : ℕ) : Prop := 1 ≤ n ∧ ∀ j, 1 ≤ j → j ≤ Nat.log 2 n + 1 → n ≤ T^[j] n

/-- One shortcut step at most halves: `x ≤ 2 * T x`. -/
lemma le_two_mul_T (x : ℕ) : x ≤ 2 * T x := by
  unfold T
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    omega
  · omega

/-- `i` shortcut steps at most divide by `2^i`: `x ≤ 2^i * T^[i] x`. -/
lemma le_pow_mul_iterate (i : ℕ) : ∀ x : ℕ, x ≤ 2 ^ i * T^[i] x := by
  induction i with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    rw [Function.iterate_succ_apply, pow_succ]
    have h1 := le_two_mul_T x
    have h2 := ih (T x)
    calc x ≤ 2 * T x := h1
      _ ≤ 2 * (2 ^ i * T^[i] (T x)) := Nat.mul_le_mul_left 2 h2
      _ = 2 ^ i * 2 * T^[i] (T x) := by ring

/-- A prefix ratio `≥ K` gives `T^[j] n ≥ K n`. -/
lemma mul_le_iterate_of_ratio {n j K : ℕ} (h : K * 2 ^ j ≤ 3 ^ oddSteps n j) :
    K * n ≤ T^[j] n := by
  obtain ⟨c, hc, -⟩ := affine_bound n j
  have hpos : 0 < 2 ^ j := pow_pos (by norm_num) j
  have h1 : 2 ^ j * (K * n) ≤ 2 ^ j * T^[j] n := by
    calc 2 ^ j * (K * n) = (K * 2 ^ j) * n := by ring
      _ ≤ 3 ^ oddSteps n j * n := Nat.mul_le_mul_right n h
      _ ≤ 3 ^ oddSteps n j * n + c := Nat.le_add_right _ _
      _ = 2 ^ j * T^[j] n := hc.symm
  exact Nat.le_of_mul_le_mul_left h1 hpos

/-- **Survival from ratios.** If every prefix ratio up to `H` is `≥ 1`, the length-`H` ratio is
`≥ K ≥ 1`, and the bit length satisfies `log₂ n + 1 ≤ H + log₂ K`, then `n ∈ E`. -/
theorem mem_E_of_ratios {n H K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hpre : ∀ j, 1 ≤ j → j ≤ H → 2 ^ j ≤ 3 ^ oddSteps n j)
    (htail : K * 2 ^ H ≤ 3 ^ oddSteps n H)
    (hlen : Nat.log 2 n + 1 ≤ H + Nat.log 2 K) : InE n := by
  refine ⟨hn, fun j hj1 hjL => ?_⟩
  by_cases hjH : j ≤ H
  · have := mul_le_iterate_of_ratio (K := 1) (n := n) (j := j) (by
      rw [one_mul]; exact hpre j hj1 hjH)
    simpa using this
  · push_neg at hjH
    obtain ⟨i, rfl⟩ : ∃ i, j = i + H := ⟨j - H, by omega⟩
    have hiter : T^[i + H] n = T^[i] (T^[H] n) := Function.iterate_add_apply T i H n
    have h1 : K * n ≤ T^[H] n := mul_le_iterate_of_ratio htail
    have h2 : T^[H] n ≤ 2 ^ i * T^[i] (T^[H] n) := le_pow_mul_iterate i _
    have hi : i ≤ Nat.log 2 K := by omega
    have h3 : 2 ^ i ≤ K :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hi) (Nat.pow_log_le_self 2 (by omega))
    have h4 : 2 ^ i * n ≤ 2 ^ i * T^[i + H] n := by
      rw [hiter]
      calc 2 ^ i * n ≤ K * n := Nat.mul_le_mul_right n h3
        _ ≤ T^[H] n := h1
        _ ≤ 2 ^ i * T^[i] (T^[H] n) := h2
    exact Nat.le_of_mul_le_mul_left h4 (pow_pos (by norm_num) i)

#print axioms mem_E_of_ratios

end RationalCatalanMembership
