import Mathlib

/-!
Excess weighted mean-gap identity, abstract finite core.

For a finite ball, write `E s = mean (A_s w - L_s w)`,
`G k = meangap_k (w)`, and `M = mean w`. The claimed identity is

  `E s = ∑ k ∈ [1, s), 3 ^ (k - s) * G k + (1/2) * 3 ^ (1 - s) * M`

written here with `(1/3) ^ (s - k)` in place of `3 ^ (k - s)`.

This file proves the identity from the two explicit hypotheses that the
concrete definitions must supply: the base value `E 1 = M / 2` and the
step recurrence `E (s+1) = (E s + G s) / 3`. It also records the frontier
consequences: nonnegativity when all gaps and `M` are nonnegative, and
pinning (`E s > 0` when `M > 0` and gaps are nonnegative, so the excess
cannot vanish at any finite frontier level).

Honest scope: abstract core only. The concrete definitions of `A_s`, `L_s`,
`meangap`, and the ball mean, and verification of the base/recurrence
hypotheses for them, are explicit open links, not proved here.
-/

namespace CollatzConjecture.ExcessMeanGapIdentity

open Finset

/-- Right-hand side of the weighted mean-gap identity at level `s`. -/
def rhs (G : ℕ → ℚ) (M : ℚ) (s : ℕ) : ℚ :=
  (∑ k ∈ Finset.Ico 1 s, (1 / 3 : ℚ) ^ (s - k) * G k)
    + (1 / 2) * (1 / 3 : ℚ) ^ (s - 1) * M

/-- The right-hand side satisfies the same step recurrence. -/
theorem rhs_succ (G : ℕ → ℚ) (M : ℚ) (s : ℕ) (hs : 1 ≤ s) :
    rhs G M (s + 1) = (rhs G M s + G s) / 3 := by
  unfold rhs
  rw [Finset.sum_Ico_succ_top hs]
  have hfactor :
      (∑ k ∈ Finset.Ico 1 s, (1 / 3 : ℚ) ^ (s + 1 - k) * G k)
        = (1 / 3) * ∑ k ∈ Finset.Ico 1 s, (1 / 3 : ℚ) ^ (s - k) * G k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < s := (Finset.mem_Ico.mp hk).2
    have hexp : s + 1 - k = (s - k) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hfactor]
  have h1 : s + 1 - s = 1 := by omega
  have h2 : s + 1 - 1 = (s - 1) + 1 := by omega
  rw [h1, h2, pow_succ]
  ring

/-- Main identity: base value and step recurrence (explicit hypotheses)
imply the exact weighted mean-gap formula at every level `s ≥ 1`. -/
theorem excess_identity (E G : ℕ → ℚ) (M : ℚ)
    (hbase : E 1 = M / 2)
    (hstep : ∀ s, 1 ≤ s → E (s + 1) = (E s + G s) / 3) :
    ∀ s, 1 ≤ s → E s = rhs G M s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    unfold rhs
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [hbase]
    ring
  | succ s hs ih =>
    rw [hstep s hs, ih, rhs_succ G M s hs]

/-- Frontier nonnegativity: nonnegative gaps and mean give nonnegative
excess at every level. -/
theorem rhs_nonneg (G : ℕ → ℚ) (M : ℚ) (s : ℕ)
    (hG : ∀ k, 0 ≤ G k) (hM : 0 ≤ M) :
    0 ≤ rhs G M s := by
  unfold rhs
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (by positivity) (hG k)
  · exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hM

/-- Frontier pinning: if `M > 0` and gaps are nonnegative, the excess is
strictly positive at every finite level `s ≥ 1`; it cannot be pinned to
zero. -/
theorem rhs_pos (G : ℕ → ℚ) (M : ℚ) (s : ℕ) (hs : 1 ≤ s)
    (hG : ∀ k, 0 ≤ G k) (hM : 0 < M) :
    0 < rhs G M s := by
  unfold rhs
  apply add_pos_of_nonneg_of_pos
  · apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (by positivity) (hG k)
  · exact mul_pos (mul_pos (by norm_num) (by positivity)) hM

/-- Monotonicity in the gaps: pointwise larger gaps give larger excess. -/
theorem rhs_mono_gap (G G' : ℕ → ℚ) (M : ℚ) (s : ℕ)
    (h : ∀ k, G k ≤ G' k) :
    rhs G M s ≤ rhs G' M s := by
  unfold rhs
  apply add_le_add _ le_rfl
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left (h k)
  positivity

end CollatzConjecture.ExcessMeanGapIdentity
