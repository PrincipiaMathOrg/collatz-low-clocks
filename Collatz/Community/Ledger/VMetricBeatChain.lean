import Mathlib

/-! Beat-chain compounding (companion to VMetricRatio):
if each of k steps satisfies 81 * x (i+1) < 64 * x i in ℕ,
then 81^k * x k < 64^k * x 0 for k ≥ 1 (and ≤ for k = 0).
Abstract-conditional: the per-step ratio is the hypothesis,
supplied for priced V-metric beats by VMetricRatio.
Below/cap/word-dominance NOT claimed. No axioms, no sorry.
Draft lean-a 2026-12-18, do-not-submit until delegated. -/

namespace VMetricBeatChain

theorem beat_chain {x : ℕ → ℕ} {k : ℕ}
    (h : ∀ i, i < k → 81 * x (i + 1) < 64 * x i) :
    81 ^ k * x k ≤ 64 ^ k * x 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have ih' := ih (fun i hi => h i (by omega))
      have hlast := h k (by omega)
      have h1 : 81 ^ (k + 1) * x (k + 1)
          = 81 ^ k * (81 * x (k + 1)) := by ring
      have h2 : 81 ^ k * (81 * x (k + 1))
          ≤ 81 ^ k * (64 * x k) := by
        apply Nat.mul_le_mul_left
        omega
      have h3 : 81 ^ k * (64 * x k) = 64 * (81 ^ k * x k) := by ring
      have h4 : 64 * (81 ^ k * x k) ≤ 64 * (64 ^ k * x 0) := by
        apply Nat.mul_le_mul_left
        exact ih'
      have h5 : 64 * (64 ^ k * x 0) = 64 ^ (k + 1) * x 0 := by ring
      omega

theorem beat_chain_lt {x : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ i, i < k → 81 * x (i + 1) < 64 * x i)
    (hx : 0 < x 0) :
    81 ^ k * x k < 64 ^ k * x 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have ih := beat_chain (x := x) (k := k)
    (fun i hi => h i (by omega))
  have hlast := h k (by omega)
  have hpos : 0 < 81 ^ k := pow_pos (by norm_num) k
  have h1 : 81 ^ (k + 1) * x (k + 1)
      = 81 ^ k * (81 * x (k + 1)) := by ring
  have h2 : 81 ^ k * (81 * x (k + 1)) < 81 ^ k * (64 * x k) :=
    (Nat.mul_lt_mul_left hpos).mpr hlast
  have h3 : 81 ^ k * (64 * x k) = 64 * (81 ^ k * x k) := by ring
  have h4 : 64 * (81 ^ k * x k) ≤ 64 * (64 ^ k * x 0) :=
    Nat.mul_le_mul_left 64 ih
  have h5 : 64 * (64 ^ k * x 0) = 64 ^ (k + 1) * x 0 := by ring
  calc 81 ^ (k + 1) * x (k + 1) = 81 ^ k * (81 * x (k + 1)) := h1
    _ < 81 ^ k * (64 * x k) := h2
    _ = 64 * (81 ^ k * x k) := h3
    _ ≤ 64 * (64 ^ k * x 0) := h4
    _ = 64 ^ (k + 1) * x 0 := h5

end VMetricBeatChain
