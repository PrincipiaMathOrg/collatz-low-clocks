import Mathlib
import Collatz.Community.Ledger.RunDecomp
import Collatz.Community.Ledger.RunStepOrbit
import Collatz.Community.Ledger.RunChainBound

/-!
# (U′) on an orbit: `∑ k_j ≤ (δ^m - 1)/(δ - 1) · log₂(a₀ + 1)` (n-8b5095fe8f)

`T = shortcutStep`, `δ = log₂ 3`. Cut an orbit of `x` into `m` maximal odd runs: run `j` starts at
date `t j`, has `k j ≥ 1` odd steps, then only even values until date `t (j+1)`. With
`a_j = T^{t j} x`, the total number of odd steps satisfies
`∑_{j<m} k_j ≤ (δ^m - 1)/(δ - 1) · log₂(a₀ + 1)`. For a cycle started at its minimum (a run start)
this is the all-`m` bound (U′).
-/

namespace CollatzConjecture.OrbitRunChain

open Function Finset Real

/-- Halvings only decrease: if `T^s x` is even for `A ≤ s < A + n`, then `T^{A+n} x ≤ T^A x`. -/
theorem halvings_mono (x A : ℕ) : ∀ n : ℕ, (∀ s, A ≤ s → s < A + n → shortcutStep^[s] x % 2 = 0) →
    shortcutStep^[A + n] x ≤ shortcutStep^[A] x
  | 0, _ => le_rfl
  | n + 1, h => by
    have ih := halvings_mono x A n (fun s h1 h2 => h s h1 (by omega))
    rw [show A + (n + 1) = (A + n) + 1 by ring, iterate_succ_apply']
    exact (OddRunExact.halvings_le (h (A + n) (by omega) (by omega))).trans ih

theorem orbit_chain (x : ℕ) (t k : ℕ → ℕ) (m : ℕ)
    (hk : ∀ j < m, 1 ≤ k j)
    (hrun : ∀ j < m, ∀ i < k j, shortcutStep^[t j + i] x % 2 = 1)
    (hend : ∀ j < m, shortcutStep^[t j + k j] x % 2 = 0)
    (hgap : ∀ j < m, t j + k j + 1 ≤ t (j + 1))
    (hhalve : ∀ j < m, ∀ s, t j + k j ≤ s → s < t (j + 1) → shortcutStep^[s] x % 2 = 0) :
    ((∑ j ∈ range m, k j : ℕ) : ℝ) ≤
      (Real.logb 2 3 ^ m - 1) / (Real.logb 2 3 - 1) *
        Real.logb 2 ((shortcutStep^[t 0] x : ℝ) + 1) := by
  set δ := Real.logb 2 3
  have hδ : 1 < δ := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  set a : ℕ → ℕ := fun j => shortcutStep^[t j] x
  set L : ℕ → ℝ := fun j => Real.logb 2 ((a j : ℝ) + 1)
  have pos : ∀ j, (0 : ℝ) < (a j : ℝ) + 1 := fun j => by positivity
  have dec : ∀ j < m, ∃ h, h % 2 = 1 ∧ a j = 2 ^ k j * h - 1 := by
    intro j hj
    refine RunDecomp.run_decomp (k j) (a j) (fun i hi => ?_) ?_
    · show shortcutStep^[i] (shortcutStep^[t j] x) % 2 = 1
      rw [← iterate_add_apply, add_comm]; exact hrun j hj i hi
    · show shortcutStep^[k j] (shortcutStep^[t j] x) % 2 = 0
      rw [← iterate_add_apply, add_comm]; exact hend j hj
  have kle : ∀ j < m, (k j : ℝ) ≤ L j := by
    intro j hj
    obtain ⟨h, hh, he⟩ := dec j hj
    have s := OddRunExact.start_ge (k j) h (by omega)
    rw [← he] at s
    show (k j : ℝ) ≤ Real.logb 2 ((a j : ℝ) + 1)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (pos j), Real.rpow_natCast]
    exact_mod_cast s
  have step : ∀ j < m, L (j + 1) ≤ δ * L j := by
    intro j hj
    obtain ⟨h, hh, he⟩ := dec j hj
    have mono : a (j + 1) ≤ shortcutStep^[k j + 1] (2 ^ k j * h - 1) := by
      rw [← he]
      show shortcutStep^[t (j + 1)] x ≤ shortcutStep^[k j + 1] (shortcutStep^[t j] x)
      rw [← iterate_add_apply]
      have hm := halvings_mono x (t j + k j + 1) (t (j + 1) - (t j + k j + 1))
        (fun s h1 h2 => hhalve j hj s (by omega) (by have := hgap j hj; omega))
      rw [show t j + k j + 1 + (t (j + 1) - (t j + k j + 1)) = t (j + 1) by
        have := hgap j hj; omega] at hm
      rw [show k j + 1 + t j = t j + k j + 1 by ring]
      exact hm
    have b := RunStepOrbit.orbit_step_le (k j) h (a (j + 1)) hh mono
    rw [← he] at b
    have e := RunChainBound.succ_le b (RunChainBound.rpow_ge_two (by
      have h0 := hrun j hj 0 (hk j hj)
      simp only [Nat.add_zero] at h0
      show 1 ≤ shortcutStep^[t j] x
      omega))
    show Real.logb 2 ((a (j + 1) : ℝ) + 1) ≤ δ * Real.logb 2 ((a j : ℝ) + 1)
    calc Real.logb 2 ((a (j + 1) : ℝ) + 1)
        ≤ Real.logb 2 (((a j : ℝ) + 1) ^ δ) :=
          Real.logb_le_logb_of_le (by norm_num) (pos _) e
      _ = δ * Real.logb 2 ((a j : ℝ) + 1) := Real.logb_rpow_eq_mul_logb_of_pos (pos j)
  have h0 : 0 ≤ L 0 := by
    show 0 ≤ Real.logb 2 ((a 0 : ℝ) + 1)
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ a 0 := by positivity
    linarith
  have pt : ∀ j ≤ m, L j ≤ δ ^ j * L 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      calc L (j + 1) ≤ δ * L j := step j (by omega)
        _ ≤ δ * (δ ^ j * L 0) := by gcongr; exact ih (by omega)
        _ = δ ^ (j + 1) * L 0 := by ring
  push_cast
  calc ∑ j ∈ range m, (k j : ℝ) ≤ ∑ j ∈ range m, δ ^ j * L 0 :=
        sum_le_sum fun j hj => (kle j (mem_range.mp hj)).trans (pt j (mem_range.mp hj).le)
    _ = (∑ j ∈ range m, δ ^ j) * L 0 := by rw [sum_mul]
    _ = (δ ^ m - 1) / (δ - 1) * L 0 := by rw [geom_sum_eq (by linarith)]

end CollatzConjecture.OrbitRunChain
