import Collatz.Community.Ledger.SparseBlockKraftCount
import Collatz.Community.Ledger.TriplingSparseFirstContact

/-! # Sparse Kraft blocks consist of `oorWitness` buyers

Part lean-4f8d418c00ee. `SparseBlockKraftCount` works with the block
`blockB N k₀ j = 10 + 144*(k₀ + 2^(4N+100)*j)` (`j < 3^N`, `k₀ < 2^(4N+100)`,
`2^(4N+100) ∣ 17+243*k₀`). The sparse Step is phrased through the landed literal certificate
`TriplingSparseObstruction.oorWitness` (`TriplingSparseFirstContact`):
`∃ j, B = 154+144*j ∧ T^2(615+576*j) = 9B-1 ∧ ∀ a ≤ size(615+576*j), 615+576*j ≤ T^a(615+576*j)`.

* `block_oorWitness`: every block member is an `oorWitness`. It uses
  `TriplingSparseWitness.survives` at `H = N`, whose upper bound `17+243k < 2*2^(4N+100)*3^(N+5)` holds
  because `k₀ < 2^(4N+100)` and `j < 3^N`.
* `oorWitness_density_and_log`: `good_density_and_log` restated for `oorWitness` members. At least
  `(1 - 1/20000)*3^N` block indices are not `Bad`, every block member is an `oorWitness`, and the
  non-`Bad` ones satisfy the log₂ bound for every paying path.
-/

namespace CollatzConjecture.SparseBlockOorWitness
open Function SparseBlockKraftCount TriplingSparseObstruction

attribute [local instance] Classical.propDecidable

theorem block_oorWitness {N k₀ j : ℕ} (hk0 : k₀ < 2 ^ (4 * N + 100))
    (hdiv : 2 ^ (4 * N + 100) ∣ 17 + 243 * k₀) (hj : j < 3 ^ N) :
    oorWitness (blockB N k₀ j) := by
  obtain ⟨k, hk⟩ : ∃ k, k = k₀ + 2 ^ (4 * N + 100) * j := ⟨_, rfl⟩
  have hB : blockB N k₀ j = 10 + 144 * k := by rw [hk]; rfl
  have div : 2 ^ (4 * N + 100) ∣ 17 + 243 * k := by
    have e : 17 + 243 * k = (17 + 243 * k₀) + 2 ^ (4 * N + 100) * (243 * j) := by
      rw [hk]; ring
    rw [e]
    exact dvd_add hdiv (dvd_mul_right _ _)
  have big : 2 ^ 7 ≤ 2 ^ (4 * N + 100) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have k1 : 1 ≤ k := by
    by_contra h
    have hk0' : k = 0 := by omega
    rw [hk0'] at div
    have := Nat.le_of_dvd (by norm_num) div
    omega
  have ub : 17 + 243 * k < 2 * 2 ^ (4 * N + 100) * 3 ^ (N + 5) := by
    have e : 2 * 2 ^ (4 * N + 100) * 3 ^ (N + 5) = 486 * (2 ^ (4 * N + 100) * 3 ^ N) := by
      rw [pow_add]; ring
    rw [e, hk]
    have step : 2 ^ (4 * N + 100) * (j + 1) ≤ 2 ^ (4 * N + 100) * 3 ^ N :=
      Nat.mul_le_mul_left _ hj
    rw [Nat.mul_add, Nat.mul_one] at step
    generalize 2 ^ (4 * N + 100) * j = A at step ⊢
    generalize 2 ^ (4 * N + 100) * 3 ^ N = D at step ⊢
    generalize 2 ^ (4 * N + 100) = P at step hk0 ⊢
    omega
  have surv := TriplingSparseWitness.survives N k (17 + 243 * k) rfl div ub
  refine ⟨k - 1, by rw [hB]; omega, ?_, ?_⟩
  · have e := shortcutIterate_add_pow 2 39 (144 * k)
    rw [show 615 + 576 * (k - 1) = 39 + 2 ^ 2 * (144 * k) by omega, e,
      show shortcutStep^[2] 39 = 89 by decide, show shortcutSlope 2 39 = 9 by decide, hB]
    omega
  · rw [show 615 + 576 * (k - 1) = 39 + 576 * k by omega]
    exact surv

theorem oorWitness_density_and_log {N k₀ : ℕ} (hk0 : k₀ < 2 ^ (4 * N + 100))
    (hdiv : 2 ^ (4 * N + 100) ∣ 17 + 243 * k₀) :
    19999 * 3 ^ N
      ≤ 20000 * ((Finset.range (3 ^ N)).filter (fun j => ¬ Bad N k₀ j)).card
    ∧ ∀ j < 3 ^ N, oorWitness (blockB N k₀ j) ∧
        (¬ Bad N k₀ j → ∀ y m, 196609 * y < blockB N k₀ j
          → shortcutStep^[m] y = blockX N k₀ j
          → (blockB N k₀ j).log2 < 6 * shortcutOddCount m y + 86) := by
  obtain ⟨dens, log⟩ := good_density_and_log hk0 hdiv
  exact ⟨dens, fun j hj => ⟨block_oorWitness hk0 hdiv hj, log j hj⟩⟩

#print axioms block_oorWitness
#print axioms oorWitness_density_and_log
end CollatzConjecture.SparseBlockOorWitness
