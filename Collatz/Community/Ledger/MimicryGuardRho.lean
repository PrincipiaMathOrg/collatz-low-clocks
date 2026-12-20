import Mathlib

namespace CollatzConjecture.MimicryGuardRho

/-- Mimicry guard rho bound (conditional interface): if a mimicry
score sequence is guarded by factor `rho` each step
(`s (n+1) ≤ rho * s n`, `0 ≤ rho ≤ 1`), then `s n ≤ rho^n * s 0`,
and if `rho < 1` the score eventually drops below any positive
threshold multiple. Identifying the actual mimicry score / k4097
counterexample data with `s`/`rho` is an unproved input. -/
theorem guard_rho_bound {s : ℕ → ℝ} {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hs : ∀ n, 0 ≤ s n)
    (hstep : ∀ n, s (n + 1) ≤ rho * s n) :
    ∀ n, s n ≤ rho ^ n * s 0 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      calc s (k + 1) ≤ rho * s k := hstep k
        _ ≤ rho * (rho ^ k * s 0) := mul_le_mul_of_nonneg_left ih hrho0
        _ = rho ^ (k + 1) * s 0 := by ring

theorem guard_rho_eventual {s : ℕ → ℝ} {rho eps : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (heps : 0 < eps)
    (hs : ∀ n, 0 ≤ s n)
    (hstep : ∀ n, s (n + 1) ≤ rho * s n) :
    ∃ N, ∀ n ≥ N, s n ≤ eps * s 0 + eps := by
  have htend : Filter.Tendsto (fun n : ℕ => rho ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds heps)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have h1 : rho ^ n < eps := hN n hn
  have h2 : s n ≤ rho ^ n * s 0 := guard_rho_bound hrho0 hrho1.le hs hstep n
  have h3 : rho ^ n * s 0 ≤ eps * s 0 :=
    mul_le_mul_of_nonneg_right h1.le (hs 0)
  linarith

end CollatzConjecture.MimicryGuardRho
