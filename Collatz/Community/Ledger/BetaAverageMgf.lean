import Mathlib.Tactic

/-!
Finite/conditional formalization of the beta-average mgf identity and the
`beta = rho - 1` fixed point (part `lean-f4cbd9afbb59`, note
`n-2061c2bdc1` §1–2).

The branch-map Haar Jacobian computation is the explicit hypothesis
`hrec`: the mean `M s d` over `beta` satisfies the one-step recursion
obtained from the four branch maps.  No sup-beta bound, no uniform
`K^class` polynomial, and no callback is proved here.
-/

namespace BetaAverageMgf

/-- Beta-average identity: if `M 0 d = 1` for all `d` and the one-step
mean recursion
`M (s+1) d = (1/2) * (((1 + a^2)/2) * M s d + (a/2) * (M s (d+1) + M s (d-1)))`
holds (with `a = e^theta`; factors `1, e^{2theta}` on the `pi = 0`
branches and `e^theta, e^theta` on the `pi = 1` branches, each branch
contributing Haar Jacobian `1/2` and `b`-probability `1/2`), then
`M s d = ((1 + a) / 2) ^ (2 * s)` for every `s` and every slope class
`d`: the mean is exactly independent of `d`. -/
theorem beta_average_eq {M : ℕ → ℤ → ℝ} {a : ℝ}
    (h0 : ∀ d, M 0 d = 1)
    (hrec : ∀ s d, M (s + 1) d
      = (1 / 2) * (((1 + a ^ 2) / 2) * M s d
          + (a / 2) * (M s (d + 1) + M s (d - 1)))) :
    ∀ s d, M s d = ((1 + a) / 2) ^ (2 * s) := by
  intro s
  induction s with
  | zero => intro d; simp [h0 d]
  | succ s ih =>
      intro d
      rw [hrec s d, ih d, ih (d + 1), ih (d - 1)]
      have hpow : ((1 + a) / 2 : ℝ) ^ (2 * (s + 1))
          = ((1 + a) / 2) ^ 2 * ((1 + a) / 2) ^ (2 * s) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      ring

/-- At `theta = log 2` (so `a = e^theta = 2`) the mean is `2.25 ^ s`. -/
theorem beta_average_log_two {M : ℕ → ℤ → ℝ}
    (h0 : ∀ d, M 0 d = 1)
    (hrec : ∀ s d, M (s + 1) d
      = (1 / 2) * (((1 + (2 : ℝ) ^ 2) / 2) * M s d
          + (2 / 2) * (M s (d + 1) + M s (d - 1)))) :
    ∀ s d, M s d = (9 / 4 : ℝ) ^ s := by
  intro s d
  rw [beta_average_eq h0 hrec s d]
  rw [pow_mul]
  norm_num

/-- The `b = 1`, `pi = 0` branch map `beta ↦ (3 * beta + 1 - rho) / 2`
fixes `beta = rho - 1`. -/
theorem fixed_point_rho_sub_one (rho : ℝ) :
    (3 * (rho - 1) + 1 - rho) / 2 = rho - 1 := by ring

/-- With `rho = 5 * 3 ^ d` (`d : ℕ`), `rho` is odd, so the fixed point
`rho - 1` is even (`pi = 0`). -/
theorem rho_sub_one_even (d : ℕ) : Even (5 * 3 ^ d - 1) := by
  have hodd : Odd (5 * 3 ^ d) := by
    apply Odd.mul (by decide)
    exact Odd.pow (by decide)
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

/-- In the centred coordinate `delta = beta - rho + 1`, the `b = 1`,
`pi = 0` branch sends `delta ↦ 3 * delta / 2`. -/
theorem delta_branch (beta rho : ℝ) :
    (3 * beta + 1 - rho) / 2 - rho + 1 = 3 * (beta - rho + 1) / 2 := by
  ring

end BetaAverageMgf
